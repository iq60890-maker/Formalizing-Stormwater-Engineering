/-
Chain (Stage B) — Step 1: runoff increments from a cumulative rainfall table.

Source: USDA-NRCS, National Engineering Handbook Part 630, Chapter 16, Hydrographs
        (210-VI-NEH, March 2007), Example 16-1, steps 4–6 and Table 16-3 (accumulated rainfall
        in 0.3-hour steps, accumulated runoff for CN 85, incremental runoff);
        Chapter 10 for the runoff equation (Module 1, `StormwaterLean/NRCS/Basic.lean`).

This is the first link of the chain rain → runoff → unit hydrograph → pond. Design software is
given the storm as a table of *cumulative* rainfall `P₀, P₁, …, Pₙ` at equal time steps, and
computes the runoff produced in each step by applying the runoff equation to the cumulative
rainfall and taking differences:

  `ΔQᵢ = Q(Pᵢ₊₁) − Q(Pᵢ)`.

Two ways of treating a watershed with several land covers are both computed:

* **composite CN**: one area-weighted curve number `CN_c = Σ wₖ CNₖ`, one runoff curve;
* **separate subareas**: each subarea's runoff from its own CN, then area-weighted:
  `Q_sub(P) = Σ wₖ Q(P, CNₖ)`.

The definitions are written once for any number type with `+ − × ÷` and comparisons, so they run
over exact fractions `ℚ` (used below to reproduce the handbook table) and over `ℝ` (where Module 1
lives). `qOf_cast` shows the exact fraction version gives exactly Module 1's `Q`.

Main results (any rainfall table, any CN mix):
* the runoff increments are never negative when the rainfall table never decreases
  (`incComposite_nonneg`, `incSubarea_nonneg`);
* they add up to the runoff from the total rainfall (`sum_incComposite`, `sum_incSubarea`);
* no step gives more runoff than the rain that fell in it (`incComposite_le_rain`);
* each increment is exactly Module 1's `incQ` (`incComposite_eq_incQ`), and the subarea
  increments are the area-weighted sum of each subarea's `incQ` (`incSubarea_eq`);
* with one land cover the two methods agree (`incSubarea_single`);
* a table check that names the first bad row (`checkRain`, `checkRain_ok`);
* NEH 630 Example 16-1, Table 16-3, reproduced over exact fractions (`ex161_*`).

Units: depths in inches (the constants 1000 and 10 in `S = 1000/CN − 10` are for inches).
-/
import StormwaterLean.NRCS.TimeSeries
import StormwaterLean.Routing.Table
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.List.GetD

namespace Chain

open NRCS

variable {α : Type*}

/-! ## Definitions (any number type) -/

/-- **The runoff equation** (TR-55 Eq. 2-3 with a general λ), written for any number type:
`Q = (P − λS)² / (P − λS + S)` when `P > λS`, else `0`. Over `ℝ` it is Module 1's `Q`
(`qOf_real`); over `ℚ` it computes exact fractions. -/
def qOf [Add α] [Sub α] [Mul α] [Div α] [HPow α ℕ α] [OfNat α 0] [LE α] [DecidableLE α]
    (P lam S : α) : α :=
  if P ≤ lam * S then 0 else (P - lam * S) ^ 2 / (P - lam * S + S)

/-- Potential maximum retention from a curve number, `S = 1000/CN − 10` (inches; TR-55 Eq. 2-4). -/
def sOf [Sub α] [Div α] [OfNat α 1000] [OfNat α 10] (CN : α) : α := 1000 / CN - 10

/-- **Area-weighted (composite) curve number** `CN_c = Σ wₖ CNₖ` of subareas given as
(area fraction `wₖ`, curve number `CNₖ`). -/
def compositeCN [Add α] [Mul α] [OfNat α 0] (areas : List (α × α)) : α :=
  (areas.map fun a => a.1 * a.2).sum

/-- **Subarea runoff** at cumulative rainfall `P`: each subarea's runoff from its own CN,
area-weighted, `Q_sub(P) = Σ wₖ Q(P, S(CNₖ))`. -/
def qSub [Add α] [Sub α] [Mul α] [Div α] [HPow α ℕ α] [OfNat α 0] [OfNat α 1000] [OfNat α 10]
    [LE α] [DecidableLE α] (lam : α) (areas : List (α × α)) (P : α) : α :=
  (areas.map fun a => a.1 * qOf P lam (sOf a.2)).sum

/-- Differences of neighbouring entries: `[x₁ − x₀, x₂ − x₁, …, xₙ − xₙ₋₁]`. -/
def diffs [Sub α] : List α → List α
  | a :: b :: r => (b - a) :: diffs (b :: r)
  | _ => []

/-- Cumulative runoff for each row of the rainfall table `ps`, composite-CN method. -/
def cumComposite [Add α] [Sub α] [Mul α] [Div α] [HPow α ℕ α] [OfNat α 0] [OfNat α 1000]
    [OfNat α 10] [LE α] [DecidableLE α] (lam : α) (areas : List (α × α)) (ps : List α) : List α :=
  ps.map fun P => qOf P lam (sOf (compositeCN areas))

/-- Cumulative runoff for each row of the rainfall table `ps`, separate-subarea method. -/
def cumSubarea [Add α] [Sub α] [Mul α] [Div α] [HPow α ℕ α] [OfNat α 0] [OfNat α 1000]
    [OfNat α 10] [LE α] [DecidableLE α] (lam : α) (areas : List (α × α)) (ps : List α) : List α :=
  ps.map (qSub lam areas)

/-- **Runoff in each time step, composite CN** (NEH 630 Table 16-3, column 4):
`ΔQᵢ = Q(Pᵢ₊₁, S(CN_c)) − Q(Pᵢ, S(CN_c))`. -/
def incComposite [Add α] [Sub α] [Mul α] [Div α] [HPow α ℕ α] [OfNat α 0] [OfNat α 1000]
    [OfNat α 10] [LE α] [DecidableLE α] (lam : α) (areas : List (α × α)) (ps : List α) : List α :=
  diffs (cumComposite lam areas ps)

/-- **Runoff in each time step, separate subareas**: `ΔQᵢ = Q_sub(Pᵢ₊₁) − Q_sub(Pᵢ)`. -/
def incSubarea [Add α] [Sub α] [Mul α] [Div α] [HPow α ℕ α] [OfNat α 0] [OfNat α 1000]
    [OfNat α 10] [LE α] [DecidableLE α] (lam : α) (areas : List (α × α)) (ps : List α) : List α :=
  diffs (cumSubarea lam areas ps)

/-- Why a rainfall table was refused. -/
inductive RainError
  /-- The table has no rows. -/
  | empty
  /-- The first entry (rainfall at time zero) is negative. -/
  | negativeStart
  /-- Cumulative rainfall falls from row `i` to row `i + 1` (a mass curve never falls). -/
  | decreasesAt (i : ℕ)
  deriving DecidableEq, Repr

/-- **Rainfall table check**: accepts a cumulative rainfall table only if it is non-empty, starts
at a non-negative depth and never decreases; otherwise names the defect and the first bad row. -/
def checkRain [OfNat α 0] [LE α] [DecidableLE α] (ps : List α) : Except RainError Unit :=
  match ps with
  | [] => .error .empty
  | p :: _ =>
    if 0 ≤ p then
      match Routing.Table.firstBreak (fun a b => decide (a ≤ b)) ps 0 with
      | some i => .error (.decreasesAt i)
      | none => .ok ()
    else .error .negativeStart

/-! ## Facts about differences of a list -/

section Diffs

/-- `n + 1` rows give `n` steps. -/
theorem length_diffs [Sub α] (l : List α) : (diffs l).length = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b u =>
      simp only [diffs, List.length_cons] at ih ⊢
      rw [ih]; simp

/-- Differences commute with any map that turns differences into differences
(e.g. the exact conversion of fractions to real numbers). -/
theorem diffs_map {β : Type*} [Sub α] [Sub β] (f : α → β) (hf : ∀ a b, f (b - a) = f b - f a)
    (l : List α) : (diffs l).map f = diffs (l.map f) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b u =>
      simp only [diffs, List.map_cons] at ih ⊢
      rw [hf, ih]

variable [AddCommGroup α]

/-- **Telescoping on a table**: the step changes add up to last row minus first row. -/
theorem sum_diffs (a : α) (r : List α) : (diffs (a :: r)).sum = r.getLastD a - a := by
  induction r generalizing a with
  | nil => simp [diffs]
  | cons b u ih =>
    rw [diffs, List.sum_cons, ih]
    cases u with
    | nil => simp
    | cons c v => simp only [List.getLastD_cons]; abel

/-- The `i`-th step change is row `i + 1` minus row `i`. -/
theorem getD_diffs (l : List α) (i : ℕ) (hi : i + 1 < l.length) :
    (diffs l).getD i 0 = l.getD (i + 1) 0 - l.getD i 0 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil => simp at hi
    | cons b u =>
      cases i with
      | zero => simp [diffs]
      | succ i =>
        simp only [diffs, List.getD_cons_succ]
        exact ih i (by simpa using hi)

end Diffs

/-- **A table that never decreases has no negative step changes.** -/
theorem diffs_nonneg_of [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α] {l : List α}
    (h : l.IsChain (· ≤ ·)) : ∀ x ∈ diffs l, 0 ≤ x := by
  induction l with
  | nil => simp [diffs]
  | cons a t ih =>
    cases t with
    | nil => simp [diffs]
    | cons b u =>
      rw [List.isChain_cons_cons] at h
      intro x hx
      simp only [diffs, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact sub_nonneg.mpr h.1
      · exact ih h.2 x hx

/-! ## The runoff equation over ℝ and over ℚ is Module 1's -/

/-- Over the real numbers, `qOf` **is** Module 1's runoff equation `Q`. -/
theorem qOf_real (P lam S : ℝ) : qOf P lam S = Q P lam S := rfl

/-- Over the real numbers, `sOf` is Module 1's retention `S`. -/
theorem sOf_real (CN : ℝ) : sOf CN = NRCS.S CN := rfl

/-- **The exact fraction computation gives exactly Module 1's runoff**: computing `Q` over `ℚ`
and then reading the fraction as a real number is the same as Module 1's `Q`. So every number
computed below over fractions is a value of the proven formula, with no rounding. -/
theorem qOf_cast (P lam S : ℚ) : ((qOf P lam S : ℚ) : ℝ) = Q (P : ℝ) (lam : ℝ) (S : ℝ) := by
  unfold qOf Q Pe Ia
  by_cases h : P ≤ lam * S
  · have h' : (P : ℝ) ≤ (lam : ℝ) * (S : ℝ) := by exact_mod_cast h
    simp [h, h']
  · have h' : ¬ (P : ℝ) ≤ (lam : ℝ) * (S : ℝ) := by exact_mod_cast h
    simp [h, h']

/-- The exact fraction retention is Module 1's `S`. -/
theorem sOf_cast (CN : ℚ) : ((sOf CN : ℚ) : ℝ) = NRCS.S (CN : ℝ) := by
  simp [sOf, NRCS.S]

/-- The composite curve number computed over fractions is the real one. -/
theorem compositeCN_cast (areas : List (ℚ × ℚ)) :
    ((compositeCN areas : ℚ) : ℝ) = compositeCN (areas.map fun a => ((a.1 : ℝ), (a.2 : ℝ))) := by
  simp [compositeCN, Rat.cast_list_sum, Function.comp_def]

/-- Subarea runoff computed over fractions is the real one. -/
theorem qSub_cast (lam : ℚ) (areas : List (ℚ × ℚ)) (P : ℚ) :
    ((qSub lam areas P : ℚ) : ℝ) =
      qSub (lam : ℝ) (areas.map fun a => ((a.1 : ℝ), (a.2 : ℝ))) (P : ℝ) := by
  simp [qSub, Rat.cast_list_sum, Function.comp_def, qOf_cast, sOf_cast, qOf_real, sOf_real]

/-- **The exact composite increments are the real ones**: the step runoff computed over
fractions, read as real numbers, is the step runoff of the real-number formula. -/
theorem incComposite_cast (lam : ℚ) (areas : List (ℚ × ℚ)) (ps : List ℚ) :
    (incComposite lam areas ps).map (fun x : ℚ => (x : ℝ)) =
      incComposite (lam : ℝ) (areas.map fun a => ((a.1 : ℝ), (a.2 : ℝ)))
        (ps.map fun x : ℚ => (x : ℝ)) := by
  rw [incComposite, diffs_map _ (fun a b => Rat.cast_sub b a), incComposite, cumComposite,
    cumComposite, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro P _
  simp [qOf_cast, sOf_cast, compositeCN_cast, qOf_real, sOf_real]

/-- **The exact subarea increments are the real ones.** -/
theorem incSubarea_cast (lam : ℚ) (areas : List (ℚ × ℚ)) (ps : List ℚ) :
    (incSubarea lam areas ps).map (fun x : ℚ => (x : ℝ)) =
      incSubarea (lam : ℝ) (areas.map fun a => ((a.1 : ℝ), (a.2 : ℝ)))
        (ps.map fun x : ℚ => (x : ℝ)) := by
  rw [incSubarea, diffs_map _ (fun a b => Rat.cast_sub b a), incSubarea, cumSubarea,
    cumSubarea, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro P _
  simp [qSub_cast]

/-! ## Composite CN: properties over ℝ -/

section Real

/-- The rainfall table as a function of the row number, as Module 1's time-series step uses it
(rows past the end read as 0; only rows inside the table are ever used). -/
def rainAt (ps : List ℝ) (j : ℕ) : ℝ := ps.getD j 0

/-- **Each step's runoff is Module 1's incremental runoff**: the `i`-th composite increment is
`incQ` of Module 1's time-series step (`NRCS.TimeSeries`), with `S = S(CN_c)`. -/
theorem incComposite_eq_incQ (lam : ℝ) (areas : List (ℝ × ℝ)) (ps : List ℝ) (i : ℕ)
    (hi : i + 1 < ps.length) :
    (incComposite lam areas ps).getD i 0 =
      incQ (rainAt ps) lam (NRCS.S (compositeCN areas)) i := by
  rw [incComposite, getD_diffs _ i (by simpa [cumComposite] using hi)]
  simp only [cumComposite, incQ, rainAt, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (show i < ps.length by omega),
    Option.map_some, Option.getD_some, qOf_real, sOf_real]

variable {lam : ℝ} {areas : List (ℝ × ℝ)} {ps : List ℝ}

/-- **No negative runoff increments (composite CN)**: if the cumulative rainfall table never
decreases and the composite CN is a valid curve number (`0 < CN_c ≤ 100`), every step's runoff
is `≥ 0`. -/
theorem incComposite_nonneg (hCN0 : 0 < compositeCN areas) (hCN : compositeCN areas ≤ 100)
    (hP : ps.IsChain (· ≤ ·)) : ∀ x ∈ incComposite lam areas ps, 0 ≤ x := by
  apply diffs_nonneg_of
  unfold cumComposite
  rw [List.isChain_map]
  exact hP.imp fun a b hab => Q_mono_P (S_nonneg hCN0 hCN) hab

/-- **The step runoffs add up to the runoff from the total rainfall (composite CN)**: if the
table starts before runoff has begun (`P₀ ≤ λ S(CN_c)`, e.g. `P₀ = 0`), the increments add up to
`Q(Pₙ)`, the TR-55 runoff for the whole storm depth. -/
theorem sum_incComposite (p₀ : ℝ) (r : List ℝ)
    (h0 : p₀ ≤ Ia lam (NRCS.S (compositeCN areas))) :
    (incComposite lam areas (p₀ :: r)).sum = Q (r.getLastD p₀) lam (NRCS.S (compositeCN areas)) := by
  unfold incComposite cumComposite
  rw [List.map_cons, sum_diffs]
  simp only [qOf_real, sOf_real]
  rw [Q_eq_zero_of_le h0, sub_zero]
  cases r using List.reverseRecOn with
  | nil => simp [Q_eq_zero_of_le h0]
  | append_singleton l x _ => simp

/-- **No step yields more runoff than the rain that fell in it (composite CN)**: for a valid
composite CN and a table that never decreases, `ΔQᵢ ≤ ΔPᵢ` at every step. -/
theorem incComposite_le_rain (hCN0 : 0 < compositeCN areas) (hCN : compositeCN areas ≤ 100)
    (hP : ps.IsChain (· ≤ ·)) :
    ∀ i, i < (incComposite lam areas ps).length →
      (incComposite lam areas ps).getD i 0 ≤ (diffs ps).getD i 0 := by
  intro i hi
  have hlen : i + 1 < ps.length := by
    simp [incComposite, length_diffs, cumComposite] at hi; omega
  rw [incComposite_eq_incQ lam areas ps i hlen, getD_diffs ps i hlen]
  have hstep : ps.getD i 0 ≤ ps.getD (i + 1) 0 := by
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hlen]
    exact List.isChain_iff_getElem.mp hP i hlen
  exact incQ_le_incP (S_nonneg hCN0 hCN) hstep

/-! ## Separate subareas: properties over ℝ -/

/-- Subarea runoff is never negative when area fractions are `≥ 0` and every CN is valid. -/
theorem qSub_nonneg (hw : ∀ a ∈ areas, 0 ≤ a.1) (hc : ∀ a ∈ areas, 0 < a.2 ∧ a.2 ≤ 100) (P : ℝ) :
    0 ≤ qSub lam areas P := by
  unfold qSub
  apply List.sum_nonneg
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg (hw a ha) (Q_nonneg (S_nonneg (hc a ha).1 (hc a ha).2))

/-- Subarea runoff never decreases as cumulative rainfall rises. -/
theorem qSub_mono (hw : ∀ a ∈ areas, 0 ≤ a.1) (hc : ∀ a ∈ areas, 0 < a.2 ∧ a.2 ≤ 100) {P P' : ℝ}
    (h : P ≤ P') : qSub lam areas P ≤ qSub lam areas P' := by
  unfold qSub
  induction areas with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : a.1 * qOf P lam (sOf a.2) ≤ a.1 * qOf P' lam (sOf a.2) :=
      mul_le_mul_of_nonneg_left
        (Q_mono_P (S_nonneg (hc a (by simp)).1 (hc a (by simp)).2) h) (hw a (by simp))
    have h2 := ih (fun b hb => hw b (by simp [hb])) (fun b hb => hc b (by simp [hb]))
    linarith

/-- **No negative runoff increments (separate subareas)**: with area fractions `≥ 0`, every CN
valid, and a rainfall table that never decreases, every step's runoff is `≥ 0`. -/
theorem incSubarea_nonneg (hw : ∀ a ∈ areas, 0 ≤ a.1) (hc : ∀ a ∈ areas, 0 < a.2 ∧ a.2 ≤ 100)
    (hP : ps.IsChain (· ≤ ·)) : ∀ x ∈ incSubarea lam areas ps, 0 ≤ x := by
  apply diffs_nonneg_of
  unfold cumSubarea
  rw [List.isChain_map]
  exact hP.imp fun a b hab => qSub_mono hw hc hab

/-- Subarea runoff is zero before any subarea's initial abstraction is met. -/
theorem qSub_eq_zero {P : ℝ} (hP : ∀ a ∈ areas, P ≤ Ia lam (NRCS.S a.2)) : qSub lam areas P = 0 := by
  unfold qSub
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  rw [sOf_real, qOf_real, Q_eq_zero_of_le (hP a ha), mul_zero]

/-- **The step runoffs add up to the runoff from the total rainfall (separate subareas)**: if
the table starts before any subarea produces runoff, the increments add up to
`Q_sub(Pₙ) = Σ wₖ Q(Pₙ, CNₖ)`. -/
theorem sum_incSubarea (p₀ : ℝ) (r : List ℝ) (h0 : ∀ a ∈ areas, p₀ ≤ Ia lam (NRCS.S a.2)) :
    (incSubarea lam areas (p₀ :: r)).sum = qSub lam areas (r.getLastD p₀) := by
  unfold incSubarea cumSubarea
  rw [List.map_cons, sum_diffs, qSub_eq_zero h0, sub_zero]
  cases r using List.reverseRecOn with
  | nil => simp [qSub_eq_zero h0]
  | append_singleton l x _ => simp

/-- **Subarea increments are the area-weighted sum of each subarea's Module 1 increments**:
the `i`-th step's subarea runoff is `Σₖ wₖ · incQ(P, λ, S(CNₖ), i)`. -/
theorem incSubarea_eq (i : ℕ) (hi : i + 1 < ps.length) :
    (incSubarea lam areas ps).getD i 0 =
      (areas.map fun a => a.1 * incQ (rainAt ps) lam (NRCS.S a.2) i).sum := by
  rw [incSubarea, getD_diffs _ i (by simpa [cumSubarea] using hi)]
  simp only [cumSubarea, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (show i < ps.length by omega),
    Option.map_some, Option.getD_some, qSub]
  have e : ∀ S', incQ (rainAt ps) lam S' i = qOf ps[i + 1] lam S' - qOf ps[i] lam S' := by
    intro S'
    simp [incQ, rainAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (show i < ps.length by omega), qOf_real]
  simp only [e, sOf_real]
  clear e
  induction areas with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    ring

/-- **One land cover: both methods agree.** A watershed with a single subarea (area fraction 1)
gives the same step runoff by the composite-CN and the separate-subarea method. -/
theorem incSubarea_single (CN : ℝ) :
    incSubarea lam [(1, CN)] ps = incComposite lam [(1, CN)] ps := by
  have h : qSub lam [(1, CN)] = fun P => qOf P lam (sOf CN) := by
    funext P; simp [qSub]
  simp [incSubarea, incComposite, cumSubarea, cumComposite, compositeCN, h]

end Real

/-! ## Checking the rainfall table -/

/-- **What a passed check guarantees**: a non-empty table that starts at a non-negative depth and
never decreases, which is what the theorems above need. -/
theorem checkRain_ok [LinearOrder α] [OfNat α 0] {ps : List α} (h : checkRain ps = .ok ()) :
    ∃ p r, ps = p :: r ∧ 0 ≤ p ∧ ps.IsChain (· ≤ ·) := by
  unfold checkRain at h
  split at h
  · simp at h
  · rename_i p r
    split_ifs at h with hp
    split at h
    · simp at h
    · rename_i hb
      have := (Routing.Table.firstBreak_eq_none_iff _ _ _).1 hb
      exact ⟨p, r, rfl, hp, by simpa using this⟩

/-! ## NEH 630 Example 16-1, Table 16-3, over exact fractions -/

/-- Table 16-3, column 2: accumulated rainfall (in) at 0.0, 0.3, …, 6.0 h (21 rows). -/
def ex161P : List ℚ :=
  [0, 0.37, 0.87, 1.40, 1.89, 2.24, 2.48, 2.63, 2.70, 2.70, 2.70,
   2.71, 2.77, 2.91, 3.20, 3.62, 4.08, 4.43, 4.70, 4.90, 5.00]

/-- Table 16-3, column 3 as printed: accumulated runoff (in) for CN 85. -/
def ex161Q : List ℚ :=
  [0, 0, 0.12, 0.39, 0.72, 0.98, 1.16, 1.28, 1.34, 1.34, 1.34,
   1.35, 1.40, 1.51, 1.76, 2.12, 2.54, 2.85, 3.09, 3.28, 3.37]

/-- Table 16-3, column 4 as printed: incremental runoff (in) in each 0.3-h step (20 steps). -/
def ex161dQ : List ℚ :=
  [0.00, 0.12, 0.27, 0.33, 0.26, 0.18, 0.12, 0.06, 0.00, 0.00,
   0.01, 0.05, 0.11, 0.25, 0.36, 0.42, 0.31, 0.24, 0.19, 0.09]

/-- The watershed of Example 16-1: one land cover, CN 85 (area fraction 1). -/
def ex161Areas : List (ℚ × ℚ) := [(1, 85)]

/-- Round to the nearest 0.01 in (halves up), as the handbook prints. -/
def round2 (x : ℚ) : ℚ := (⌊x * 100 + 1 / 2⌋ : ℚ) / 100

/-- The rainfall table of Example 16-1 passes the check. -/
theorem ex161_rain_ok : checkRain ex161P = .ok () := by decide +kernel

/-- CN 85 gives `S = 30/17 = 1.7647` in and, with λ = 0.2, `Iₐ = 6/17 = 0.3529` in. -/
theorem ex161_S : sOf (compositeCN ex161Areas) = 30 / 17 ∧
    (1 / 5 : ℚ) * sOf (compositeCN ex161Areas) = 6 / 17 := by
  decide +kernel

/-- **Table 16-3, column 3 reproduced**: the exact accumulated runoff, rounded to 0.01 in,
matches every printed row except 4.8 h. There the rainfall is 4.08 in, the exact runoff is
2.5294 in (between 2.529 and 2.530, so not a borderline rounding case) and the handbook prints
2.54; the correct rounded value is 2.53. -/
theorem ex161_col3 :
    (cumComposite (1 / 5) ex161Areas ex161P).map round2 = ex161Q.set 16 2.53 ∧
      ex161Q.getD 16 0 = 2.54 ∧
      2.529 < (cumComposite (1 / 5) ex161Areas ex161P).getD 16 0 ∧
      (cumComposite (1 / 5) ex161Areas ex161P).getD 16 0 < 2.53 := by
  decide +kernel

/-- **How the handbook gets column 4**: the printed incremental runoff is exactly the
difference of neighbouring printed (rounded) cumulative values, in every one of the 20 steps.
With the corrected 2.53 the two steps around 4.8 h would read 0.41 and 0.32 instead of 0.42 and
0.31; the total is unchanged. -/
theorem ex161_col4 :
    diffs ex161Q = ex161dQ ∧
      diffs ((cumComposite (1 / 5) ex161Areas ex161P).map round2) =
        (ex161dQ.set 15 0.41).set 16 0.32 := by
  decide +kernel

/-- **The exact increments against the printed column**: the exact step runoffs (no rounding)
are never negative, add up to the exact storm runoff `Q(5.00 in) = 3.3681` in (printed total
3.37), and differ from the printed column 4 by less than 0.012 in at every step (largest at
4.8 h, from the 2.54 misprint: exact 0.4082 against printed 0.42). -/
theorem ex161_exact :
    (∀ x ∈ incComposite (1 / 5) ex161Areas ex161P, 0 ≤ x) ∧
      (incComposite (1 / 5) ex161Areas ex161P).sum =
        (cumComposite (1 / 5) ex161Areas ex161P).getD 20 0 ∧
      3.368 < (incComposite (1 / 5) ex161Areas ex161P).sum ∧
      (incComposite (1 / 5) ex161Areas ex161P).sum < 3.369 ∧
      ((incComposite (1 / 5) ex161Areas ex161P).zip ex161dQ).all
        (fun p => decide (|p.1 - p.2| < 0.012)) = true ∧
      ex161dQ.sum = 3.37 := by
  decide +kernel

/-- **Rounding each step on its own does not give the printed column**: rounding each exact step
runoff to 0.01 in differs from the printed column 4 at 7 of the 20 steps (by 0.01 in each time).
The handbook rounds the running total first and then takes differences (`ex161_col4`). -/
theorem ex161_round_each :
    (((incComposite (1 / 5) ex161Areas ex161P).map round2).zip ex161dQ).countP
        (fun p => p.1 ≠ p.2) = 7 ∧
      (((incComposite (1 / 5) ex161Areas ex161P).map round2).zip ex161dQ).all
        (fun p => decide (|p.1 - p.2| ≤ 0.01)) = true := by
  decide +kernel

/-- **The handbook table is a value of Module 1's formula**: the exact step runoffs of
Example 16-1, read as real numbers, are Module 1's `incQ` for CN 85 and λ = 0.2. -/
theorem ex161_is_module1 (i : ℕ) (hi : i < 20) :
    (((incComposite (1 / 5) ex161Areas ex161P).getD i 0 : ℚ) : ℝ) =
      incQ (rainAt (ex161P.map fun x : ℚ => (x : ℝ))) (1 / 5) (NRCS.S 85) i := by
  have hl : ex161P.length = 21 := rfl
  have h1 : (((incComposite (1 / 5) ex161Areas ex161P).getD i 0 : ℚ) : ℝ) =
      ((incComposite (1 / 5) ex161Areas ex161P).map fun x : ℚ => (x : ℝ)).getD i 0 := by
    have := List.getD_map (l := incComposite (1 / 5) ex161Areas ex161P) (n := i) (d := (0 : ℚ))
      (fun x : ℚ => (x : ℝ))
    simpa using this.symm
  rw [h1, incComposite_cast, incComposite_eq_incQ _ _ _ i (by simp [hl]; omega)]
  norm_num [ex161Areas, compositeCN]

end Chain
