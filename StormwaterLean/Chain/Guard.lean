/-
Chain (Stage B) — Step 2: the storm-depth guard `P ≤ 10/(1 + λ)`.

Source: Module 1, Step 7b (`StormwaterLean/NRCS/Composite.lean`): for every storm with
`P ≤ 10/(1 + λ)` inches the area-weighted (composite) CN gives at most the runoff of computing
each subarea separately, for every CN mix (`composite_CN_le`), and for every storm above that
depth some CN mix reverses the order (`composite_CN_gt_exists`). Test watershed: TR-55 (1986)
Example 2-2, "Heavenly Acres" (per-surface split as in `cn-examples/README.md`), with the
storm pattern of NEH 630 Chapter 16, Example 16-1, Table 16-3, scaled to NOAA Atlas 14
24-hour depths at Dyersburg, TN (100-yr 7.49 in, 1000-yr 9.62 in).

Design software that uses one composite CN should say when that choice can overestimate the
runoff. The guard reads the storm depth `P` (the last row of the cumulative rainfall table),
compares it with `10/(1 + λ)` and returns `ok` or `exceeds`, with `P` and the bound.

Main results (rainfall table checked by `checkRain`, `0 ≤ λ < 1`):
* `ok` ⇒ for every CN mix, at every row of the table, the cumulative composite runoff is at most
  the cumulative subarea runoff (`guard_ok_cum`), and so are the running totals of the step
  runoffs (`guard_ok_running`);
* `exceeds` ⇒ there is a two-subarea CN mix whose composite runoff is larger at the last row
  (`guard_exceeds_sharp`), so the bound cannot be raised;
* the two together: `ok` exactly when the order holds for every CN mix at every row
  (`guard_ok_iff`).

The guarantee is about runoff **volume** (cumulative depth), not peak flow: an order between two
running totals does not carry over to the peaks after convolution with a unit hydrograph.

Units: inches.
-/
import StormwaterLean.Chain.RunoffTable
import StormwaterLean.NRCS.Composite

namespace Chain

open NRCS Set

variable {α : Type*}

/-! ## Definitions (any number type) -/

/-- **Result of the storm-depth guard**: `ok P bound` when the storm depth `P` is at most the
bound `10/(1 + λ)`, `exceeds P bound` when it is larger. -/
inductive Guard (α : Type*)
  /-- `P ≤ 10/(1 + λ)`: the composite CN cannot give more runoff than separate subareas. -/
  | ok (P bound : α)
  /-- `P > 10/(1 + λ)`: some CN mix gives more runoff with a composite CN. -/
  | exceeds (P bound : α)
  deriving DecidableEq, Repr

/-- `true` for `ok`, `false` for `exceeds`. -/
def Guard.isOk : Guard α → Bool
  | .ok _ _ => true
  | .exceeds _ _ => false

/-- **The storm-depth guard**: the storm depth is the last row of the cumulative rainfall table;
it is compared with `10/(1 + λ)` in the division-free form `P (1 + λ) ≤ 10`, which is exactly the
hypothesis of Module 1's `composite_CN_le`. -/
def guard [Add α] [Mul α] [Div α] [OfNat α 0] [OfNat α 1] [OfNat α 10] [LE α] [DecidableLE α]
    (lam : α) (ps : List α) : Guard α :=
  if ps.getLastD 0 * (1 + lam) ≤ 10 then .ok (ps.getLastD 0) (10 / (1 + lam))
  else .exceeds (ps.getLastD 0) (10 / (1 + lam))

/-- **Runoff report** (Stage B choice (a)): the guard together with the step runoffs by both
methods, so that both can be routed and both peaks reported. -/
structure RunoffReport (α : Type*) where
  /-- The guard result, with `P` and the bound. -/
  guard : Guard α
  /-- Runoff in each time step, composite CN. -/
  composite : List α
  /-- Runoff in each time step, separate subareas. -/
  subarea : List α
  deriving Repr

/-- Build the runoff report for a CN mix and a cumulative rainfall table. -/
def runoffReport [Add α] [Sub α] [Mul α] [Div α] [HPow α ℕ α] [OfNat α 0] [OfNat α 1]
    [OfNat α 10] [OfNat α 1000] [LE α] [DecidableLE α]
    (lam : α) (areas : List (α × α)) (ps : List α) : RunoffReport α :=
  ⟨guard lam ps, incComposite lam areas ps, incSubarea lam areas ps⟩

/-! ## What the guard returns -/

/-- The guard always reports the storm depth (last row) and the bound `10/(1 + λ)`. -/
theorem guard_values [Add α] [Mul α] [Div α] [OfNat α 0] [OfNat α 1] [OfNat α 10] [LE α]
    [DecidableLE α] (lam : α) (ps : List α) :
    guard lam ps = .ok (ps.getLastD 0) (10 / (1 + lam)) ∨
      guard lam ps = .exceeds (ps.getLastD 0) (10 / (1 + lam)) := by
  unfold guard; split_ifs <;> simp

/-- `ok` exactly when `P (1 + λ) ≤ 10`. -/
theorem guard_isOk_iff [Add α] [Mul α] [Div α] [OfNat α 0] [OfNat α 1] [OfNat α 10] [LE α]
    [DecidableLE α] (lam : α) (ps : List α) :
    (guard lam ps).isOk = true ↔ ps.getLastD 0 * (1 + lam) ≤ 10 := by
  unfold guard
  split_ifs with h
  · simp only [Guard.isOk, true_iff]; exact h
  · simp only [Guard.isOk, Bool.false_eq_true, false_iff]; exact h

/-- Over the real numbers with `λ ≥ 0`: **`ok` exactly when `P ≤ 10/(1 + λ)`**. -/
theorem guard_isOk_iff_le {lam : ℝ} (hl0 : 0 ≤ lam) (ps : List ℝ) :
    (guard lam ps).isOk = true ↔ ps.getLastD 0 ≤ 10 / (1 + lam) := by
  rw [guard_isOk_iff, le_div_iff₀ (by linarith)]

/-! ## Facts about the rainfall table -/

/-- In a table that never decreases, every row is at most the last row. -/
theorem le_getLastD_of_chain {l : List ℝ} (h : l.IsChain (· ≤ ·)) (d : ℝ) :
    ∀ x ∈ l, x ≤ l.getLastD d := by
  induction l generalizing d with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b u =>
      rw [List.isChain_cons_cons] at h
      have ih' := ih h.2 a
      rw [List.getLastD_cons]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1.trans (ih' b (by simp))
      · exact ih' x hx

/-- In a table that never decreases, every row is at least the first row. -/
theorem head_le_of_chain {a : ℝ} {t : List ℝ} (h : (a :: t).IsChain (· ≤ ·)) :
    ∀ x ∈ a :: t, a ≤ x := by
  induction t generalizing a with
  | nil => simp
  | cons b u ih =>
    rw [List.isChain_cons_cons] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · exact h.1.trans (ih h.2 x hx)

/-- A table that passed `checkRain` has every row between `0` and the storm depth. -/
theorem rows_mem_of_checkRain {ps : List ℝ} (h : checkRain ps = .ok ()) :
    ∀ x ∈ ps, 0 ≤ x ∧ x ≤ ps.getLastD 0 := by
  obtain ⟨p, r, rfl, hp, hc⟩ := checkRain_ok h
  intro x hx
  exact ⟨hp.trans (head_le_of_chain hc x hx), le_getLastD_of_chain hc 0 x hx⟩

/-- **Running total of the step changes**: the first `i` steps add up to row `i` minus row `0`. -/
theorem sum_take_diffs [AddCommGroup α] (l : List α) (i : ℕ) (hi : i < l.length) :
    ((diffs l).take i).sum = l.getD i 0 - l.getD 0 0 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i =>
      cases t with
      | nil => simp at hi
      | cons b u =>
        simp only [diffs, List.take_succ_cons, List.sum_cons, List.getD_cons_succ,
          List.getD_cons_zero]
        rw [ih i (by simpa using hi)]
        simp only [List.getD_cons_zero]
        abel

/-! ## CN mixes -/

/-- **A valid CN mix**: area fractions `≥ 0` that add up to 1, and every curve number in
`(0, 100]`. -/
structure ValidMix (areas : List (ℝ × ℝ)) : Prop where
  w_nonneg : ∀ a ∈ areas, 0 ≤ a.1
  w_sum : (areas.map Prod.fst).sum = 1
  cn_mem : ∀ a ∈ areas, a.2 ∈ Ioc (0 : ℝ) 100

/-- **The composite CN of a valid mix is a valid curve number**, in `(0, 100]`. -/
theorem compositeCN_mem {areas : List (ℝ × ℝ)} (h : ValidMix areas) :
    compositeCN areas ∈ Ioc (0 : ℝ) 100 := by
  have e : ∑ i : Fin areas.length, areas[i].1 * areas[i].2 = compositeCN areas :=
    Fin.sum_univ_fun_getElem areas (fun a => a.1 * a.2)
  have ew : ∑ i : Fin areas.length, areas[i].1 = 1 := by
    rw [← h.w_sum]; exact Fin.sum_univ_fun_getElem areas Prod.fst
  have hw : ∀ i : Fin areas.length, 0 ≤ areas[i].1 := fun i => h.w_nonneg _ (List.getElem_mem _)
  have hc : ∀ i : Fin areas.length, areas[i].2 ∈ Ioc (0 : ℝ) 100 :=
    fun i => h.cn_mem _ (List.getElem_mem _)
  rw [← e]
  constructor
  · by_contra hle
    replace hle := not_lt.mp hle
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun i _ => mul_nonneg (hw i) (hc i).1.le)).1
      (le_antisymm hle (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hc i).1.le))
    have : ∑ i : Fin areas.length, areas[i].1 = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rcases mul_eq_zero.mp (hz i hi) with h0 | h0
      · exact h0
      · exact absurd h0 (hc i).1.ne'
    rw [ew] at this; norm_num at this
  · calc ∑ i : Fin areas.length, areas[i].1 * areas[i].2
        ≤ ∑ i : Fin areas.length, areas[i].1 * 100 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i).2 (hw i)
      _ = 100 := by rw [← Finset.sum_mul, ew, one_mul]

/-- **Composite CN ≤ separate subareas, for one rainfall depth** (Module 1's `composite_CN_le`
for a list of subareas): for `0 ≤ P ≤ 10/(1 + λ)` and any valid CN mix, the runoff from the
composite CN is at most the area-weighted subarea runoff. -/
theorem composite_le_qSub {lam P : ℝ} {areas : List (ℝ × ℝ)} (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (h : ValidMix areas) (hP0 : 0 ≤ P) (hPb : P * (1 + lam) ≤ 10) :
    qOf P lam (sOf (compositeCN areas)) ≤ qSub lam areas P := by
  have hc' : ∀ a ∈ areas, 0 < a.2 ∧ a.2 ≤ 100 := h.cn_mem
  rcases hP0.eq_or_lt with rfl | hP
  · have hCN := compositeCN_mem h
    rw [qOf_real, sOf_real, Q_eq_zero_of_le (mul_nonneg hl0 (S_nonneg hCN.1 hCN.2))]
    exact qSub_nonneg h.w_nonneg hc' 0
  · have e : ∑ i : Fin areas.length, areas[i].1 * areas[i].2 = compositeCN areas :=
      Fin.sum_univ_fun_getElem areas (fun a => a.1 * a.2)
    have es : ∑ i : Fin areas.length, areas[i].1 * runoff P areas[i].2 lam = qSub lam areas P :=
      Fin.sum_univ_fun_getElem areas (fun a => a.1 * runoff P a.2 lam)
    have ew : ∑ i : Fin areas.length, areas[i].1 = 1 := by
      rw [← h.w_sum]; exact Fin.sum_univ_fun_getElem areas Prod.fst
    have key := composite_CN_le (Finset.univ : Finset (Fin areas.length))
      (fun i => areas[i].1) (fun i => areas[i].2) hP hl0 hl1 hPb
      (fun i _ => h.w_nonneg _ (List.getElem_mem _)) ew
      (fun i _ => h.cn_mem _ (List.getElem_mem _))
    rw [e, es] at key
    exact key

/-! ## The guard theorems -/

variable {lam : ℝ} {areas : List (ℝ × ℝ)} {ps : List ℝ}

/-- **Guard `ok` ⇒ composite ≤ subareas at every time step.** If the rainfall table passed the
check and the guard returns `ok`, then for every valid CN mix, at every row of the table, the
cumulative runoff from the composite CN is at most the cumulative runoff computed by subareas. -/
theorem guard_ok_cum (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hmix : ValidMix areas)
    (hps : checkRain ps = .ok ()) (hg : (guard lam ps).isOk = true) :
    ∀ i < ps.length, (cumComposite lam areas ps).getD i 0 ≤ (cumSubarea lam areas ps).getD i 0 := by
  intro i hi
  have hb := (guard_isOk_iff lam ps).1 hg
  obtain ⟨h0, hle⟩ := rows_mem_of_checkRain hps ps[i] (List.getElem_mem hi)
  rw [List.getD_eq_getElem _ _ (by simpa [cumComposite] using hi),
    List.getD_eq_getElem _ _ (by simpa [cumSubarea] using hi)]
  simp only [cumComposite, cumSubarea, List.getElem_map]
  exact composite_le_qSub hl0 hl1 hmix h0
    ((mul_le_mul_of_nonneg_right hle (by linarith)).trans hb)

/-- **Guard `ok` ⇒ the running totals of the step runoffs are ordered too.** For a table that
starts at zero rainfall, the composite step runoffs of the first `i` steps add up to at most the
subarea step runoffs of the same steps, for every `i` and every valid CN mix. -/
theorem guard_ok_running (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hmix : ValidMix areas) {r : List ℝ}
    (hps : checkRain (0 :: r) = .ok ()) (hg : (guard lam (0 :: r)).isOk = true) :
    ∀ i < r.length + 1, ((incComposite lam areas (0 :: r)).take i).sum ≤
      ((incSubarea lam areas (0 :: r)).take i).sum := by
  intro i hi
  have hCN := compositeCN_mem hmix
  have hc' : ∀ a ∈ areas, 0 < a.2 ∧ a.2 ≤ 100 := hmix.cn_mem
  rw [incComposite, incSubarea, sum_take_diffs _ i (by simpa [cumComposite] using hi),
    sum_take_diffs _ i (by simpa [cumSubarea] using hi)]
  have hz1 : (cumComposite lam areas (0 :: r)).getD 0 0 = 0 := by
    simp only [cumComposite, List.map_cons, List.getD_cons_zero, qOf_real, sOf_real]
    exact Q_eq_zero_of_le (mul_nonneg hl0 (S_nonneg hCN.1 hCN.2))
  have hz2 : (cumSubarea lam areas (0 :: r)).getD 0 0 = 0 := by
    simp only [cumSubarea, List.map_cons, List.getD_cons_zero]
    exact qSub_eq_zero fun a ha => mul_nonneg hl0 (S_nonneg (hc' a ha).1 (hc' a ha).2)
  rw [hz1, hz2, sub_zero, sub_zero]
  exact guard_ok_cum hl0 hl1 hmix hps hg i (by simpa using hi)

/-- The last row of a non-empty table is row `length − 1`. -/
theorem getD_length_sub_one (l : List ℝ) (d : ℝ) :
    l.getD (l.length - 1) d = l.getLastD d := by
  rw [List.getLastD_eq_getLast? , List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]

/-- **Guard `exceeds` ⇒ the bound is sharp.** If the guard returns `exceeds`, there are two curve
numbers `CN₁ < CN₂ ≤ 100` such that, for the watershed made of two equal halves with these curve
numbers, the composite CN gives strictly **more** cumulative runoff than the subareas at the last
row of the table (Module 1's `composite_CN_gt_exists`). -/
theorem guard_exceeds_sharp (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hg : (guard lam ps).isOk = false) :
    ∃ CN₁ CN₂ : ℝ, 0 < CN₁ ∧ CN₁ < CN₂ ∧ CN₂ ≤ 100 ∧
      ValidMix [(1 / 2, CN₁), (1 / 2, CN₂)] ∧
      (cumSubarea lam [(1 / 2, CN₁), (1 / 2, CN₂)] ps).getD (ps.length - 1) 0 <
        (cumComposite lam [(1 / 2, CN₁), (1 / 2, CN₂)] ps).getD (ps.length - 1) 0 := by
  have hb : 10 < ps.getLastD 0 * (1 + lam) := by
    have := (guard_isOk_iff lam ps).not.1 (by simp [hg])
    exact not_le.mp this
  have hP : 0 < ps.getLastD 0 := by
    by_contra h; replace h := not_lt.mp h; nlinarith
  have hne : ps ≠ [] := by rintro rfl; simp at hP
  obtain ⟨c₁, c₂, h1, h12, h2, hgt⟩ :=
    composite_CN_gt_exists hP hl0 hl1 (by linarith)
  refine ⟨c₁, c₂, h1, h12, h2, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a ha; simp at ha; rcases ha with rfl | rfl <;> norm_num
  · norm_num
  · intro a ha; simp at ha
    rcases ha with rfl | rfl
    · exact ⟨h1, by linarith⟩
    · exact ⟨by linarith, h2⟩
  · have hl : ps.length - 1 < ps.length := by
      have := List.length_pos_iff.mpr hne; omega
    simp only [cumComposite, cumSubarea, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some]
    have hlast : ps[ps.length - 1] = ps.getLastD 0 := by
      rw [← getD_length_sub_one ps 0, List.getD_eq_getElem _ _ hl]
    rw [hlast]
    simp only [qSub, compositeCN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, qOf_real, sOf_real]
    have e : 1 / 2 * c₁ + 1 / 2 * c₂ = (c₁ + c₂) / 2 := by ring
    rw [e]
    unfold runoff at hgt
    linarith

/-- **The guard is exact**: it returns `ok` precisely when, for every valid CN mix and every row
of the table, the composite CN gives at most the subarea runoff. -/
theorem guard_ok_iff (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hps : checkRain ps = .ok ()) :
    (guard lam ps).isOk = true ↔
      ∀ areas : List (ℝ × ℝ), ValidMix areas → ∀ i < ps.length,
        (cumComposite lam areas ps).getD i 0 ≤ (cumSubarea lam areas ps).getD i 0 := by
  constructor
  · intro hg areas hmix
    exact guard_ok_cum hl0 hl1 hmix hps hg
  · intro hall
    by_contra hg
    obtain ⟨c₁, c₂, -, -, -, hmix, hgt⟩ :=
      guard_exceeds_sharp hl0 hl1 (by simpa using hg)
    have hne : ps ≠ [] := by
      obtain ⟨p, r, rfl, -, -⟩ := checkRain_ok hps; simp
    have hl : ps.length - 1 < ps.length := by
      have := List.length_pos_iff.mpr hne; omega
    exact absurd (hall _ hmix _ hl) (not_le.mpr hgt)

/-! ## Test cases over exact fractions -/

/-- NEH 630 Example 16-1 (`P = 5.00` in, λ = 0.2): the guard returns `ok`, bound `25/3 = 8.33` in. -/
theorem ex161_guard : guard (1 / 5 : ℚ) ex161P = .ok 5 (25 / 3) := by decide +kernel

/-- TR-55 Example 2-2, Heavenly Acres, per surface (250 ac): 43.75 ac impervious (CN 98),
56.25 ac Memphis lawns (61), 75 ac Loring lawns (74), 75 ac open space (74), as area fractions.
Composite CN `3011/40 = 75.275` (unrounded). -/
def haAreas : List (ℚ × ℚ) := [(7 / 40, 98), (9 / 40, 61), (3 / 10, 74), (3 / 10, 74)]

/-- The Heavenly Acres areas add up to 1 and the composite CN is 75.275. -/
theorem ha_valid : (haAreas.map Prod.fst).sum = 1 ∧ compositeCN haAreas = 3011 / 40 := by
  decide +kernel

/-- Example 16-1's storm pattern scaled to the 100-yr, 24-hr depth at Dyersburg, 7.49 in. -/
def ha100 : List ℚ := ex161P.map (· * (749 / 500))

/-- Example 16-1's storm pattern scaled to the 1000-yr, 24-hr depth at Dyersburg, 9.62 in. -/
def ha1000 : List ℚ := ex161P.map (· * (962 / 500))

/-- **Below the bound (100-yr, 7.49 in)**: the guard returns `ok`, and at all 21 rows the composite
CN gives at most the subarea runoff, as `guard_ok_cum` guarantees. -/
theorem ha100_ok : checkRain ha100 = .ok () ∧ guard (1 / 5 : ℚ) ha100 = .ok (749 / 100) (25 / 3) ∧
    ((cumComposite (1 / 5) haAreas ha100).zip (cumSubarea (1 / 5) haAreas ha100)).all
      (fun p => decide (p.1 ≤ p.2)) = true := by
  decide +kernel

/-- **Above the bound (1000-yr, 9.62 in)**: the guard returns `exceeds`. For this watershed the
order actually reverses in the last three rows (rainfall 9.04, 9.43 and 9.62 in, above this
mix's own crossover of 8.72 in), and holds in the first 18. At 9.62 in the composite CN gives
6.5593 in against 6.5420 in by subareas, 0.017 in more. -/
theorem ha1000_exceeds :
    checkRain ha1000 = .ok () ∧ guard (1 / 5 : ℚ) ha1000 = .exceeds (481 / 50) (25 / 3) ∧
      ((cumComposite (1 / 5) haAreas ha1000).zip (cumSubarea (1 / 5) haAreas ha1000)).map
          (fun p => decide (p.1 ≤ p.2)) =
        List.replicate 18 true ++ [false, false, false] ∧
      0.017 < (cumComposite (1 / 5) haAreas ha1000).getD 20 0 -
        (cumSubarea (1 / 5) haAreas ha1000).getD 20 0 ∧
      (cumComposite (1 / 5) haAreas ha1000).getD 20 0 -
        (cumSubarea (1 / 5) haAreas ha1000).getD 20 0 < 0.018 := by
  decide +kernel

end Chain
