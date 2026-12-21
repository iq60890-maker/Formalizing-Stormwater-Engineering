/-
Routing — Step 6: the pond step solved for the water level; the link from stage–storage
(Module 4) and outlets (Module 5) to routing; when a step has a solution, and what to do when it
has none (Stage A, gap 3).

Source: USDA-NRCS, National Engineering Handbook Part 630, Chapter 17, Flood Routing
        (210-VI-NEH, Amend. 69, April 2014), §630.1702(e)–(f), eq. 17-2, eq. 17-3 and the
        negative-outflow warning, pp. 17-9 to 17-11.

Eq. 17-3 with storage `S = V(h)` and outflow `O = Q(h)` both read at the water level `h`:

  ψ(h₂) = (I₁ + I₂)/2 + φ(h₁),   ψ(h) = V(h)/Δt + Q(h)/2,   φ(h) = V(h)/Δt − Q(h)/2.

This is the handbook's equation, unchanged; only the unknown is the level `h₂` instead of the
outflow `O₂`. Solving for the level connects the stage–storage curve `V` (Module 4) and the
rating `Q` (Module 5) to routing directly. It also works for a pond with a permanent pool below
the lowest outlet, where `Q = 0` over a range of levels, so storage is not a function of outflow
and the outflow form `S(O)` does not exist.

Main results: the level step is exactly eq. 17-2 (so `mass_balance` applies to it); `ψ` rises
strictly and has no jumps when storage rises strictly and the rating never falls, for a pond
given by an area curve `A(z)` and a riser, or by tables; a level in `[lo, hi]` solving the step
exists **if and only if** `ψ(lo) ≤ r ≤ ψ(hi)`, and it is then unique; `ψ(h₀) = 0` at the pond
bottom; the bracket check returns a named error, never a number, when the step has no solution,
and each error is sound (no level in the range solves the step); with no inflow, the step falls
below the bottom exactly when `Δt > 2V/Q`, the handbook's negative-outflow condition.

The bracket check is written once for any number type; the theorems hold over exact fractions
and real numbers, not over Float.

Units: any consistent units (NEH Table 17-2).
-/
import StormwaterLean.Routing.Table
import StormwaterLean.Outlets.Riser
import StormwaterLean.StageStorage.Basic

namespace Routing

namespace Pond

open Set

variable {α : Type*}

/-! ## Definitions (any number type) -/

/-- **Storage indication at level `h`**: `ψ(h) = V(h)/Δt + Q(h)/2` (right-hand side of eq. 17-3). -/
def psi [Add α] [Div α] [OfNat α 2] (V Q : α → α) (Δt h : α) : α := V h / Δt + Q h / 2

/-- **Carried term at level `h`**: `φ(h) = V(h)/Δt − Q(h)/2`. -/
def phi [Sub α] [Div α] [OfNat α 2] (V Q : α → α) (Δt h : α) : α := V h / Δt - Q h / 2

/-- **The known side of a step** from level `h₁` with inflows `I₁, I₂`:
`r = (I₁ + I₂)/2 + φ(h₁)`. -/
def rhs [Add α] [Sub α] [Div α] [OfNat α 2] (V Q : α → α) (Δt I₁ I₂ h₁ : α) : α :=
  (I₁ + I₂) / 2 + phi V Q Δt h₁

/-- Why a routing step cannot be solved. -/
inductive StepError (α : Type*)
  /-- `Δt ≤ 0`, the bracket is empty, or a value is not comparable with itself (a Float NaN). -/
  | invalidInput
  /-- The step needs a level below the bottom of the bracket: `r < ψ(lo)`. For a pond bottom
  (`ψ = 0`) this means negative outflow: `Δt` is too long on the recession (NEH p. 17-11). -/
  | belowBottom (r bottom : α)
  /-- The step needs a level above the top of the bracket: `r > ψ(hi)`. The water would rise
  above the data: overtopping, or a table that stops too low. -/
  | aboveTop (r top : α)
  deriving Repr, DecidableEq

/-- **Bracket check**: accepts the step only when `Δt > 0`, `lo < hi` and
`ψ(lo) ≤ r ≤ ψ(hi)`; otherwise returns the reason. The self-comparisons `r ≤ r`, `ψ(lo) ≤ ψ(lo)`,
`ψ(hi) ≤ ψ(hi)` always hold for real numbers; they catch a Float NaN, which fails every
comparison and would otherwise pass. -/
def checkBracket [LT α] [LE α] [DecidableLT α] [DecidableLE α] [OfNat α 0] (ψ : α → α)
    (Δt lo hi r : α) : Except (StepError α) Unit :=
  if ¬ (0 < Δt ∧ lo < hi ∧ r ≤ r ∧ ψ lo ≤ ψ lo ∧ ψ hi ≤ ψ hi) then .error .invalidInput
  else if r < ψ lo then .error (.belowBottom r (ψ lo))
  else if ψ hi < r then .error (.aboveTop r (ψ hi))
  else .ok ()

/-! ## The level step is the handbook's continuity equation -/

/-- **The level step is eq. 17-2**: for `Δt > 0`, `ψ(h₂) = (I₁ + I₂)/2 + φ(h₁)` holds exactly when
continuity holds with storages `V(h₁), V(h₂)` and outflows `Q(h₁), Q(h₂)`. -/
theorem step_iff_continuity {V Q : ℝ → ℝ} {Δt : ℝ} (hΔt : 0 < Δt) (I₁ I₂ h₁ h₂ : ℝ) :
    psi V Q Δt h₂ = rhs V Q Δt I₁ I₂ h₁ ↔
      Continuity Δt I₁ I₂ (Q h₁) (Q h₂) (V h₁) (V h₂) := by
  unfold psi rhs phi Continuity
  constructor
  · intro h; field_simp at h; linarith
  · intro h; field_simp; linarith

/-- A routing solved for the level: every step satisfies the level form of eq. 17-3. -/
def IsRoutingH (V Q : ℝ → ℝ) (Δt : ℝ) (I h : ℕ → ℝ) : Prop :=
  ∀ n, psi V Q Δt (h (n + 1)) = rhs V Q Δt (I n) (I (n + 1)) (h n)

/-- **Mass balance for the level form**: over `N` steps, inflow volume − outflow volume =
`V(h_N) − V(h_0)`, exactly. -/
theorem IsRoutingH.mass_balance {V Q : ℝ → ℝ} {Δt : ℝ} {I h : ℕ → ℝ} (hΔt : 0 < Δt)
    (hR : IsRoutingH V Q Δt I h) (N : ℕ) :
    ∑ n ∈ Finset.range N, Δt / 2 * (I n + I (n + 1)) -
        ∑ n ∈ Finset.range N, Δt / 2 * (Q (h n) + Q (h (n + 1))) = V (h N) - V (h 0) :=
  Routing.mass_balance Δt I (fun n => Q (h n)) (fun n => V (h n))
    (fun n => (step_iff_continuity hΔt _ _ _ _).1 (hR n)) N

/-! ## The link: storage rises, the rating never falls, so `ψ` rises -/

section Order

variable [Field α] [LinearOrder α] [IsStrictOrderedRing α]

/-- `ψ = φ + Q`: the two differ by the outflow. -/
theorem psi_eq_phi_add (V Q : α → α) (Δt h : α) : psi V Q Δt h = phi V Q Δt h + Q h := by
  unfold psi phi
  have := add_halves (Q h)
  linarith

/-- **ψ rises strictly** when storage rises strictly and the rating never falls (`Δt > 0`). -/
theorem psi_strictMonoOn {V Q : α → α} {s : Set α} {Δt : α} (hΔt : 0 < Δt)
    (hV : StrictMonoOn V s) (hQ : MonotoneOn Q s) : StrictMonoOn (psi V Q Δt) s := by
  intro x hx y hy hxy
  unfold psi
  have h1 : V x / Δt < V y / Δt := div_lt_div_of_pos_right (hV hx hy hxy) hΔt
  have h2 : Q x / 2 ≤ Q y / 2 := div_le_div_of_nonneg_right (hQ hx hy hxy.le) zero_le_two
  linarith

omit [LinearOrder α] [IsStrictOrderedRing α] in
/-- **At the pond bottom ψ = 0**: no storage and no outflow there. -/
theorem psi_bottom {V Q : α → α} {Δt h₀ : α} (hV : V h₀ = 0) (hQ : Q h₀ = 0) :
    psi V Q Δt h₀ = 0 := by
  simp [psi, hV, hQ]

/-- **The known side is non-negative** when inflows are non-negative and
`Q(h₁)/2 ≤ V(h₁)/Δt` (the handbook's `Δt ≤ 2S/O`), so a pond-bottom bracket (`ψ(h₀) = 0`) never
reports `belowBottom` under that condition. -/
theorem rhs_nonneg {V Q : α → α} {Δt I₁ I₂ h₁ : α} (hI₁ : 0 ≤ I₁) (hI₂ : 0 ≤ I₂)
    (hc : Q h₁ / 2 ≤ V h₁ / Δt) : 0 ≤ rhs V Q Δt I₁ I₂ h₁ := by
  unfold rhs phi
  have : 0 ≤ (I₁ + I₂) / 2 := by positivity
  linarith

/-- **With no inflow, the step falls below a pond bottom exactly when `Q(h₁)/2 > V(h₁)/Δt`**,
i.e. `Δt > 2V/Q`: the handbook's negative-outflow warning (NEH pp. 17-10/11), here as the
`belowBottom` case of the level form. -/
theorem recession_below_iff {V Q : α → α} {Δt h₀ h₁ : α} (hV : V h₀ = 0) (hQ : Q h₀ = 0) :
    rhs V Q Δt 0 0 h₁ < psi V Q Δt h₀ ↔ V h₁ / Δt < Q h₁ / 2 := by
  rw [psi_bottom hV hQ]
  unfold rhs phi
  constructor <;> intro h <;> linarith

/-! ## The bracket check -/

omit [IsStrictOrderedRing α] in
/-- **What a passed bracket check means**: `Δt > 0`, `lo < hi` and `ψ(lo) ≤ r ≤ ψ(hi)`. -/
theorem checkBracket_eq_ok_iff (ψ : α → α) (Δt lo hi r : α) :
    checkBracket ψ Δt lo hi r = .ok () ↔ 0 < Δt ∧ lo < hi ∧ ψ lo ≤ r ∧ r ≤ ψ hi := by
  unfold checkBracket
  by_cases h : 0 < Δt ∧ lo < hi
  · simp only [h, le_refl, and_self, not_true_eq_false, ↓reduceIte, true_and]
    by_cases h1 : r < ψ lo
    · simp [h1]
    · by_cases h2 : ψ hi < r
      · simp [h1, h2]
      · simp [h1, h2, not_lt.1 h1, not_lt.1 h2]
  · have : ¬ (0 < Δt ∧ lo < hi ∧ r ≤ r ∧ ψ lo ≤ ψ lo ∧ ψ hi ≤ ψ hi) := fun h' => h ⟨h'.1, h'.2.1⟩
    simp only [this, not_false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
    exact fun h' => h ⟨h'.1, h'.2.1⟩

omit [IsStrictOrderedRing α] in
/-- **`belowBottom` is sound**: if the check reports it and `ψ` never falls on `[lo, hi]`, no
level in `[lo, hi]` solves the step. -/
theorem no_root_of_belowBottom {ψ : α → α} {Δt lo hi r r' b : α}
    (hψ : MonotoneOn ψ (Icc lo hi)) (h : checkBracket ψ Δt lo hi r = .error (.belowBottom r' b)) :
    ∀ x ∈ Icc lo hi, ψ x ≠ r := by
  unfold checkBracket at h
  split_ifs at h with h0 h1 h2 <;> simp at h
  intro x hx hxr
  have := hψ ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1
  rw [hxr] at this
  exact absurd this (not_le.2 ‹r < ψ lo›)

omit [IsStrictOrderedRing α] in
/-- **`aboveTop` is sound**: if the check reports it and `ψ` never falls on `[lo, hi]`, no level
in `[lo, hi]` solves the step. -/
theorem no_root_of_aboveTop {ψ : α → α} {Δt lo hi r r' t : α}
    (hψ : MonotoneOn ψ (Icc lo hi)) (h : checkBracket ψ Δt lo hi r = .error (.aboveTop r' t)) :
    ∀ x ∈ Icc lo hi, ψ x ≠ r := by
  unfold checkBracket at h
  split_ifs at h with h0 h1 h2 <;> simp at h
  intro x hx hxr
  have := hψ hx ⟨hx.1.trans hx.2, le_rfl⟩ hx.2
  rw [hxr] at this
  exact absurd this (not_le.2 ‹ψ hi < r›)

omit [IsStrictOrderedRing α] in
/-- A passed check with valid inputs never reports `invalidInput` for real or rational numbers:
`invalidInput` happens exactly when `Δt ≤ 0` or `lo ≥ hi`. -/
theorem checkBracket_eq_invalid_iff (ψ : α → α) (Δt lo hi r : α) :
    checkBracket ψ Δt lo hi r = .error .invalidInput ↔ ¬ (0 < Δt ∧ lo < hi) := by
  unfold checkBracket
  by_cases h : 0 < Δt ∧ lo < hi
  · simp only [h, le_refl, and_self, not_true_eq_false, ↓reduceIte, iff_false]
    split_ifs <;> simp
  · have : ¬ (0 < Δt ∧ lo < hi ∧ r ≤ r ∧ ψ lo ≤ ψ lo ∧ ψ hi ≤ ψ hi) := fun h' => h ⟨h'.1, h'.2.1⟩
    simp [h]

end Order

/-! ## Existence and uniqueness (real numbers) -/

/-- **A step has a solution in `[lo, hi]` if and only if `ψ(lo) ≤ r ≤ ψ(hi)`** (ψ continuous and
never falling on `[lo, hi]`). The "if" is the intermediate value theorem; the "only if" is
monotonicity. -/
theorem root_exists_iff {ψ : ℝ → ℝ} {lo hi r : ℝ} (hle : lo ≤ hi)
    (hc : ContinuousOn ψ (Icc lo hi)) (hψ : MonotoneOn ψ (Icc lo hi)) :
    (∃ x ∈ Icc lo hi, ψ x = r) ↔ ψ lo ≤ r ∧ r ≤ ψ hi := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hψ ⟨le_rfl, hle⟩ hx hx.1, hψ hx ⟨hle, le_rfl⟩ hx.2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨x, hx, hxr⟩ := intermediate_value_Icc hle hc ⟨h1, h2⟩
    exact ⟨x, hx, hxr⟩

/-- **…and then exactly one** when ψ rises strictly. -/
theorem root_existsUnique {ψ : ℝ → ℝ} {lo hi r : ℝ} (hle : lo ≤ hi)
    (hc : ContinuousOn ψ (Icc lo hi)) (hψ : StrictMonoOn ψ (Icc lo hi))
    (hr : ψ lo ≤ r ∧ r ≤ ψ hi) : ∃! x, x ∈ Icc lo hi ∧ ψ x = r := by
  obtain ⟨x, hx, hxr⟩ := (root_exists_iff hle hc hψ.monotoneOn).2 hr
  exact ⟨x, ⟨hx, hxr⟩, fun y ⟨hy, hyr⟩ => hψ.injOn hy hx (hyr.trans hxr.symm)⟩

/-- **A passed bracket check guarantees exactly one solving level** in `[lo, hi]`. -/
theorem existsUnique_of_checkBracket {ψ : ℝ → ℝ} {Δt lo hi r : ℝ}
    (hc : ContinuousOn ψ (Icc lo hi)) (hψ : StrictMonoOn ψ (Icc lo hi))
    (h : checkBracket ψ Δt lo hi r = .ok ()) : ∃! x, x ∈ Icc lo hi ∧ ψ x = r := by
  obtain ⟨-, hlh, h1, h2⟩ := (checkBracket_eq_ok_iff ψ Δt lo hi r).1 h
  exact root_existsUnique hlh.le hc hψ ⟨h1, h2⟩

/-- ψ has no jumps when storage and rating have none. -/
theorem psi_continuousOn {V Q : ℝ → ℝ} {s : Set ℝ} (Δt : ℝ) (hV : ContinuousOn V s)
    (hQ : ContinuousOn Q s) : ContinuousOn (psi V Q Δt) s :=
  (hV.div_const Δt).add (hQ.div_const 2)

/-! ## Ponds from Modules 4 and 5 -/

/-- **Storage from an area curve rises strictly** at every level when the area is continuous and
positive (Module 4, `storage_strictMono`). -/
theorem storage_strictMono' {A : ℝ → ℝ} (hA : Continuous A) (hpos : ∀ z, 0 < A z) (h₀ : ℝ) :
    StrictMono (Storage.storage A h₀) :=
  fun _ _ hxy => Storage.storage_strictMono hA hxy fun z _ => hpos z

/-- **A pond from an area curve and a riser**: ψ rises strictly and has no jumps at every level.
This is the missing Lean link from Modules 4 and 5 to Module 6. -/
theorem riserPond_psi {A : ℝ → ℝ} (hA : Continuous A) (hpos : ∀ z, 0 < A z) (h₀ : ℝ)
    {Cw L Cd a g : ℝ} (hC : 0 < Cw) (hL : 0 < L) (hCd : 0 < Cd) (ha : 0 < a) (hg : 0 < g)
    (crest : ℝ) {Δt : ℝ} (hΔt : 0 < Δt) :
    StrictMono (psi (Storage.storage A h₀) (Outlets.riserQ Cw L Cd a g crest) Δt) ∧
      Continuous (psi (Storage.storage A h₀) (Outlets.riserQ Cw L Cd a g crest) Δt) := by
  constructor
  · have := psi_strictMonoOn (s := univ) hΔt ((storage_strictMono' hA hpos h₀).strictMonoOn univ)
      ((Outlets.riserQ_monotone hC hL hCd ha hg crest).monotoneOn _)
    exact strictMonoOn_univ.1 this
  · rw [← continuousOn_univ]
    exact psi_continuousOn Δt (Storage.storage_continuous hA h₀).continuousOn
      (Outlets.riserQ_continuous Cw L Cd a g crest).continuousOn

/-- **The same with a barrel cap** (EFH eq. 3-12). -/
theorem riserBarrelPond_psi {A : ℝ → ℝ} (hA : Continuous A) (hpos : ∀ z, 0 < A z) (h₀ : ℝ)
    {Cw L Cd a g ab Km Kp Lb : ℝ} (hC : 0 < Cw) (hL : 0 < L) (hCd : 0 < Cd) (ha : 0 < a)
    (hg : 0 < g) (hab : 0 ≤ ab) (hK : 0 < 1 + Km + Kp * Lb) (crest outlet : ℝ) {Δt : ℝ}
    (hΔt : 0 < Δt) :
    StrictMono (psi (Storage.storage A h₀)
        (Outlets.riserBarrelQ Cw L Cd a g crest ab Km Kp Lb outlet) Δt) ∧
      Continuous (psi (Storage.storage A h₀)
        (Outlets.riserBarrelQ Cw L Cd a g crest ab Km Kp Lb outlet) Δt) := by
  constructor
  · have := psi_strictMonoOn (s := univ) hΔt ((storage_strictMono' hA hpos h₀).strictMonoOn univ)
      ((Outlets.riserBarrelQ_monotone hC hL hCd ha hg hab hK crest outlet).monotoneOn _)
    exact strictMonoOn_univ.1 this
  · rw [← continuousOn_univ]
    exact psi_continuousOn Δt (Storage.storage_continuous hA h₀).continuousOn
      (Outlets.riserBarrelQ_continuous Cw L Cd a g ab Km Kp Lb crest outlet).continuousOn

/-- **At the bottom of a riser pond ψ = 0** (riser crest at or above the bottom). -/
theorem riserPond_psi_bottom (A : ℝ → ℝ) (h₀ Cw L Cd a g crest Δt : ℝ) (hcr : h₀ ≤ crest) :
    psi (Storage.storage A h₀) (Outlets.riserQ Cw L Cd a g crest) Δt h₀ = 0 :=
  psi_bottom (Storage.storage_self A h₀) (Outlets.riserQ_of_le hcr)

/-- The level where a table can be read (both the storage and the discharge table). -/
def tableDomain (tV tQ : List (ℝ × ℝ)) : Set ℝ :=
  {h | (Table.seg tV h).isSome ∧ (Table.seg tQ h).isSome}

/-- **A pond given by tables** (elevation–storage with storage rising strictly, elevation–discharge
with discharge never falling, as in NEH Table 17-11): ψ rises strictly and has no jumps wherever
both tables can be read. -/
theorem tablePond_psi {tV tQ : List (ℝ × ℝ)} (hXV : Table.StrictX tV) (hYV : Table.StrictY tV)
    (hXQ : Table.StrictX tQ) (hYQ : Table.MonoY tQ) {Δt : ℝ} (hΔt : 0 < Δt) :
    StrictMonoOn (psi (fun h => (Table.seg tV h).getD 0) (fun h => (Table.seg tQ h).getD 0) Δt)
        (tableDomain tV tQ) ∧
      ContinuousOn (psi (fun h => (Table.seg tV h).getD 0) (fun h => (Table.seg tQ h).getD 0) Δt)
        (tableDomain tV tQ) := by
  constructor
  · refine psi_strictMonoOn hΔt ?_ ?_
    · intro x hx y hy hxy
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hx.1
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hy.1
      simp only [hu, hv, Option.getD_some]
      exact Table.seg_strictMono hXV hYV hxy hu hv
    · intro x hx y hy hxy
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hx.2
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hy.2
      simp only [hu, hv, Option.getD_some]
      exact Table.seg_mono hXQ hYQ hxy hu hv
  · exact psi_continuousOn Δt ((Table.continuousOn_seg hXV).mono fun _ h => h.1)
      ((Table.continuousOn_seg hXQ).mono fun _ h => h.2)

/-! ## Checks on NEH Example 17-2 (exact arithmetic) -/

/-- Example 17-2 storage (ft³/s-days) at elevation `h`, read from Table 17-11. -/
def ex172V (h : ℚ) : ℚ := (Table.seg (ex172E.zip ex172St) h).getD 0

/-- Example 17-2 discharge (ft³/s) at elevation `h`, read from Table 17-11. -/
def ex172Q (h : ℚ) : ℚ := (Table.seg (ex172E.zip ex172O) h).getD 0

/-- **Example 17-2's pond bottom** (580 ft) has ψ = 0, and the top of the table (595 ft) has
ψ = 2,549 ft³/s with `Δt = 0.5` day, the last value of the handbook's working curve. -/
theorem ex172_psi_ends :
    psi ex172V ex172Q (1 / 2) 580 = 0 ∧ psi ex172V ex172Q (1 / 2) 595 = 2549.5 := by
  decide +kernel

/-- **The bracket check on Example 17-2** (`Δt = 0.5` day, bracket 580–595 ft): the step at
4.5 days (`r = 603`, printed) passes; `r` exactly at either end passes; an inflow large enough to
need `r = 2,600` is reported as above the top (overtopping), with the top value 2,549.5; `r = −1`
(a recession step with too long a `Δt`) is reported as below the bottom; `Δt = 0` and an empty
bracket are invalid input. -/
theorem ex172_checkBracket :
    checkBracket (psi ex172V ex172Q (1 / 2)) (1 / 2) 580 595 603 = .ok () ∧
      checkBracket (psi ex172V ex172Q (1 / 2)) (1 / 2) 580 595 0 = .ok () ∧
      checkBracket (psi ex172V ex172Q (1 / 2)) (1 / 2) 580 595 2549.5 = .ok () ∧
      checkBracket (psi ex172V ex172Q (1 / 2)) (1 / 2) 580 595 2600 =
        .error (.aboveTop 2600 2549.5) ∧
      checkBracket (psi ex172V ex172Q (1 / 2)) (1 / 2) 580 595 (-1) =
        .error (.belowBottom (-1) 0) ∧
      checkBracket (psi ex172V ex172Q 0) 0 580 595 603 = .error .invalidInput ∧
      checkBracket (psi ex172V ex172Q (1 / 2)) (1 / 2) 595 580 603 = .error .invalidInput := by
  decide +kernel

end Pond

end Routing
