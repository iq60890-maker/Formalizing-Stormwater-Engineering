/-
NRCS (SCS) Curve Number method — Step 6: runoff from a storm time series.

Source: USDA-NRCS, National Engineering Handbook Part 630, Chapter 10 (incremental runoff from a
        cumulative rainfall distribution) and Chapter 16 (rainfall excess for each time
        increment, used to build the runoff hydrograph); TR-20 computes the same increments;
        TR-55 (1986) Chapter 2, Eqs. 2-1 to 2-4 for the runoff equation itself.

Units convention: as in `StormwaterLean/NRCS/Basic.lean` (depths in inches). Nothing here is
inch-specific: every result holds in any consistent depth unit.

Set-up. A storm is given as a *cumulative* rainfall series `P 0, P 1, …, P n` (the mass curve),
sampled at the ends of `n` time steps. Step `i + 1` runs from time `i` to time `i + 1`. The NRCS
method applies the runoff equation to cumulative rainfall and takes differences:

  `ΔQᵢ = Q(Pᵢ₊₁) − Q(Pᵢ)`,

never the runoff equation applied to each step's own rainfall `ΔPᵢ`.

Contents:
* the increments `incP`, `incQ`, `incF` and a general telescoping lemma `sum_inc`;
* `sum_incQ`: the increments add up to the cumulative runoff, at every time;
* `incQ_nonneg`: a rising mass curve never gives a negative runoff increment;
* `inc_water_balance`: the water balance holds within every time step;
* `incQ_le_incP`: no time step yields more runoff than the rain that fell in it;
* `total_runoff_indep`: total runoff depends only on total rainfall, not on its timing;
* `Q_superadditive`, `sum_Q_incP_le`: treating each time step as its own storm can only
  underestimate runoff.
-/
import StormwaterLean.NRCS.Monotonicity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace NRCS

open Finset

/-! ## Increments of a cumulative series -/

/-- Rainfall during time step `i + 1`: `ΔPᵢ = Pᵢ₊₁ − Pᵢ`, from the cumulative rainfall `P`. -/
def incP (P : ℕ → ℝ) (i : ℕ) : ℝ := P (i + 1) - P i

/-- Runoff produced during time step `i + 1` (the incremental rainfall excess of NEH 630
Ch. 16): `ΔQᵢ = Q(Pᵢ₊₁) − Q(Pᵢ)`, the runoff equation applied to cumulative rainfall. -/
noncomputable def incQ (P : ℕ → ℝ) (lam S : ℝ) (i : ℕ) : ℝ := Q (P (i + 1)) lam S - Q (P i) lam S

/-- Retention added during time step `i + 1`: `ΔFᵢ = F(Pᵢ₊₁) − F(Pᵢ)`. -/
noncomputable def incF (P : ℕ → ℝ) (lam S : ℝ) (i : ℕ) : ℝ := F (P (i + 1)) lam S - F (P i) lam S

/-- **Telescoping.** For any quantity `f` computed from cumulative rainfall, the step-by-step
changes add up to the change over the whole period: `Σᵢ₌₀ⁿ⁻¹ (f(Pᵢ₊₁) − f(Pᵢ)) = f(Pₙ) − f(P₀)`. -/
theorem sum_inc (f : ℝ → ℝ) (P : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (f (P (i + 1)) - f (P i)) = f (P n) - f (P 0) :=
  sum_range_sub (fun i => f (P i)) n

/-- The rainfall increments add up to the rain that fell over the period: `Σ ΔPᵢ = Pₙ − P₀`. -/
theorem sum_incP (P : ℕ → ℝ) (n : ℕ) : ∑ i ∈ range n, incP P i = P n - P 0 :=
  sum_inc id P n

/-- **Step-by-step runoff adds up to the cumulative runoff**: `Σ ΔQᵢ = Q(Pₙ) − Q(P₀)`. -/
theorem sum_incQ (P : ℕ → ℝ) (lam S : ℝ) (n : ℕ) :
    ∑ i ∈ range n, incQ P lam S i = Q (P n) lam S - Q (P 0) lam S :=
  sum_inc (fun x => Q x lam S) P n

/-- The retention increments add up to the retention gained over the period:
`Σ ΔFᵢ = F(Pₙ) − F(P₀)`. -/
theorem sum_incF (P : ℕ → ℝ) (lam S : ℝ) (n : ℕ) :
    ∑ i ∈ range n, incF P lam S i = F (P n) lam S - F (P 0) lam S :=
  sum_inc (fun x => F x lam S) P n

/-- **The incremental method reproduces the TR-55 total.** If the series starts before runoff
has begun (`P₀ ≤ Iₐ`), the runoff increments up to time `n` add up to `Q(Pₙ)`, the runoff
from the cumulative rainfall at that time. -/
theorem sum_incQ_eq_Q {P : ℕ → ℝ} {lam S : ℝ} (h0 : P 0 ≤ Ia lam S) (n : ℕ) :
    ∑ i ∈ range n, incQ P lam S i = Q (P n) lam S := by
  rw [sum_incQ, Q_eq_zero_of_le h0, sub_zero]

/-- A storm that starts dry (`P₀ = 0`, with `λ, S ≥ 0`): the runoff increments add up to `Q(Pₙ)`. -/
theorem sum_incQ_of_dry {P : ℕ → ℝ} {lam S : ℝ} (hP0 : P 0 = 0) (hl : 0 ≤ lam) (hS : 0 ≤ S)
    (n : ℕ) : ∑ i ∈ range n, incQ P lam S i = Q (P n) lam S :=
  sum_incQ_eq_Q (by rw [hP0]; exact Ia_nonneg hl hS) n

/-! ## Signs of the increments -/

/-- **No negative runoff increments**: if cumulative rainfall does not fall during a step
(`Pᵢ ≤ Pᵢ₊₁`), the runoff produced in that step is non-negative (`S ≥ 0`). -/
theorem incQ_nonneg {P : ℕ → ℝ} {lam S : ℝ} (hS : 0 ≤ S) {i : ℕ} (h : P i ≤ P (i + 1)) :
    0 ≤ incQ P lam S i :=
  sub_nonneg.mpr (Q_mono_P hS h)

/-- A cumulative rainfall curve (a mass curve, which never decreases) gives non-negative runoff
in every time step. -/
theorem incQ_nonneg_of_monotone {P : ℕ → ℝ} {lam S : ℝ} (hS : 0 ≤ S) (hP : Monotone P) (i : ℕ) :
    0 ≤ incQ P lam S i :=
  incQ_nonneg hS (hP (Nat.le_succ i))

/-- For a mass curve, cumulative runoff `Q(Pᵢ)` never decreases over the storm. -/
theorem cumQ_monotone {P : ℕ → ℝ} {lam S : ℝ} (hS : 0 ≤ S) (hP : Monotone P) :
    Monotone (fun i => Q (P i) lam S) :=
  fun _ _ h => Q_mono_P hS (hP h)

/-- **No runoff before the initial abstraction is met**: a step that ends with cumulative
rainfall at or below `Iₐ` produces no runoff (for a mass curve, `Pᵢ ≤ Pᵢ₊₁`). -/
theorem incQ_eq_zero_of_le {P : ℕ → ℝ} {lam S : ℝ} {i : ℕ} (h : P i ≤ P (i + 1))
    (hIa : P (i + 1) ≤ Ia lam S) : incQ P lam S i = 0 := by
  unfold incQ
  rw [Q_eq_zero_of_le hIa, Q_eq_zero_of_le (h.trans hIa), sub_zero]

/-- **Rain after the threshold always produces runoff**: if rain falls during a step
(`Pᵢ < Pᵢ₊₁`) and cumulative rainfall at its end exceeds `Iₐ`, that step's runoff is strictly
positive (`S ≥ 0`). -/
theorem incQ_pos {P : ℕ → ℝ} {lam S : ℝ} (hS : 0 ≤ S) {i : ℕ} (h : P i < P (i + 1))
    (hIa : Ia lam S < P (i + 1)) : 0 < incQ P lam S i := by
  unfold incQ
  rw [sub_pos]
  by_cases h0 : P i ≤ Ia lam S
  · rw [Q_eq_zero_of_le h0]
    exact Q_pos_of_gt hS hIa
  · have h0' : Ia lam S ≤ P i := (not_le.mp h0).le
    exact Q_strictMonoOn_P hS (Set.mem_Ici.mpr h0') (Set.mem_Ici.mpr (h0'.trans h.le)) h

/-! ## Water balance in every time step -/

/-- **The water balance holds in every time step**: `ΔPᵢ = ΔFᵢ + ΔQᵢ`. The initial abstraction
`Iₐ = λS` is a fixed depth, so its change between two times is zero and it drops out
(with the Step 3 convention `F = Pₑ − Q`). -/
theorem inc_water_balance (P : ℕ → ℝ) (lam S : ℝ) (i : ℕ) :
    incP P i = incF P lam S i + incQ P lam S i := by
  unfold incP incF incQ
  have h1 := water_balance (P (i + 1)) lam S
  have h0 := water_balance (P i) lam S
  linarith

/-- The water balance over any number of steps: `Σ ΔPᵢ = Σ ΔFᵢ + Σ ΔQᵢ`. -/
theorem sum_water_balance (P : ℕ → ℝ) (lam S : ℝ) (n : ℕ) :
    ∑ i ∈ range n, incP P i = ∑ i ∈ range n, incF P lam S i + ∑ i ∈ range n, incQ P lam S i := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => inc_water_balance P lam S i

/-- Retention never decreases during a step in which rain does not decrease (`S ≥ 0`). -/
theorem incF_nonneg {P : ℕ → ℝ} {lam S : ℝ} (hS : 0 ≤ S) {i : ℕ} (h : P i ≤ P (i + 1)) :
    0 ≤ incF P lam S i :=
  sub_nonneg.mpr (F_mono_P hS h)

/-- **No step yields more runoff than the rain that fell in it**: `ΔQᵢ ≤ ΔPᵢ` whenever
`Pᵢ ≤ Pᵢ₊₁` (`S ≥ 0`). -/
theorem incQ_le_incP {P : ℕ → ℝ} {lam S : ℝ} (hS : 0 ≤ S) {i : ℕ} (h : P i ≤ P (i + 1)) :
    incQ P lam S i ≤ incP P i := by
  have := inc_water_balance P lam S i
  linarith [incF_nonneg (lam := lam) hS h]

/-- Runoff produced over any stretch of a mass curve never exceeds the rain that fell over it:
`Σ ΔQᵢ ≤ Σ ΔPᵢ` (`S ≥ 0`). -/
theorem sum_incQ_le_sum_incP {P : ℕ → ℝ} {lam S : ℝ} (hS : 0 ≤ S) (hP : Monotone P) (n : ℕ) :
    ∑ i ∈ range n, incQ P lam S i ≤ ∑ i ∈ range n, incP P i :=
  sum_le_sum fun i _ => incQ_le_incP hS (hP (Nat.le_succ i))

/-! ## Timing does not matter for the total -/

/-- **Total runoff depends only on total rainfall, not on its timing.** Two storms that both
start before runoff has begun and end with the same cumulative rainfall give the same total
runoff, however the rain was distributed over their time steps (and whatever their numbers of
steps). This is a known limitation of the CN method: it ignores rainfall intensity. -/
theorem total_runoff_indep {P P' : ℕ → ℝ} {lam S : ℝ} {n m : ℕ} (h0 : P 0 ≤ Ia lam S)
    (h0' : P' 0 ≤ Ia lam S) (hend : P n = P' m) :
    ∑ i ∈ range n, incQ P lam S i = ∑ i ∈ range m, incQ P' lam S i := by
  rw [sum_incQ_eq_Q h0, sum_incQ_eq_Q h0', hend]

/-! ## Why each step cannot be treated as a separate storm -/

/-- Algebra behind superadditivity:
`(x + y)²(x + S)(y + S) − (x²(y + S) + y²(x + S))(x + y + S) = x·y·S·(x + y + 2S)`. -/
theorem superadd_identity (x y S : ℝ) :
    (x + y) ^ 2 * ((x + S) * (y + S)) - (x ^ 2 * (y + S) + y ^ 2 * (x + S)) * (x + y + S) =
      x * y * S * (x + y + 2 * S) := by
  ring

/-- The runoff curve `x²/(x + S)` is superadditive for `x, y ≥ 0` and `S ≥ 0`:
`x²/(x + S) + y²/(y + S) ≤ (x + y)²/(x + y + S)`. -/
theorem sq_div_add_superadditive {S x y : ℝ} (hS : 0 ≤ S) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ 2 / (x + S) + y ^ 2 / (y + S) ≤ (x + y) ^ 2 / (x + y + S) := by
  rcases (add_nonneg hx hS).eq_or_lt with hxS | hxS
  · have hx0 : x = 0 := by linarith
    subst hx0
    simp
  rcases (add_nonneg hy hS).eq_or_lt with hyS | hyS
  · have hy0 : y = 0 := by linarith
    subst hy0
    simp
  have hxyS : 0 < x + y + S := by linarith
  rw [div_add_div _ _ hxS.ne' hyS.ne', div_le_div_iff₀ (by positivity) hxyS]
  have key := superadd_identity x y S
  have : 0 ≤ x * y * S * (x + y + 2 * S) := by positivity
  nlinarith

/-- Effective rainfall cannot be split: `max(a − Iₐ, 0) + max(b − Iₐ, 0) ≤ max(a + b − Iₐ, 0)`
for rain depths `a, b ≥ 0` and `Iₐ ≥ 0`, because the initial abstraction is paid only once. -/
theorem excess_superadditive {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    max (a - c) 0 + max (b - c) 0 ≤ max (a + b - c) 0 := by
  rcases le_total a c with hac | hac <;> rcases le_total b c with hbc | hbc
  · rw [max_eq_right (by linarith : a - c ≤ 0), max_eq_right (by linarith : b - c ≤ 0)]
    simp
  · rw [max_eq_right (by linarith : a - c ≤ 0), max_eq_left (by linarith : 0 ≤ b - c)]
    exact le_max_of_le_left (by linarith)
  · rw [max_eq_left (by linarith : 0 ≤ a - c), max_eq_right (by linarith : b - c ≤ 0)]
    exact le_max_of_le_left (by linarith)
  · rw [max_eq_left (by linarith : 0 ≤ a - c), max_eq_left (by linarith : 0 ≤ b - c)]
    exact le_max_of_le_left (by linarith)

/-- The runoff equation for every rainfall depth, in one formula: `Q = x²/(x + S)` with the
clipped effective rainfall `x = max(P − Iₐ, 0)`. -/
theorem Q_eq_max (P lam S : ℝ) :
    Q P lam S = max (P - Ia lam S) 0 ^ 2 / (max (P - Ia lam S) 0 + S) := by
  rcases le_total P (Ia lam S) with h | h
  · rw [Q_eq_zero_of_le h, max_eq_right (by linarith : P - Ia lam S ≤ 0)]
    simp
  · rw [Q_eq_of_ge h, max_eq_left (by linarith : 0 ≤ P - Ia lam S)]
    rfl

/-- **Runoff is superadditive in rainfall**: for rain depths `a, b ≥ 0` (with `λ, S ≥ 0`),
`Q(a) + Q(b) ≤ Q(a + b)`. Two separate storms produce no more runoff than the same rain falling
as one storm, because the initial abstraction and the early losses are paid only once. -/
theorem Q_superadditive {a b lam S : ℝ} (hl : 0 ≤ lam) (hS : 0 ≤ S) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Q a lam S + Q b lam S ≤ Q (a + b) lam S := by
  rw [Q_eq_max a, Q_eq_max b, Q_eq_max (a + b)]
  have hc := Ia_nonneg hl hS
  calc max (a - Ia lam S) 0 ^ 2 / (max (a - Ia lam S) 0 + S)
        + max (b - Ia lam S) 0 ^ 2 / (max (b - Ia lam S) 0 + S)
      ≤ (max (a - Ia lam S) 0 + max (b - Ia lam S) 0) ^ 2
          / (max (a - Ia lam S) 0 + max (b - Ia lam S) 0 + S) :=
        sq_div_add_superadditive hS (le_max_right _ _) (le_max_right _ _)
    _ ≤ max (a + b - Ia lam S) 0 ^ 2 / (max (a + b - Ia lam S) 0 + S) :=
        sq_div_add_mono hS (add_nonneg (le_max_right _ _) (le_max_right _ _))
          (excess_superadditive ha hb hc)

/-- **Treating each time step as its own storm underestimates runoff.** For a mass curve
(with `λ, S ≥ 0`), applying the runoff equation to each step's own rainfall `ΔPᵢ` gives at most
the runoff from the rain of the whole period: `Σ Q(ΔPᵢ) ≤ Q(Pₙ − P₀)`. This is why NEH 630
applies the equation to cumulative rainfall and then takes differences. -/
theorem sum_Q_incP_le {P : ℕ → ℝ} {lam S : ℝ} (hl : 0 ≤ lam) (hS : 0 ≤ S) (hP : Monotone P)
    (n : ℕ) : ∑ i ∈ range n, Q (incP P i) lam S ≤ Q (P n - P 0) lam S := by
  induction n with
  | zero =>
    rw [sum_range_zero, sub_self, Q_eq_zero_of_le (Ia_nonneg hl hS)]
  | succ n ih =>
    rw [sum_range_succ]
    have h1 : 0 ≤ P n - P 0 := sub_nonneg.mpr (hP (Nat.zero_le n))
    have h2 : 0 ≤ incP P n := sub_nonneg.mpr (hP (Nat.le_succ n))
    calc ∑ i ∈ range n, Q (incP P i) lam S + Q (incP P n) lam S
        ≤ Q (P n - P 0) lam S + Q (incP P n) lam S := by linarith
      _ ≤ Q (P n - P 0 + incP P n) lam S := Q_superadditive hl hS h1 h2
      _ = Q (P (n + 1) - P 0) lam S := by unfold incP; ring_nf

/-- For a storm that starts dry, the "separate storms" shortcut never exceeds the correct
incremental total: `Σ Q(ΔPᵢ) ≤ Σ ΔQᵢ` (with `P₀ = 0`, `λ, S ≥ 0`). -/
theorem sum_Q_incP_le_sum_incQ {P : ℕ → ℝ} {lam S : ℝ} (hl : 0 ≤ lam) (hS : 0 ≤ S)
    (hP : Monotone P) (hP0 : P 0 = 0) (n : ℕ) :
    ∑ i ∈ range n, Q (incP P i) lam S ≤ ∑ i ∈ range n, incQ P lam S i := by
  rw [sum_incQ_of_dry hP0 hl hS]
  have := sum_Q_incP_le hl hS hP n
  rwa [hP0, sub_zero] at this

end NRCS
