/-
Weirs and orifices — Step 3: submerged weirs (Villemonte).

Source: USDA-NRCS, National Engineering Handbook Part 650, Engineering Field Handbook,
        Chapter 3, Hydraulics (210-650-H, 2nd Ed., July 2022), §650.0306 J, p. 650-3.49:

  eq. 3-28   Q_submerged / Q_free = (1 − (H₂/H₁)^{3/2})^{0.385}       (Villemonte equation)
  J(2)       "The reduction in discharge for broad-crested weirs is less than 10 percent when
              the submergence ratio H₂/H₁ is less than 0.4."

H₁ and H₂ are the upstream and downstream heads over the crest.

Main results: the Villemonte factor is 1 with no tailwater, 0 when the tailwater reaches the
upstream level, stays in [0, 1], and falls strictly as the submergence ratio rises, so a
submerged weir never passes more than the free weir; there is exactly one ratio `r*` at which the
Villemonte reduction is 10 %, and `0.38 < r* < 0.40`. In particular eq. 3-28 gives a reduction
above 10 % at ratio 0.4 (the factor is below 0.9 there). The handbook's 10 % / 0.4 statement in
J(2) is about broad-crested weirs; this file only shows what eq. 3-28 itself gives.

Units: dimensionless (ratios of heads and of discharges).
-/
import StormwaterLean.Outlets.Weir
import Mathlib.Topology.Order.IntermediateValue

namespace Outlets

open Real Set

/-- **Villemonte submergence factor** (EFH eq. 3-28): `(1 − r^{3/2})^{0.385}` for the submergence
ratio `r = H₂/H₁`. -/
noncomputable def villemonte (r : ℝ) : ℝ := (1 - r ^ ((3 : ℝ) / 2)) ^ (0.385 : ℝ)

/-- **Submerged weir discharge** (EFH eq. 3-28): the free-flow discharge times the Villemonte
factor of the submergence ratio. -/
noncomputable def submergedWeirQ (Qfree r : ℝ) : ℝ := Qfree * villemonte r

/-- No tailwater above the crest (`r = 0`): the factor is 1, free flow. -/
theorem villemonte_zero : villemonte 0 = 1 := by
  simp [villemonte, Real.zero_rpow (show ((3 : ℝ) / 2) ≠ 0 by norm_num)]

/-- Tailwater level with the upstream level (`r = 1`): the factor is 0, no flow. -/
theorem villemonte_one : villemonte 1 = 0 := by
  simp [villemonte, Real.zero_rpow (show (0.385 : ℝ) ≠ 0 by norm_num)]

/-- The base `1 − r^{3/2}` lies in `[0, 1]` for `r ∈ [0, 1]`. -/
theorem villemonte_base_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    0 ≤ 1 - r ^ ((3 : ℝ) / 2) ∧ 1 - r ^ ((3 : ℝ) / 2) ≤ 1 := by
  have h0 : 0 ≤ r ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hr.1 _
  have h1 : r ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hr.1 hr.2 (by norm_num)
  constructor <;> linarith

/-- The Villemonte factor is never negative. -/
theorem villemonte_nonneg {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : 0 ≤ villemonte r :=
  Real.rpow_nonneg (villemonte_base_mem hr).1 _

/-- The Villemonte factor never exceeds 1. -/
theorem villemonte_le_one {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : villemonte r ≤ 1 :=
  Real.rpow_le_one (villemonte_base_mem hr).1 (villemonte_base_mem hr).2 (by norm_num)

/-- **Submergence only removes flow**: a submerged weir passes at most the free-flow discharge,
and never a negative amount. -/
theorem submergedWeirQ_le {Qfree r : ℝ} (hQ : 0 ≤ Qfree) (hr : r ∈ Icc (0 : ℝ) 1) :
    0 ≤ submergedWeirQ Qfree r ∧ submergedWeirQ Qfree r ≤ Qfree := by
  unfold submergedWeirQ
  exact ⟨mul_nonneg hQ (villemonte_nonneg hr),
    mul_le_of_le_one_right hQ (villemonte_le_one hr)⟩

/-- **More tailwater, less flow**: the Villemonte factor is strictly decreasing on `[0, 1]`. -/
theorem villemonte_strictAntiOn : StrictAntiOn villemonte (Icc 0 1) := by
  intro x hx y hy hxy
  unfold villemonte
  have hp : x ^ ((3 : ℝ) / 2) < y ^ ((3 : ℝ) / 2) := Real.rpow_lt_rpow hx.1 hxy (by norm_num)
  exact Real.rpow_lt_rpow (villemonte_base_mem hy).1 (by linarith) (by norm_num)

/-- The Villemonte factor is continuous on `[0, 1]`. -/
theorem villemonte_continuousOn : ContinuousOn villemonte (Icc 0 1) := by
  unfold villemonte
  exact (continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ => Or.inr (by norm_num))).rpow_const
    fun _ _ => Or.inr (by norm_num)

/-! ## The 10 % threshold -/

/-- Comparison with an exponent of `0.385 = 77/200`: for `x, c ≥ 0`, `x^{0.385} < c` exactly
when `x^77 < c^200`. This turns statements about the factor into exact rational arithmetic. -/
theorem rpow_0385_lt_iff {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) :
    x ^ (0.385 : ℝ) < c ↔ x ^ 77 < c ^ 200 := by
  have e : (x ^ (0.385 : ℝ)) ^ (200 : ℕ) = x ^ 77 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  rw [← pow_lt_pow_iff_left₀ (Real.rpow_nonneg hx _) hc (by norm_num : (200 : ℕ) ≠ 0), e]

/-- Same comparison in the other direction: `c < x^{0.385}` exactly when `c^200 < x^77`. -/
theorem lt_rpow_0385_iff {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) :
    c < x ^ (0.385 : ℝ) ↔ c ^ 200 < x ^ 77 := by
  have e : (x ^ (0.385 : ℝ)) ^ (200 : ℕ) = x ^ 77 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  rw [← pow_lt_pow_iff_left₀ hc (Real.rpow_nonneg hx _) (by norm_num : (200 : ℕ) ≠ 0), e]

/-- `r^{3/2} = r √r` for `r ≥ 0`. -/
theorem rpow_three_halves {r : ℝ} (hr : 0 ≤ r) : r ^ ((3 : ℝ) / 2) = r * √r := by
  rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add' hr (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- **At ratio 0.4 eq. 3-28 already removes more than 10 %**: `villemonte 0.4 < 0.9`
(the factor is about 0.894). -/
theorem villemonte_04_lt : villemonte 0.4 < 0.9 := by
  have hs : 0.6324 < √(0.4 : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hb : 1 - (0.4 : ℝ) ^ ((3 : ℝ) / 2) < 0.74704 := by
    rw [rpow_three_halves (by norm_num)]; nlinarith
  have hb0 : 0 ≤ 1 - (0.4 : ℝ) ^ ((3 : ℝ) / 2) :=
    (villemonte_base_mem ⟨by norm_num, by norm_num⟩).1
  unfold villemonte
  calc (1 - (0.4 : ℝ) ^ ((3 : ℝ) / 2)) ^ (0.385 : ℝ) < (0.74704 : ℝ) ^ (0.385 : ℝ) :=
        Real.rpow_lt_rpow hb0 hb (by norm_num)
    _ < 0.9 := (rpow_0385_lt_iff (by norm_num) (by norm_num)).2 (by norm_num)

/-- **At ratio 0.38 the reduction is still under 10 %**: `0.9 < villemonte 0.38`
(the factor is about 0.902). -/
theorem villemonte_038_gt : 0.9 < villemonte 0.38 := by
  have hs : √(0.38 : ℝ) < 0.6165 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : 0 ≤ √(0.38 : ℝ) := Real.sqrt_nonneg _
  have hb : 0.76573 < 1 - (0.38 : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [rpow_three_halves (by norm_num)]; nlinarith
  unfold villemonte
  calc (0.9 : ℝ) < (0.76573 : ℝ) ^ (0.385 : ℝ) :=
        (lt_rpow_0385_iff (by norm_num) (by norm_num)).2 (by norm_num)
    _ < (1 - (0.38 : ℝ) ^ ((3 : ℝ) / 2)) ^ (0.385 : ℝ) :=
        Real.rpow_lt_rpow (by norm_num) hb (by norm_num)

/-- **The 10 % submergence ratio of eq. 3-28**: exactly one submergence ratio in `[0, 1]` gives a
10 % reduction (factor 0.9), and it lies strictly between 0.38 and 0.40. -/
theorem villemonte_ten_percent :
    ∃! r, r ∈ Icc (0 : ℝ) 1 ∧ villemonte r = 0.9 ∧ 0.38 < r ∧ r < 0.4 := by
  have hsub : Icc (0.38 : ℝ) 0.4 ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) (by norm_num)
  obtain ⟨r, hr, hv⟩ := intermediate_value_Icc' (by norm_num : (0.38 : ℝ) ≤ 0.4)
    (villemonte_continuousOn.mono hsub)
    ⟨villemonte_04_lt.le, villemonte_038_gt.le⟩
  have hne1 : r ≠ 0.38 := by rintro rfl; linarith [villemonte_038_gt]
  have hne2 : r ≠ 0.4 := by rintro rfl; linarith [villemonte_04_lt]
  refine ⟨r, ⟨hsub hr, hv, lt_of_le_of_ne hr.1 (Ne.symm hne1), lt_of_le_of_ne hr.2 hne2⟩, ?_⟩
  rintro s ⟨hs, hvs, -, -⟩
  exact villemonte_strictAntiOn.injOn hs (hsub hr) (by rw [hvs, hv])

end Outlets
