/-
Unit hydrograph — Step 4: the curvilinear dimensionless unit hydrograph (Table 16-1),
the peak rate factor from coordinates (Eq. 16-2), and the gamma equation (Eq. 16-1).

Source: USDA-NRCS, National Engineering Handbook Part 630, Chapter 16 (March 2007):
        Table 16-1 (p. 16-4), Table 16-2 column 3 (p. 16-9: the same ratios at every 0.1 Tp),
        Eqs. 16-1 and 16-2 (pp. 16-14 to 16-15), Table 16-5 (m = 3.7 ↔ PRF 484), and
        p. 16A-2 ("The curvilinear dimensionless unit hydrograph of table 16-1 has a peak
        rate factor of 483.4 due to rounding").

  gamma DUH   `q/qp = e^m (t/Tp)^m e^(−m t/Tp)`                 (16-1)
  PRF         `PRF = 645.33 / (Σ DUH coordinates × ΔT_DUH)`     (16-2)

Dimensionless units: time in multiples of `Tp`, discharge in multiples of `qp`.
-/
import StormwaterLean.UnitHydrograph.Triangular
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace UH

open Real Finset

/-! ## Peak rate factor from coordinates (Eq. 16-2) -/

/-- Peak rate factor from dimensionless coordinates (NEH 630 Eq. 16-2):
`PRF = 645.33 / (Σ coordinates × ΔT)`, where `Σ × ΔT` approximates the area under the
dimensionless hydrograph. -/
noncomputable def prfOfArea (area : ℝ) : ℝ := convFactor / area

/-- The dimensionless triangle (peak 1 at time 1, recession ratio `r = Tr/Tp`) has area
`(1 + r)/2`, by Step 1's integral. -/
theorem dimensionless_tri_area {r : ℝ} (hr : 0 < r) :
    ∫ t in (0 : ℝ)..(1 + r), tri 1 1 r t = (1 + r) / 2 := by
  rw [tri_volume one_pos hr]; ring

/-- **Eq. 16-2 is Eq. 16A-5 in disguise.** For a triangle, `645.33 / (area of the dimensionless
hydrograph)` is exactly the peak rate factor of Step 1. -/
theorem prfOfArea_tri {Tp Tr : ℝ} (hTp : 0 < Tp) (hTr : 0 < Tr) :
    prfOfArea (∫ t in (0 : ℝ)..(1 + Tr / Tp), tri 1 1 (Tr / Tp) t) = prf Tp Tr := by
  rw [dimensionless_tri_area (div_pos hTr hTp), prfOfArea, prf, K]
  field_simp

/-- A dimensionless area of exactly `4/3` gives the peak rate factor 484. -/
theorem prfOfArea_four_thirds : prfOfArea (4 / 3) = 484 := by
  rw [prfOfArea, convFactor_eq]; norm_num

/-! ## The published table at 0.1 Tp spacing -/

/-- NEH 630 Table 16-2, column 3 (p. 16-9): the discharge ratios `q/qp` of the dimensionless
unit hydrograph at `t/Tp = 0, 0.1, …, 5.0` (Table 16-1 with the 0.1 values between 2.0 and
5.0 filled in). -/
def duhRatios : List ℚ :=
  [0, 0.03, 0.1, 0.19, 0.31, 0.47, 0.66, 0.82, 0.93, 0.99,
   1, 0.99, 0.93, 0.86, 0.78, 0.68, 0.56, 0.46, 0.39, 0.33,
   0.28, 0.2435, 0.207, 0.177, 0.147, 0.127, 0.107, 0.092, 0.077, 0.066,
   0.055, 0.0475, 0.04, 0.0345, 0.029, 0.025, 0.021, 0.018, 0.015, 0.013,
   0.011, 0.0098, 0.0086, 0.0074, 0.0062, 0.005, 0.004, 0.003, 0.002, 0.001,
   0]

/-- The table has 51 entries, `t/Tp = 0` to `5.0`. -/
theorem duhRatios_length : duhRatios.length = 51 := by simp [duhRatios]

/-- The tabulated ratios add up to `13.3595`. -/
theorem duhRatios_sum : duhRatios.sum = 13.3595 := by
  simp only [duhRatios, List.sum_cons, List.sum_nil]; norm_num

/-- The tabulated peak is 1, at `t/Tp = 1` (entry 10), and no ratio exceeds 1. -/
theorem duhRatios_peak : duhRatios.getD 10 0 = 1 ∧ ∀ x ∈ duhRatios, x ≤ 1 := by
  refine ⟨by simp [duhRatios], ?_⟩
  simp only [duhRatios, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

/-- **Eq. 16-2 applied to Table 16-1.** The tabulated coordinates (ΔT = 0.1, area 1.33595) give
a peak rate factor between 483.05 and 483.06, not exactly 484. -/
theorem prf_table : 483.05 < prfOfArea ((duhRatios.sum : ℝ) * 0.1) ∧
    prfOfArea ((duhRatios.sum : ℝ) * 0.1) < 483.06 := by
  rw [duhRatios_sum, prfOfArea, convFactor_eq]
  constructor <;> norm_num

/-- The rising-limb share of the table's volume (trapezoid rule up to `t = Tp`): the first ten
ratios plus half the peak, over the total. It lies between 0.3742 and 0.3743, against the
0.375 that NEH prints for the mass curve at `t = Tp` and that gives exactly 484 (Step 1). -/
theorem table_rising_share :
    0.3742 < (((duhRatios.take 10).sum : ℝ) + 1 / 2) / duhRatios.sum ∧
      (((duhRatios.take 10).sum : ℝ) + 1 / 2) / duhRatios.sum < 0.3743 := by
  rw [duhRatios_sum]
  simp only [duhRatios, List.take, List.sum_cons, List.sum_nil]
  constructor <;> norm_num

/-- **Where the table's recession is steepest.** The largest drop between consecutive entries is
0.12, from `t/Tp = 1.5` (0.68) to `1.6` (0.56); every other drop is smaller or equal. So the
tabulated curve's inflection point lies near `1.5–1.6 Tp`. -/
theorem duhRatios_steepest :
    duhRatios.getD 15 0 - duhRatios.getD 16 0 = 0.12 ∧
      ∀ i < 50, duhRatios.getD i 0 - duhRatios.getD (i + 1) 0 ≤ 0.12 := by
  refine ⟨by simp [duhRatios]; norm_num, fun i hi => ?_⟩
  interval_cases i <;> simp [duhRatios] <;> norm_num

/-! ## The gamma equation (Eq. 16-1) -/

/-- The gamma-equation dimensionless unit hydrograph (NEH 630 Eq. 16-1):
`q/qp = e^m · x^m · e^(−m x)` with `x = t/Tp` and shape factor `m`. -/
noncomputable def gammaDUH (m x : ℝ) : ℝ := exp m * x ^ m * exp (-(m * x))

/-- For `x ≥ 0`, `e^m x^m e^(−mx) = (x e^(1−x))^m`. -/
theorem gammaDUH_eq_rpow {m x : ℝ} (hx : 0 ≤ x) : gammaDUH m x = (x * exp (1 - x)) ^ m := by
  rw [gammaDUH, mul_rpow hx (exp_pos _).le, ← exp_mul]
  have : exp m * exp (-(m * x)) = exp ((1 - x) * m) := by
    rw [← exp_add]; ring_nf
  rw [mul_right_comm, this, mul_comm]

/-- The gamma DUH equals 1 at the time to peak (`x = 1`), for every shape factor `m`. -/
theorem gammaDUH_one (m : ℝ) : gammaDUH m 1 = 1 := by
  rw [gammaDUH_eq_rpow zero_le_one]; simp

/-- `x e^(1−x) ≤ 1` for all `x`: the key inequality, from `x ≤ e^(x−1)`. -/
theorem mul_exp_one_sub_le (x : ℝ) : x * exp (1 - x) ≤ 1 := by
  have h := add_one_le_exp (x - 1)
  have hp : 0 < exp (1 - x) := exp_pos _
  have : exp (x - 1) * exp (1 - x) = 1 := by rw [← exp_add]; simp
  nlinarith

/-- **The gamma DUH peaks at `t = Tp` with `q = qp`.** For `m ≥ 0` and `x ≥ 0`,
`0 ≤ q/qp ≤ 1`, with equality at `x = 1`: the shape factor changes the spread, never the
position or height of the peak. -/
theorem gammaDUH_le_one {m x : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x) : gammaDUH m x ≤ 1 := by
  rw [gammaDUH_eq_rpow hx]
  exact rpow_le_one (mul_nonneg hx (exp_pos _).le) (mul_exp_one_sub_le x) hm

/-- The gamma DUH is never negative (for `x ≥ 0`). -/
theorem gammaDUH_nonneg {m x : ℝ} (hx : 0 ≤ x) : 0 ≤ gammaDUH m x := by
  rw [gammaDUH_eq_rpow hx]
  exact rpow_nonneg (mul_nonneg hx (exp_pos _).le) m

/-- For `x ≥ 0` and `x ≠ 1`, `x e^(1−x) < 1`. -/
theorem mul_exp_one_sub_lt {x : ℝ} (hx : x ≠ 1) : x * exp (1 - x) < 1 := by
  have h := add_one_lt_exp (sub_ne_zero.2 hx)
  have hp : 0 < exp (1 - x) := exp_pos _
  have : exp (x - 1) * exp (1 - x) = 1 := by rw [← exp_add]; simp
  nlinarith

/-- **The peak is unique.** For `m > 0`, the gamma DUH is strictly below 1 at every
`x ≥ 0` other than `x = 1`. -/
theorem gammaDUH_lt_one {m x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) (h1 : x ≠ 1) : gammaDUH m x < 1 := by
  rw [gammaDUH_eq_rpow hx]
  exact rpow_lt_one (mul_nonneg hx (exp_pos _).le) (mul_exp_one_sub_lt h1) hm

end UH
