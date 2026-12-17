/-
Time of concentration — Step 4: the NRCS watershed lag method.

Source: USDA-NRCS, National Engineering Handbook Part 630, Chapter 15 (draft, October 2008),
        p. 15-3, Eq. 15-3a (watershed lag) and Eq. 15-3b (`Tc` form); p. 15-2, Eq. 15-2
        (`L = 0.6 Tc`).

  `L = ℓ^0.8 (S + 1)^0.7 / (1900 Y^0.5)`,   `Tc = L / 0.6`

NEH 630 (p. 15-4) says a CN below 50 or above 95 should not be used in Eqs. 15-3a/b. The
theorems below hold for every valid CN (`0 < CN ≤ 100`), so they cover that range and more.

Units (US customary, as in NEH 630): lag `L` and `Tc` in hours, `ℓ` the flow length in ft,
`Y` the average watershed land slope in percent, `S` the potential maximum retention in inches,
`S = 1000/CN − 10` from Module 1 (`NRCS.S`). The link to Module 1 is through `S`.
-/
import StormwaterLean.TimeOfConcentration.Basic
import StormwaterLean.NRCS.Basic

namespace Tc

open Real

/-- Watershed lag in hours (NEH 630 Eq. 15-3a): `L = ℓ^0.8 (S+1)^0.7 / (1900 Y^0.5)`,
with `ℓ` the flow length (ft), `S` the retention (in) and `Y` the land slope (percent). -/
noncomputable def lag (ℓ S Y : ℝ) : ℝ := ℓ ^ (0.8 : ℝ) * (S + 1) ^ (0.7 : ℝ) / (1900 * Y ^ (0.5 : ℝ))

/-- Time of concentration from the lag method (NEH 630 Eq. 15-2): `Tc = L / 0.6`. -/
noncomputable def lagTc (ℓ S Y : ℝ) : ℝ := lag ℓ S Y / 0.6

/-- Lag-method `Tc` from the curve number, through Module 1's `S = 1000/CN − 10`. -/
noncomputable def lagTcCN (ℓ CN Y : ℝ) : ℝ := lagTc ℓ (NRCS.S CN) Y

/-- Lag is 0.6 of the time of concentration (NEH 630 Eq. 15-2). -/
theorem lag_eq_mul_lagTc (ℓ S Y : ℝ) : lag ℓ S Y = 0.6 * lagTc ℓ S Y := by
  unfold lagTc; ring

/-- Closed form: `Tc = ℓ^0.8 (S+1)^0.7 / (1140 Y^0.5)`, since `0.6 × 1900 = 1140`.
This is NEH 630 Eq. 15-3b, as printed. -/
theorem lagTc_eq (ℓ S Y : ℝ) :
    lagTc ℓ S Y = ℓ ^ (0.8 : ℝ) * (S + 1) ^ (0.7 : ℝ) / (1140 * Y ^ (0.5 : ℝ)) := by
  unfold lagTc lag
  rw [div_div]
  ring_nf

/-- The lag-method `Tc` is positive (for `ℓ > 0`, `Y > 0` and `S > −1`, in particular for
every valid curve number). -/
theorem lagTc_pos {ℓ S Y : ℝ} (hℓ : 0 < ℓ) (hS : -1 < S) (hY : 0 < Y) : 0 < lagTc ℓ S Y := by
  rw [lagTc_eq]
  have : 0 < S + 1 := by linarith
  positivity

/-- **Longer watersheds take longer.** `Tc` strictly increases with the flow length. -/
theorem lagTc_strictMono_ℓ {ℓ₁ ℓ₂ S Y : ℝ} (hℓ : 0 ≤ ℓ₁) (h : ℓ₁ < ℓ₂) (hS : -1 < S)
    (hY : 0 < Y) : lagTc ℓ₁ S Y < lagTc ℓ₂ S Y := by
  rw [lagTc_eq, lagTc_eq]
  have : 0 < S + 1 := by linarith
  gcongr

/-- **More retention is slower.** `Tc` strictly increases with the retention `S`. -/
theorem lagTc_strictMono_S {ℓ S₁ S₂ Y : ℝ} (hℓ : 0 < ℓ) (hS : -1 < S₁) (h : S₁ < S₂)
    (hY : 0 < Y) : lagTc ℓ S₁ Y < lagTc ℓ S₂ Y := by
  rw [lagTc_eq, lagTc_eq]
  have : 0 ≤ S₁ + 1 := by linarith
  have : S₁ + 1 < S₂ + 1 := by linarith
  gcongr

/-- **Steeper watersheds are faster.** `Tc` strictly decreases with the land slope. -/
theorem lagTc_strictAnti_Y {ℓ S Y₁ Y₂ : ℝ} (hℓ : 0 < ℓ) (hS : -1 < S) (hY : 0 < Y₁)
    (h : Y₁ < Y₂) : lagTc ℓ S Y₂ < lagTc ℓ S Y₁ := by
  rw [lagTc_eq, lagTc_eq]
  have : 0 < S + 1 := by linarith
  have : 0 < Y₂ := hY.trans h
  gcongr

/-- Multiplying the flow length by `k ≥ 0` multiplies the lag-method `Tc` by `k^0.8`. -/
theorem lagTc_scale_ℓ {ℓ S Y k : ℝ} (hk : 0 ≤ k) (hℓ : 0 ≤ ℓ) :
    lagTc (k * ℓ) S Y = k ^ (0.8 : ℝ) * lagTc ℓ S Y := by
  rw [lagTc_eq, lagTc_eq, Real.mul_rpow hk hℓ]
  ring

/-- Multiplying the land slope by `k > 0` divides the lag-method `Tc` by `k^0.5`. -/
theorem lagTc_scale_Y {ℓ S Y k : ℝ} (hk : 0 < k) (hY : 0 < Y) :
    lagTc ℓ S (k * Y) = lagTc ℓ S Y / k ^ (0.5 : ℝ) := by
  rw [lagTc_eq, lagTc_eq, Real.mul_rpow hk.le hY.le]
  have : 0 < k ^ (0.5 : ℝ) := by positivity
  have : 0 < Y ^ (0.5 : ℝ) := by positivity
  field_simp

/-! ## The link to Module 1: curve number -/

/-- `S + 1 = (1000 − 9 CN) / CN`, the quantity raised to 0.7 in the lag equation. -/
theorem S_add_one_eq {CN : ℝ} (h : CN ≠ 0) : NRCS.S CN + 1 = (1000 - 9 * CN) / CN := by
  unfold NRCS.S
  field_simp
  ring

/-- For a valid curve number `0 < CN ≤ 100`, `S + 1 ≥ 1`. -/
theorem one_le_S_add_one {CN : ℝ} (h0 : 0 < CN) (h100 : CN ≤ 100) : 1 ≤ NRCS.S CN + 1 := by
  have := NRCS.S_nonneg h0 h100
  linarith

/-- The lag-method `Tc` is positive for every valid curve number. -/
theorem lagTcCN_pos {ℓ CN Y : ℝ} (hℓ : 0 < ℓ) (h0 : 0 < CN) (h100 : CN ≤ 100) (hY : 0 < Y) :
    0 < lagTcCN ℓ CN Y :=
  lagTc_pos hℓ (by linarith [one_le_S_add_one h0 h100]) hY

/-- **Higher CN, shorter Tc.** For valid curve numbers `0 < CN₁ < CN₂ ≤ 100`, the lag-method
`Tc` is strictly shorter for the higher curve number (uses Module 1's `S_strictAnti`). -/
theorem lagTcCN_strictAnti {ℓ CN₁ CN₂ Y : ℝ} (hℓ : 0 < ℓ) (h0 : 0 < CN₁) (h : CN₁ < CN₂)
    (h100 : CN₂ ≤ 100) (hY : 0 < Y) : lagTcCN ℓ CN₂ Y < lagTcCN ℓ CN₁ Y := by
  unfold lagTcCN
  have h2 := one_le_S_add_one (h0.trans h) h100
  exact lagTc_strictMono_S hℓ (by linarith) (NRCS.S_strictAnti h0 h) hY

/-- At `CN = 100` (no retention) the lag equation reduces to `Tc = ℓ^0.8 / (1140 Y^0.5)`. -/
theorem lagTcCN_100 (ℓ Y : ℝ) : lagTcCN ℓ 100 Y = ℓ ^ (0.8 : ℝ) / (1140 * Y ^ (0.5 : ℝ)) := by
  unfold lagTcCN
  rw [lagTc_eq]
  norm_num [NRCS.S]

/-- **Impervious floor.** For every valid curve number, the lag-method `Tc` is at least its
`CN = 100` value `ℓ^0.8 / (1140 Y^0.5)`. -/
theorem lagTcCN_ge_100 {ℓ CN Y : ℝ} (hℓ : 0 ≤ ℓ) (h0 : 0 < CN) (h100 : CN ≤ 100) (hY : 0 < Y) :
    lagTcCN ℓ 100 Y ≤ lagTcCN ℓ CN Y := by
  rw [lagTcCN_100, lagTcCN, lagTc_eq]
  have h1 := one_le_S_add_one h0 h100
  have h2 : 1 ≤ (NRCS.S CN + 1) ^ (0.7 : ℝ) := Real.one_le_rpow h1 (by norm_num)
  have : 0 ≤ ℓ ^ (0.8 : ℝ) := by positivity
  have : 0 < Y ^ (0.5 : ℝ) := by positivity
  gcongr
  nlinarith

end Tc
