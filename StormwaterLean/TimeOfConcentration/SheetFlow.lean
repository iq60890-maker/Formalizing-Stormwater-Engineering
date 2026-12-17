/-
Time of concentration — Step 2: sheet flow travel time (TR-55 Eq. 3-3).

Source: USDA-NRCS, TR-55 (1986), Chapter 3, p. 3-3, Eq. 3-3 (Manning's kinematic solution,
        after Overton and Meadows 1976); NEH Part 630, Chapter 15.

  `Tt = 0.007 (n L)^0.8 / (P₂^0.5 s^0.4)`

Units (US customary, as in TR-55): `Tt` in hours, `n` Manning's roughness for sheet flow
(TR-55 Table 3-1), `L` flow length in ft, `P₂` the 2-year 24-hour rainfall in inches,
`s` land slope in ft/ft. TR-55 limits `L` (300 ft in 1986, 100 ft in later NRCS guidance);
the theorems below hold for every positive `L`, so they do not depend on that limit.
-/
import StormwaterLean.TimeOfConcentration.Basic

namespace Tc

open Real

/-- **Helper.** A power with exponent `0 < p < 1` is strictly subadditive:
`(a + b)^p < a^p + b^p` for `a, b > 0`. -/
theorem rpow_add_lt_add_rpow_of_lt_one {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp1 : p < 1) :
    (a + b) ^ p < a ^ p + b ^ p := by
  have hab : 0 < a + b := by linarith
  have key : ∀ x : ℝ, 0 < x → x ^ p = x * x ^ (p - 1) := by
    intro x hx
    rw [Real.rpow_sub_one hx.ne']
    field_simp
  have hpa : (a + b) ^ (p - 1) < a ^ (p - 1) :=
    Real.rpow_lt_rpow_of_neg ha (by linarith) (by linarith)
  have hpb : (a + b) ^ (p - 1) < b ^ (p - 1) :=
    Real.rpow_lt_rpow_of_neg hb (by linarith) (by linarith)
  rw [key a ha, key b hb, key _ hab, add_mul]
  have h1 : a * (a + b) ^ (p - 1) < a * a ^ (p - 1) := mul_lt_mul_of_pos_left hpa ha
  have h2 : b * (a + b) ^ (p - 1) < b * b ^ (p - 1) := mul_lt_mul_of_pos_left hpb hb
  linarith

/-! ## The formula -/

/-- Sheet flow travel time in hours (TR-55 Eq. 3-3):
`Tt = 0.007 (n L)^0.8 / (P₂^0.5 s^0.4)`, with `n` the sheet-flow Manning roughness,
`L` the flow length (ft), `P₂` the 2-year 24-hour rainfall (in) and `s` the slope (ft/ft). -/
noncomputable def sheetTt (n L P2 s : ℝ) : ℝ :=
  0.007 * (n * L) ^ (0.8 : ℝ) / (P2 ^ (0.5 : ℝ) * s ^ (0.4 : ℝ))

/-- Sheet flow over a positive length takes a positive time. -/
theorem sheetTt_pos {n L P2 s : ℝ} (hn : 0 < n) (hL : 0 < L) (hP : 0 < P2) (hs : 0 < s) :
    0 < sheetTt n L P2 s := by
  unfold sheetTt; positivity

/-! ## Monotonicity in each input -/

/-- **Rougher is slower.** Larger Manning's `n` gives strictly longer sheet flow time. -/
theorem sheetTt_strictMono_n {n₁ n₂ L P2 s : ℝ} (hn : 0 < n₁) (h : n₁ < n₂) (hL : 0 < L)
    (hP : 0 < P2) (hs : 0 < s) : sheetTt n₁ L P2 s < sheetTt n₂ L P2 s := by
  unfold sheetTt
  have : n₁ * L < n₂ * L := mul_lt_mul_of_pos_right h hL
  gcongr

/-- **Longer is slower.** A longer sheet flow path takes strictly longer. -/
theorem sheetTt_strictMono_L {n L₁ L₂ P2 s : ℝ} (hn : 0 < n) (hL : 0 < L₁) (h : L₁ < L₂)
    (hP : 0 < P2) (hs : 0 < s) : sheetTt n L₁ P2 s < sheetTt n L₂ P2 s := by
  unfold sheetTt
  have : n * L₁ < n * L₂ := mul_lt_mul_of_pos_left h hn
  gcongr

/-- **Wetter climate is faster.** A larger 2-year rainfall gives strictly shorter sheet flow
time (more rain means deeper, faster sheet flow). -/
theorem sheetTt_strictAnti_P2 {n L P₁ P₂ s : ℝ} (hn : 0 < n) (hL : 0 < L) (hP : 0 < P₁)
    (h : P₁ < P₂) (hs : 0 < s) : sheetTt n L P₂ s < sheetTt n L P₁ s := by
  unfold sheetTt
  have hP2 : 0 < P₂ := hP.trans h
  gcongr

/-- **Steeper is faster.** A steeper slope gives strictly shorter sheet flow time. -/
theorem sheetTt_strictAnti_s {n L P2 s₁ s₂ : ℝ} (hn : 0 < n) (hL : 0 < L) (hP : 0 < P2)
    (hs : 0 < s₁) (h : s₁ < s₂) : sheetTt n L P2 s₂ < sheetTt n L P2 s₁ := by
  unfold sheetTt
  have hs2 : 0 < s₂ := hs.trans h
  gcongr

/-! ## Exact scaling laws (the exponents of Eq. 3-3) -/

/-- Multiplying the roughness by `k` multiplies the sheet flow time by `k^0.8`. -/
theorem sheetTt_scale_n {n L P2 s k : ℝ} (hk : 0 ≤ k) (hn : 0 ≤ n) (hL : 0 ≤ L) :
    sheetTt (k * n) L P2 s = k ^ (0.8 : ℝ) * sheetTt n L P2 s := by
  unfold sheetTt
  rw [mul_assoc, Real.mul_rpow hk (mul_nonneg hn hL)]
  ring

/-- Multiplying the flow length by `k` multiplies the sheet flow time by `k^0.8`:
doubling the length multiplies the time by `2^0.8 ≈ 1.74`, not by 2. -/
theorem sheetTt_scale_L {n L P2 s k : ℝ} (hk : 0 ≤ k) (hn : 0 ≤ n) (hL : 0 ≤ L) :
    sheetTt n (k * L) P2 s = k ^ (0.8 : ℝ) * sheetTt n L P2 s := by
  unfold sheetTt
  rw [mul_left_comm, Real.mul_rpow hk (mul_nonneg hn hL)]
  ring

/-- Multiplying the 2-year rainfall by `k > 0` divides the sheet flow time by `k^0.5`. -/
theorem sheetTt_scale_P2 {n L P2 s k : ℝ} (hk : 0 < k) (hP : 0 < P2) (hs : 0 < s) :
    sheetTt n L (k * P2) s = sheetTt n L P2 s / k ^ (0.5 : ℝ) := by
  unfold sheetTt
  rw [Real.mul_rpow hk.le hP.le]
  have : 0 < k ^ (0.5 : ℝ) := by positivity
  have : 0 < P2 ^ (0.5 : ℝ) := by positivity
  have : 0 < s ^ (0.4 : ℝ) := by positivity
  field_simp

/-- Multiplying the slope by `k > 0` divides the sheet flow time by `k^0.4`. -/
theorem sheetTt_scale_s {n L P2 s k : ℝ} (hk : 0 < k) (hP : 0 < P2) (hs : 0 < s) :
    sheetTt n L P2 (k * s) = sheetTt n L P2 s / k ^ (0.4 : ℝ) := by
  unfold sheetTt
  rw [Real.mul_rpow hk.le hs.le]
  have : 0 < k ^ (0.4 : ℝ) := by positivity
  have : 0 < P2 ^ (0.5 : ℝ) := by positivity
  have : 0 < s ^ (0.4 : ℝ) := by positivity
  field_simp

/-! ## Roughness and slope enter only through Manning's ratio `n / √s` -/

/-- **Manning form.** Eq. 3-3 depends on roughness and slope only through `n / √s`, the same
combination as in Manning's equation:
`Tt = 0.007 (n L / √s)^0.8 / √P₂`. -/
theorem sheetTt_eq_manning_ratio {n L P2 s : ℝ} (hn : 0 ≤ n) (hL : 0 ≤ L) (hs : 0 < s) :
    sheetTt n L P2 s = 0.007 * (n * L / √s) ^ (0.8 : ℝ) / √P2 := by
  unfold sheetTt
  rw [Real.div_rpow (mul_nonneg hn hL) (Real.sqrt_nonneg s), Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]
  norm_num
  ring

/-- **Roughness–slope trade-off.** Multiplying the roughness by `k` and the slope by `k²`
leaves the sheet flow time unchanged (twice as rough on a slope four times as steep takes
the same time). -/
theorem sheetTt_roughness_slope_tradeoff {n L P2 s k : ℝ} (hk : 0 < k) (hn : 0 ≤ n)
    (hL : 0 ≤ L) (hs : 0 < s) :
    sheetTt (k * n) L P2 (k ^ 2 * s) = sheetTt n L P2 s := by
  rw [sheetTt_eq_manning_ratio (mul_nonneg hk.le hn) hL (by positivity),
    sheetTt_eq_manning_ratio hn hL hs, Real.sqrt_mul (by positivity), Real.sqrt_sq hk.le]
  have : 0 < √s := Real.sqrt_pos.mpr hs
  congr 3
  field_simp

/-! ## Sheet flow is not additive in length -/

/-- **Splitting inflates sheet flow time.** Computing one sheet flow reach of length
`L₁ + L₂` as two separate sheet flow segments gives a strictly longer total time:
`Tt(L₁ + L₂) < Tt(L₁) + Tt(L₂)`. Unlike Eq. 3-1, Eq. 3-3 is not additive. -/
theorem sheetTt_subadditive {n L₁ L₂ P2 s : ℝ} (hn : 0 < n) (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (hP : 0 < P2) (hs : 0 < s) :
    sheetTt n (L₁ + L₂) P2 s < sheetTt n L₁ P2 s + sheetTt n L₂ P2 s := by
  unfold sheetTt
  have hlt := rpow_add_lt_add_rpow_of_lt_one (mul_pos hn h₁) (mul_pos hn h₂)
    (show (0.8 : ℝ) < 1 by norm_num)
  rw [← mul_add] at hlt
  have hD : 0 < P2 ^ (0.5 : ℝ) * s ^ (0.4 : ℝ) := by positivity
  rw [← add_div]
  exact div_lt_div_of_pos_right (by linarith) hD

/-- **Equal split factor.** Computing a sheet flow reach as `k` equal sheet flow segments
multiplies its time by exactly `k^0.2` (2 pieces: +14.9%; 4 pieces: +32%). -/
theorem sheetTt_split_equal {n L P2 s k : ℝ} (hk : 0 < k) (hn : 0 ≤ n) (hL : 0 ≤ L) :
    k * sheetTt n (L / k) P2 s = k ^ (0.2 : ℝ) * sheetTt n L P2 s := by
  have hL' : L / k = k⁻¹ * L := by ring
  rw [hL', sheetTt_scale_L (inv_nonneg.mpr hk.le) hn hL, Real.inv_rpow hk.le, ← mul_assoc]
  congr 1
  have h1 : k ^ (0.2 : ℝ) = k ^ (1 : ℝ) / k ^ (0.8 : ℝ) := by
    rw [← Real.rpow_sub hk]; norm_num
  rw [h1, Real.rpow_one, div_eq_mul_inv]

/-! ## Implied sheet flow velocity -/

/-- Average sheet flow velocity implied by Eq. 3-3 (ft/s): `V = L / (3600 Tt)`. -/
noncomputable def sheetV (n L P2 s : ℝ) : ℝ := L / (3600 * sheetTt n L P2 s)

/-- Eq. 3-3 is Eq. 3-1 with the implied velocity: `Tt = L / (3600 V)`. -/
theorem sheetTt_eq_Tt {n L P2 s : ℝ} (hn : 0 < n) (hL : 0 < L) (hP : 0 < P2) (hs : 0 < s) :
    sheetTt n L P2 s = Tt L (sheetV n L P2 s) := by
  have := sheetTt_pos hn hL hP hs
  unfold Tt sheetV
  field_simp

/-- Closed form of the implied velocity: `V = L^0.2 √P₂ s^0.4 / (25.2 n^0.8)`. -/
theorem sheetV_eq {n L P2 s : ℝ} (hn : 0 < n) (hL : 0 < L) (hP : 0 < P2) (hs : 0 < s) :
    sheetV n L P2 s = L ^ (0.2 : ℝ) * P2 ^ (0.5 : ℝ) * s ^ (0.4 : ℝ) / (25.2 * n ^ (0.8 : ℝ)) := by
  unfold sheetV sheetTt
  rw [Real.mul_rpow hn.le hL.le]
  have h2 : 0 < L ^ (0.2 : ℝ) := by positivity
  have hsplit : L ^ (0.8 : ℝ) = L / L ^ (0.2 : ℝ) := by
    rw [eq_div_iff h2.ne', ← Real.rpow_add hL]; norm_num
  have : 0 < n ^ (0.8 : ℝ) := by positivity
  have : 0 < P2 ^ (0.5 : ℝ) := by positivity
  have : 0 < s ^ (0.4 : ℝ) := by positivity
  rw [hsplit]
  field_simp
  ring

/-- **Sheet flow speeds up downslope.** The implied average velocity grows with the flow
length (as `L^0.2`), which is why sheet flow time is not proportional to length. -/
theorem sheetV_strictMono_L {n L₁ L₂ P2 s : ℝ} (hn : 0 < n) (hL : 0 < L₁) (h : L₁ < L₂)
    (hP : 0 < P2) (hs : 0 < s) : sheetV n L₁ P2 s < sheetV n L₂ P2 s := by
  rw [sheetV_eq hn hL hP hs, sheetV_eq hn (hL.trans h) hP hs]
  gcongr

end Tc
