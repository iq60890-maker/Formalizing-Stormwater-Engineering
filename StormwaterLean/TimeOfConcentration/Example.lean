/-
Time of concentration — validation: TR-55 Example 3-1 (Worksheet 3) from the Lean definitions.

Source: USDA-NRCS, TR-55 (1986), Chapter 3, Example 3-1 (p. 3-4) and Worksheet 3
        (Figure 3-2, p. 3-5).

Published inputs and results (hours, rounded to two decimals in TR-55):
* Segment AB, sheet flow: dense grass `n = 0.24`, `L = 100 ft`, `P₂ = 3.6 in`, `s = 0.01`:
  `Tt = 0.30 h`.
* Segment BC, shallow concentrated flow, unpaved: `L = 1400 ft`, `s = 0.01`: `V = 1.6 ft/s`,
  `Tt = 0.24 h`.
* Segment CD, channel flow: `a = 27 ft²`, `pw = 28.2 ft`, `r = a/pw = 0.957 ft`, `s = 0.005`,
  `n = 0.05`, `L = 7300 ft`: `V = 2.05 ft/s`, `Tt = 0.99 h`.
* Watershed `Tc = 1.53 h`.

Each theorem below proves that the Lean definition, evaluated on the published inputs, lies in
the interval that rounds to the published value. The definitions therefore reproduce the
worked example exactly to the precision TR-55 prints.
-/
import StormwaterLean.TimeOfConcentration.Manning

namespace Tc

open Real

/-- **Helper.** Bracketing a fractional power: if `a^q < x^p < b^q` then
`a < x^(p/q) < b` (for `x, b ≥ 0`). -/
theorem rpow_frac_bounds {x a b : ℝ} {p q : ℕ} (hq : q ≠ 0) (hx : 0 ≤ x) (hb : 0 ≤ b) (hlo : a ^ q < x ^ p) (hhi : x ^ p < b ^ q) :
    a < x ^ ((p : ℝ) / q) ∧ x ^ ((p : ℝ) / q) < b := by
  have hy : 0 ≤ x ^ ((p : ℝ) / q) := by positivity
  have hpow : (x ^ ((p : ℝ) / q)) ^ q = x ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, div_mul_cancel₀ _ (by exact_mod_cast hq),
      Real.rpow_natCast]
  constructor
  · by_contra h
    push Not at h
    have := pow_le_pow_left₀ hy h q
    rw [hpow] at this
    linarith
  · by_contra h
    push Not at h
    have := pow_le_pow_left₀ hb h q
    rw [hpow] at this
    linarith

/-- `a < √x < b` from `a² < x < b²` (for `a, b ≥ 0`). -/
theorem sqrt_bounds {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hlo : a ^ 2 < x) (hhi : x < b ^ 2) :
    a < √x ∧ √x < b := by
  constructor
  · rw [← Real.sqrt_sq ha]; exact Real.sqrt_lt_sqrt (by positivity) hlo
  · rw [← Real.sqrt_sq hb]; exact Real.sqrt_lt_sqrt (by linarith [sq_nonneg a]) hhi

/-- `√0.01 = 0.1`. -/
theorem sqrt_001 : √(0.01 : ℝ) = 0.1 := by
  rw [show (0.01 : ℝ) = 0.1 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- **Example 3-1, segment AB (sheet flow).** `sheetTt 0.24 100 3.6 0.01` is between 0.2958 and
0.2959 h, which TR-55 prints as 0.30 h. -/
theorem example31_sheet :
    0.2958 < sheetTt 0.24 100 3.6 0.01 ∧ sheetTt 0.24 100 3.6 0.01 < 0.2959 := by
  rw [sheetTt_eq_manning_ratio (by norm_num) (by norm_num) (by norm_num), sqrt_001,
    show (0.24 : ℝ) * 100 / 0.1 = 240 by norm_num,
    show (0.8 : ℝ) = ((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) by norm_num]
  obtain ⟨y1, y2⟩ := rpow_frac_bounds (x := (240 : ℝ)) (a := 80.19) (b := 80.2) (p := 4) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨r1, r2⟩ := sqrt_bounds (x := (3.6 : ℝ)) (a := 1.8973) (b := 1.8974)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr : 0 < √(3.6 : ℝ) := by linarith
  constructor
  · rw [lt_div_iff₀ hr]; nlinarith
  · rw [div_lt_iff₀ hr]; nlinarith

/-- **Example 3-1, segment BC (shallow concentrated, unpaved).** The velocity is
`1.61345 ft/s` (TR-55: 1.6) and the travel time is between 0.2410 and 0.2411 h (TR-55: 0.24). -/
theorem example31_shallow :
    shallowV false 0.01 = 1.61345 ∧
      0.2410 < shallowTt false 1400 0.01 ∧ shallowTt false 1400 0.01 < 0.2411 := by
  have hV : shallowV false 0.01 = 1.61345 := by
    simp only [shallowV, shallowVUnpaved, Bool.false_eq_true, ↓reduceIte, sqrt_001]
    norm_num
  refine ⟨hV, ?_, ?_⟩ <;> rw [shallowTt, hV, Tt] <;> norm_num

/-- **Example 3-1, segment CD (channel).** With `r = 27/28.2 ft` the Manning velocity is
between 2.0469 and 2.0471 ft/s (TR-55: 2.05). -/
theorem example31_channel_V :
    2.0469 < manningV 0.05 (27 / 28.2) 0.005 ∧ manningV 0.05 (27 / 28.2) 0.005 < 2.0471 := by
  unfold manningV
  obtain ⟨y1, y2⟩ := rpow_frac_bounds (x := (27 / 28.2 : ℝ)) (a := 0.971426) (b := 0.971427)
    (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨r1, r2⟩ := sqrt_bounds (x := (0.005 : ℝ)) (a := 0.0707106) (b := 0.0707107)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at y1 y2
  set y := (27 / 28.2 : ℝ) ^ ((2 : ℝ) / 3)
  set r := √(0.005 : ℝ)
  have e : 1.49 * y * r / 0.05 = 29.8 * (y * r) := by ring
  rw [e]
  constructor <;> nlinarith

/-- **Example 3-1, segment CD (channel).** The travel time is between 0.9905 and 0.9908 h
(TR-55: 0.99). -/
theorem example31_channel :
    0.9905 < channelTt 0.05 (27 / 28.2) 0.005 7300 ∧
      channelTt 0.05 (27 / 28.2) 0.005 7300 < 0.9908 := by
  obtain ⟨v1, v2⟩ := example31_channel_V
  unfold channelTt Tt
  have hV : 0 < manningV 0.05 (27 / 28.2) 0.005 := by linarith
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- The flow path of Example 3-1: sheet flow, then unpaved shallow flow, then the channel. -/
noncomputable def example31Path : List Segment :=
  [Segment.sheet 0.24 100 3.6 0.01, Segment.shallow false 1400 0.01,
    Segment.channel 0.05 (27 / 28.2) 0.005 7300]

/-- **Example 3-1, watershed Tc.** The sum of the three segment times is between 1.527 and
1.529 h, which TR-55 prints as 1.53 h. -/
theorem example31_Tc : 1.527 < pathTc example31Path ∧ pathTc example31Path < 1.529 := by
  have hTc : pathTc example31Path = sheetTt 0.24 100 3.6 0.01 + shallowTt false 1400 0.01 +
      channelTt 0.05 (27 / 28.2) 0.005 7300 := by
    simp [pathTc, example31Path, Segment.time, TcSum]
    ring
  obtain ⟨a1, a2⟩ := example31_sheet
  obtain ⟨-, b1, b2⟩ := example31_shallow
  obtain ⟨c1, c2⟩ := example31_channel
  rw [hTc]
  constructor <;> linarith

end Tc
