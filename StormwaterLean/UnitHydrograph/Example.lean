/-
Unit hydrograph — validation: NEH 630 Example 16-1 (composite flood hydrograph) from the Lean
definitions.

Source: USDA-NRCS, National Engineering Handbook Part 630, Chapter 16 (March 2007),
        Example 16-1, pp. 16-7 to 16-13: Tables 16-2, 16-3 and 16-4.

Published inputs: drainage area 4.6 mi², `Tc = 2.3 h`, CN 85 (ARC II), 6-hour storm.
Published results:
* Step 1: `ΔD = 0.133 × 2.3 = 0.306`, use 0.3 h; `Tp = 0.3/2 + 0.6 × 2.3 = 1.53 h`;
  `qp = 484 × 4.6 × 1 / 1.53 = 1,455 ft³/s`.
* Step 3: unit hydrograph ordinates read at 0.3 h (Table 16-4(a), column 2) sum to 9,914;
  `9,914 × 0.3 = 2,974` vs `645.33 × 4.6 × 1 = 2,969 ft³/s·h`, "less than 1 percent".
* Table 16-3: accumulated runoff from accumulated rainfall with CN 85.
* Table 16-4(d): the flood hydrograph (46 ordinates, 0 to 13.5 h), peak 2,356 ft³/s at 6.3 h,
  ordinates summing to 33,409.

The rainfall excess is entered in hundredths of an inch and the unit hydrograph in ft³/s, both
as published, so every flood ordinate is an exact rational number. The theorems compare it with
the published, rounded, ordinates.
-/
import StormwaterLean.UnitHydrograph.Timing
import StormwaterLean.UnitHydrograph.Convolution

namespace UH

open Finset

/-! ## Step 1: unit duration, time to peak, peak discharge -/

/-- `ΔD = 0.133 × 2.3 = 0.3059` h (NEH prints 0.306, "use 0.3 hours"); the exact rule
`(2/15) Tc` gives 0.30667 h. Both round to 0.3 h. -/
theorem example161_dD : (0.133 : ℝ) * 2.3 = 0.3059 ∧ 0.306 < (2 / 15 : ℝ) * 2.3 ∧
    (2 / 15 : ℝ) * 2.3 < 0.307 := by
  norm_num

/-- `Tp = 0.3/2 + 0.6 × 2.3 = 1.53` h, exactly. -/
theorem example161_Tp : timeToPeakTc 0.3 2.3 = 1.53 := by
  rw [timeToPeakTc_eq]; norm_num

/-- `qp = 484 × 4.6 × 1 / 1.53` lies between 1455.1 and 1455.2 ft³/s (NEH: 1,455). -/
theorem example161_qp : 1455.1 < peak484 4.6 1 1.53 ∧ peak484 4.6 1 1.53 < 1455.2 := by
  unfold peak484; constructor <;> norm_num

/-! ## Step 3: volume of the unit hydrograph -/

/-- Unit hydrograph ordinates (ft³/s) at 0.0, 0.3, …, 7.8 h, as read in NEH 630 Table 16-4(a),
column 2. -/
def uhList : List ℕ :=
  [0, 140, 439, 923, 1332, 1455, 1378, 1166, 873, 601, 436, 324, 235, 171, 124, 90, 65, 47,
   35, 25, 18, 14, 11, 7, 4, 1, 0]

/-- Incremental runoff in hundredths of an inch for the 0.3-h steps ending at 0.3, 0.6, …,
6.0 h (NEH 630 Table 16-3, column 4). -/
def excessList : List ℕ :=
  [0, 12, 27, 33, 26, 18, 12, 6, 0, 0, 1, 5, 11, 25, 36, 42, 31, 24, 19, 9]

/-- The published flood hydrograph (ft³/s) at 0.0, 0.3, …, 13.5 h (NEH 630 Table 16-4(d),
column 3). -/
def floodList : List ℕ :=
  [0, 0, 17, 90, 275, 590, 978, 1334, 1566, 1629, 1528, 1310, 1056, 842, 730, 769, 989, 1358,
   1783, 2142, 2346, 2356, 2179, 1863, 1494, 1144, 845, 611, 441, 320, 232, 168, 122, 89, 65,
   47, 34, 25, 17, 11, 7, 4, 2, 1, 0, 0]

/-- The unit hydrograph as a function of the step number (zero after the table ends). -/
def uhEx (j : ℕ) : ℝ := uhList.getD j 0

/-- The rainfall excess in inches as a function of the step number (zero after the storm). -/
noncomputable def excessEx (k : ℕ) : ℝ := (excessList.getD k 0 : ℝ) / 100

/-- The table lengths: 27 unit hydrograph ordinates, 20 excess increments, 46 flood ordinates
(`46 = 27 + 20 − 1`). -/
theorem example161_lengths :
    uhList.length = 27 ∧ excessList.length = 20 ∧ floodList.length = 46 := by decide

/-- The unit hydrograph ordinates add up to 9,914 (NEH Step 3). -/
theorem example161_uh_sum : ∑ j ∈ range 27, uhEx j = 9914 := by
  simp [uhEx, uhList, sum_range_succ]; norm_num

/-- **Step 3, volume check.** The tabulated unit hydrograph holds `9914 × 0.3 = 2974.2` ft³/s·h,
the exact one-inch volume is `645.33 × 4.6 = 2968.53…` (NEH: 2,969), and they differ by less
than 0.2 % (NEH: "less than 1 percent"). -/
theorem example161_uh_volume :
    volume 0.3 uhEx 27 = 2974.2 ∧ 2968.5 < convFactor * 4.6 ∧ convFactor * 4.6 < 2968.6 ∧
      volume 0.3 uhEx 27 - convFactor * 4.6 < 0.002 * (convFactor * 4.6) := by
  rw [volume, example161_uh_sum, convFactor_eq]
  norm_num

/-- The excess adds up to 3.37 inches, the runoff from the whole storm (NEH Table 16-3). -/
theorem example161_excess_sum : ∑ k ∈ range 20, excessEx k = 3.37 := by
  simp [excessEx, excessList, sum_range_succ]; norm_num

/-! ## Table 16-3 from Module 1 -/

/-- Module 1's retention for CN 85: `S = 1000/85 − 10 = 30/17` in. -/
theorem S_85 : NRCS.S 85 = 30 / 17 := by unfold NRCS.S; norm_num

/-- **Table 16-3, column 3, from Module 1.** Module 1's runoff `Q(P)` with CN 85 and λ = 0.2,
evaluated at the tabulated accumulated rainfall, rounds to the published accumulated runoff at
every row checked here (within 0.005 in). -/
theorem example161_runoff_table :
    |NRCS.Q 0.87 0.2 (NRCS.S 85) - 0.12| ≤ 0.005 ∧
    |NRCS.Q 1.40 0.2 (NRCS.S 85) - 0.39| ≤ 0.005 ∧
    |NRCS.Q 1.89 0.2 (NRCS.S 85) - 0.72| ≤ 0.005 ∧
    |NRCS.Q 2.24 0.2 (NRCS.S 85) - 0.98| ≤ 0.005 ∧
    |NRCS.Q 2.48 0.2 (NRCS.S 85) - 1.16| ≤ 0.005 ∧
    |NRCS.Q 2.63 0.2 (NRCS.S 85) - 1.28| ≤ 0.005 ∧
    |NRCS.Q 2.70 0.2 (NRCS.S 85) - 1.34| ≤ 0.005 ∧
    |NRCS.Q 2.71 0.2 (NRCS.S 85) - 1.35| ≤ 0.005 ∧
    |NRCS.Q 2.77 0.2 (NRCS.S 85) - 1.40| ≤ 0.005 ∧
    |NRCS.Q 2.91 0.2 (NRCS.S 85) - 1.51| ≤ 0.005 ∧
    |NRCS.Q 3.20 0.2 (NRCS.S 85) - 1.76| ≤ 0.005 ∧
    |NRCS.Q 3.62 0.2 (NRCS.S 85) - 2.12| ≤ 0.005 ∧
    |NRCS.Q 4.43 0.2 (NRCS.S 85) - 2.85| ≤ 0.005 ∧
    |NRCS.Q 4.70 0.2 (NRCS.S 85) - 3.09| ≤ 0.005 ∧
    |NRCS.Q 4.90 0.2 (NRCS.S 85) - 3.28| ≤ 0.005 ∧
    |NRCS.Q 5.00 0.2 (NRCS.S 85) - 3.37| ≤ 0.005 := by
  rw [S_85]
  simp only [NRCS.Q, NRCS.Pe, NRCS.Ia]
  norm_num [abs_le]

/-- Below the initial abstraction (`0.2 S = 0.353` in) there is no runoff: rows 0.0 and 0.37 in
(NEH prints 0.00 for both; 0.37 in gives `Q = 0.0002` in). -/
theorem example161_runoff_small :
    NRCS.Q 0 0.2 (NRCS.S 85) = 0 ∧ |NRCS.Q 0.37 0.2 (NRCS.S 85)| ≤ 0.005 := by
  rw [S_85]
  simp only [NRCS.Q, NRCS.Pe, NRCS.Ia]
  norm_num [abs_le]

/-- **One printed value differs.** At 4.08 in of rainfall Module 1 gives `Q` between 2.529 and
2.530 in, which rounds to 2.53; NEH Table 16-3 prints 2.54. (The increment column, 0.42 and 0.31
around this row, is consistent with 2.54; the difference is 0.01 in.) -/
theorem example161_runoff_408 :
    2.529 < NRCS.Q 4.08 0.2 (NRCS.S 85) ∧ NRCS.Q 4.08 0.2 (NRCS.S 85) < 2.530 := by
  rw [S_85]
  simp only [NRCS.Q, NRCS.Pe, NRCS.Ia]
  norm_num

/-! ## Table 16-4: the flood hydrograph -/

/-- The flood hydrograph in hundredths of ft³/s, as an exact natural number:
`Σ_k (excess in hundredths) × (unit hydrograph)`. -/
def floodHundredths (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), excessList.getD k 0 * uhList.getD (n - k) 0

/-- The Lean flood hydrograph `conv excessEx uhEx` is `floodHundredths / 100`. -/
theorem conv_example161 (n : ℕ) : conv excessEx uhEx n = (floodHundredths n : ℝ) / 100 := by
  rw [conv, floodHundredths, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [excessEx, uhEx]; push_cast; ring

/-- **43 of the 46 published ordinates are the exact convolution, rounded.** For every step
other than 8.7, 9.0 and 10.8 h, the published ordinate is within 0.5 ft³/s of the exact value. -/
theorem example161_ordinates_round :
    ∀ n < 46, n ≠ 29 → n ≠ 30 → n ≠ 36 →
      100 * floodList.getD n 0 ≤ floodHundredths n + 50 ∧
        floodHundredths n ≤ 100 * floodList.getD n 0 + 50 := by
  decide +kernel

/-- **The other three are one less.** At 8.7, 9.0 and 10.8 h the exact values are 320.59,
232.60 and 34.54 ft³/s; NEH prints 320, 232 and 34 (dropped decimals instead of rounding). -/
theorem example161_ordinates_three :
    floodHundredths 29 = 32059 ∧ floodHundredths 30 = 23260 ∧ floodHundredths 36 = 3454 ∧
      floodList.getD 29 0 = 320 ∧ floodList.getD 30 0 = 232 ∧ floodList.getD 36 0 = 34 := by
  decide +kernel

/-- **Every published ordinate is within 1 ft³/s of the exact convolution.** -/
theorem example161_ordinates :
    ∀ n < 46, |conv excessEx uhEx n - floodList.getD n 0| ≤ 1 := by
  have h : ∀ n < 46, 100 * floodList.getD n 0 ≤ floodHundredths n + 100 ∧
      floodHundredths n ≤ 100 * floodList.getD n 0 + 100 := by decide +kernel
  intro n hn
  obtain ⟨h1, h2⟩ := h n hn
  have h1' : (100 : ℝ) * floodList.getD n 0 ≤ floodHundredths n + 100 := by exact_mod_cast h1
  have h2' : (floodHundredths n : ℝ) ≤ 100 * floodList.getD n 0 + 100 := by exact_mod_cast h2
  rw [conv_example161, abs_le]
  constructor <;> linarith

/-- **Peak.** The exact flood hydrograph peaks at step 21 (6.3 h) with 2356.15 ft³/s; NEH:
2,356 ft³/s at 6.3 h. No other step is higher. -/
theorem example161_peak :
    conv excessEx uhEx 21 = 2356.15 ∧ ∀ n < 46, conv excessEx uhEx n ≤ conv excessEx uhEx 21 := by
  have h1 : floodHundredths 21 = 235615 := by decide +kernel
  have h2 : ∀ n < 46, floodHundredths n ≤ floodHundredths 21 := by decide +kernel
  refine ⟨by rw [conv_example161, h1]; norm_num, fun n hn => ?_⟩
  rw [conv_example161, conv_example161]
  have : (floodHundredths n : ℝ) ≤ floodHundredths 21 := by exact_mod_cast h2 n hn
  linarith

/-- The excess is zero from step 20 on. -/
theorem excessEx_eq_zero {k : ℕ} (hk : 20 ≤ k) : excessEx k = 0 := by
  rw [excessEx, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (by simpa [excessList] using hk)]; simp

/-- The unit hydrograph is zero from step 27 on. -/
theorem uhEx_eq_zero {j : ℕ} (hj : 27 ≤ j) : uhEx j = 0 := by
  rw [uhEx, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (by simpa [uhList] using hj)]; simp

/-- **Volume conservation in Example 16-1.** By `sum_conv_eq_mul`, the exact flood ordinates add
up to `3.37 × 9914 = 33410.18`; NEH's rounded ordinates add up to 33,409 (difference 0.004 %).
The flood volume is `0.3 × 33410.18 = 10023.054` ft³/s·h (NEH Step 10: 10,022.7). -/
theorem example161_volume :
    ∑ n ∈ range 46, conv excessEx uhEx n = 33410.18 ∧
      (floodList.sum : ℝ) = 33409 ∧ volume 0.3 (conv excessEx uhEx) 46 = 10023.054 := by
  have hs : ∑ n ∈ range 46, conv excessEx uhEx n = 33410.18 := by
    rw [sum_conv_eq_mul (M := 20) (R := 27) (fun k hk => excessEx_eq_zero hk)
      (fun j hj => uhEx_eq_zero hj) (by norm_num), example161_excess_sum, example161_uh_sum]
    norm_num
  refine ⟨hs, ?_, ?_⟩
  · have : floodList.sum = 33409 := by decide
    exact_mod_cast this
  · rw [volume, hs]; norm_num

/-! ## Figure 16-2: the peaks of four unit hydrographs -/

/-- **Figure 16-2, areas B and C1.** Area B (4.6 mi², `Tc = 6.0`, `ΔD = 0.8`) and sub-area C1
(2.6 mi², same timing) have `Tp = 0.8/2 + 0.6 × 6.0 = 4.0` h and peaks 556.6 and 314.6 ft³/s;
NEH prints 557 and 315. -/
theorem fig162_B_C1 : timeToPeakTc 0.8 6.0 = 4.0 ∧
    556.5 < peak484 4.6 1 4.0 ∧ peak484 4.6 1 4.0 < 556.7 ∧
    314.5 < peak484 2.6 1 4.0 ∧ peak484 2.6 1 4.0 < 314.7 := by
  rw [timeToPeakTc_eq]; unfold peak484; norm_num

/-- **Figure 16-2, sub-area C2: a printed value that does not follow from the equations.**
With 2.0 mi², `Tc = 1.5` h and `ΔD = 0.2` h, `Tp = 0.2/2 + 0.6 × 1.5 = 1.0` h (as printed) and
`qp = 484 × 2.0 / 1.0 = 968` ft³/s exactly; NEH prints 988 ft³/s. -/
theorem fig162_C2 : timeToPeakTc 0.2 1.5 = 1.0 ∧ peak484 2.0 1 1.0 = 968 := by
  rw [timeToPeakTc_eq]; unfold peak484; norm_num

end UH
