/-
Weirs and orifices — check: published NRCS examples reproduced from the definitions.

1. NEH Part 650, Engineering Field Handbook, Chapter 3, Hydraulics (210-650-H, 2nd Ed.,
   July 2022), §650.0306 K(4)(iv), pp. 650-3.52 to 650-3.54: gabion drop structure, 10-ft
   broad-crested weir, `C_w = 3.1`, upstream head 2 ft, free flow "88 ft³/s"; downstream head
   0.9 ft, submerged flow by eq. 3-28 "= 77 cfs"; graphical reading of Fig. 3-48 at 0.45:
   ratio 0.875, "88 cfs · 0.875 = 77 cfs".
2. NEH Part 630, Chapter 17, Flood Routing (210-VI-NEH, Amend. 69, April 2014), Table 17-10,
   p. 17-20: two-stage principal spillway elevation–discharge data, and the text on p. 17-19.

Units as printed: ft, ft³/s.
-/
import StormwaterLean.Outlets.Stages

namespace Outlets

open Real

/-- A computed value `x` prints as the whole number `p`: `|x − p| < 0.5`. -/
def roundsToWhole (x p : ℝ) : Prop := |x - p| < 0.5

/-! ## EFH gabion drop structure -/

/-- The free-flow discharge of the example is `3.1 · 10 · 2^{3/2} = 62 √2` ft³/s. -/
theorem gabion_free_eq : weirQ 3.1 10 2 = 62 * √2 := by
  unfold weirQ; rw [rpow_three_halves (by norm_num)]; ring

/-- **Free flow**: `62 √2` lies between 87.68 and 87.69 ft³/s and prints as the handbook's 88. -/
theorem gabion_free :
    87.68 < weirQ 3.1 10 2 ∧ weirQ 3.1 10 2 < 87.69 ∧ roundsToWhole (weirQ 3.1 10 2) 88 := by
  have h1 : 1.41421 < √(2 : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √(2 : ℝ) < 1.41422 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [gabion_free_eq]
  refine ⟨by linarith, by linarith, ?_⟩
  unfold roundsToWhole; rw [abs_lt]; constructor <;> linarith

/-- The Villemonte factor at the example's ratio `0.9/2 = 0.45` lies between 0.870 and 0.871. -/
theorem villemonte_045_bounds : 0.870 < villemonte 0.45 ∧ villemonte 0.45 < 0.871 := by
  have hs1 : 0.67082 < √(0.45 : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : √(0.45 : ℝ) < 0.67083 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlo : 0.698126 < 1 - (0.45 : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [rpow_three_halves (by norm_num)]; nlinarith
  have hhi : 1 - (0.45 : ℝ) ^ ((3 : ℝ) / 2) < 0.698131 := by
    rw [rpow_three_halves (by norm_num)]; nlinarith
  unfold villemonte
  constructor
  · calc (0.870 : ℝ) < (0.698126 : ℝ) ^ (0.385 : ℝ) :=
          (lt_rpow_0385_iff (by norm_num) (by norm_num)).2 (by norm_num)
      _ < _ := Real.rpow_lt_rpow (by norm_num) hlo (by norm_num)
  · calc (1 - (0.45 : ℝ) ^ ((3 : ℝ) / 2)) ^ (0.385 : ℝ) < (0.698131 : ℝ) ^ (0.385 : ℝ) :=
          Real.rpow_lt_rpow (by linarith) hhi (by norm_num)
      _ < 0.871 := (rpow_0385_lt_iff (by norm_num) (by norm_num)).2 (by norm_num)

/-- The submergence ratio of the example: 0.9 ft over 2 ft is 0.45. -/
theorem gabion_ratio : (0.9 : ℝ) / 2 = 0.45 := by norm_num

/-- **Submerged flow, as the handbook computes it** (rounded free flow 88 × factor): between
76.56 and 76.65 ft³/s, which prints as the handbook's 77. -/
theorem gabion_submerged_printed :
    76.56 < submergedWeirQ 88 0.45 ∧ submergedWeirQ 88 0.45 < 76.65 ∧
      roundsToWhole (submergedWeirQ 88 0.45) 77 := by
  obtain ⟨h1, h2⟩ := villemonte_045_bounds
  unfold submergedWeirQ
  refine ⟨by linarith, by linarith, ?_⟩
  unfold roundsToWhole; rw [abs_lt]; constructor <;> linarith

/-- **Submerged flow from the unrounded free flow** `62 √2`: between 76.28 and 76.38 ft³/s,
which prints as 76, not 77. The handbook's 77 comes from rounding the free flow to 88 first. -/
theorem gabion_submerged_exact :
    76.28 < submergedWeirQ (weirQ 3.1 10 2) 0.45 ∧
      submergedWeirQ (weirQ 3.1 10 2) 0.45 < 76.38 ∧
      roundsToWhole (submergedWeirQ (weirQ 3.1 10 2) 0.45) 76 := by
  obtain ⟨q1, q2, -⟩ := gabion_free
  obtain ⟨v1, v2⟩ := villemonte_045_bounds
  unfold submergedWeirQ
  have a1 : 87.68 * 0.870 < weirQ 3.1 10 2 * villemonte 0.45 := by nlinarith
  have a2 : weirQ 3.1 10 2 * villemonte 0.45 < 87.69 * 0.871 := by nlinarith
  refine ⟨by linarith, by linarith, ?_⟩
  unfold roundsToWhole; rw [abs_lt]; constructor <;> linarith

/-- **Graph versus equation**: the handbook's reading of Fig. 3-48 at 0.45 (ratio 0.875) is
above eq. 3-28's value there (below 0.871); both give 77 after multiplying by 88. -/
theorem gabion_figure_reading :
    villemonte 0.45 < 0.875 ∧ roundsToWhole (88 * 0.875) 77 := by
  refine ⟨by linarith [villemonte_045_bounds.2], ?_⟩
  unfold roundsToWhole; norm_num [abs_lt]

/-! ## NEH 630 Table 17-10: two-stage principal spillway -/

/-- **Stage 1 alone** (elevations 583.7 to 586.0 ft, where both first-stage columns are printed
and the second stage has not started): the total is the smaller of weir #1 and orifice #1 in
every row: 75.3, 92.8, 114.6, 133.0. -/
theorem t1710_stage1 :
    min (75.3 : ℝ) 89.5 = 75.3 ∧ min (92.8 : ℝ) 101.0 = 92.8 ∧
      min (122.6 : ℝ) 114.6 = 114.6 ∧ min (162.0 : ℝ) 133.0 = 133.0 := by
  norm_num

/-- **Stage 1 control change**: weir #1 governs at 584.2 ft (92.8 < 101.0) and orifice #1 at
585.0 ft (114.6 < 122.6), so the first stage switches from weir to orifice control between these
rows, as the handbook says ("At elevation 585, control shifts from weir to orifice"). -/
theorem t1710_switch1 : (92.8 : ℝ) < 101.0 ∧ (114.6 : ℝ) < 122.6 := by norm_num

/-- **Both stages, conduit cap** (elevations 587.5 to 589.5 ft): with orifice #1 governing the
first stage, the total equals `min (orifice #1 + weir #2) (orifice #2)` in every row:
203.6, 289.0, 353.0, 357.0, 361.0. -/
theorem t1710_stage2 :
    min ((159.0 : ℝ) + 44.6) 343.0 = 203.6 ∧ min ((163.0 : ℝ) + 126.0) 347.0 = 289.0 ∧
      min ((170.0 : ℝ) + 232.0) 353.0 = 353.0 ∧ min ((176.0 : ℝ) + 357.0) 357.0 = 357.0 ∧
      min ((182.0 : ℝ) + 499.0) 361.0 = 361.0 := by
  norm_num

/-- **Stage 2 control change**: the inlets deliver less than the conduit at 588.0 ft
(289 < 347) and more at 588.5 ft (402 > 353), so control passes to orifice #2 between these
rows, as the handbook says ("at elevation 588.5, control shifts from weir to orifice for the
second stage"). -/
theorem t1710_switch2 : (163.0 : ℝ) + 126.0 < 347.0 ∧ (353.0 : ℝ) < 170.0 + 232.0 := by
  norm_num

/-- **Rows 590.0 and 590.2 ft** (orifice #1 not printed): whatever the first stage delivers
(`c ≥ 0`), the rule gives the printed totals 365.0 and 367.0, because weir #2 alone already
exceeds the conduit. -/
theorem t1710_conduit (c : ℝ) (hc : 0 ≤ c) :
    min (c + 656.0) 365.0 = 365.0 ∧ min (c + 722.0) 367.0 = 367.0 := by
  constructor <;> exact min_eq_right (by linarith)

/-- **The handbook's sums between 585 and 588.5 ft**: "The total discharges for the elevations
between 585 and 588.5 are equal to the sum of columns 3 and 4": 133.0 + 0 at 586.0,
149.0 + 0.0 at 587.0, 159.0 + 44.6 at 587.5, 163.0 + 126.0 at 588.0. -/
theorem t1710_sum_cols34 :
    (133.0 : ℝ) + 0 = 133.0 ∧ (149.0 : ℝ) + 0.0 = 149.0 ∧ (159.0 : ℝ) + 44.6 = 203.6 ∧
      (163.0 : ℝ) + 126.0 = 289.0 := by
  norm_num

/-- **The two onset rows**: at 583.2 ft orifice #1 is printed as 0.0 but the total is weir #1's
60.3, and at 587.0 ft orifice #2 is printed as 0.0 but the total is 149.0. So a printed 0.0 at the
first row of an orifice column is where that column starts, not an orifice capacity of zero:
taking it as a capacity in the min rule would give 0. -/
theorem t1710_onset :
    min (60.3 : ℝ) 0.0 = 0 ∧ (60.3 : ℝ) ≠ 0 ∧ min (min (206.0 : ℝ) 149.0 + 0.0) 0.0 = 0 ∧
      min (206.0 : ℝ) 149.0 + 0.0 = 149.0 := by
  norm_num

/-- **The total column rises with elevation** (all 23 printed rows, 580.0 to 600.0 ft), as the
monotonicity theorems of Step 4 require. -/
theorem t1710_total_monotone :
    (0.0 : ℝ) ≤ 4.1 ∧ (4.1 : ℝ) ≤ 11.6 ∧ (11.6 : ℝ) ≤ 21.3 ∧ (21.3 : ℝ) ≤ 32.8 ∧
      (32.8 : ℝ) ≤ 45.8 ∧ (45.8 : ℝ) ≤ 60.3 ∧ (60.3 : ℝ) ≤ 75.3 ∧ (75.3 : ℝ) ≤ 92.8 ∧
      (92.8 : ℝ) ≤ 114.6 ∧ (114.6 : ℝ) ≤ 133.0 ∧ (133.0 : ℝ) ≤ 149.0 ∧ (149.0 : ℝ) ≤ 203.6 ∧
      (203.6 : ℝ) ≤ 289.0 ∧ (289.0 : ℝ) ≤ 353.0 ∧ (353.0 : ℝ) ≤ 357.0 ∧ (357.0 : ℝ) ≤ 361.0 ∧
      (361.0 : ℝ) ≤ 365.0 ∧ (365.0 : ℝ) ≤ 367.0 ∧ (367.0 : ℝ) ≤ 374.0 ∧ (374.0 : ℝ) ≤ 382.0 ∧
      (382.0 : ℝ) ≤ 401.0 ∧ (401.0 : ℝ) ≤ 432.0 := by
  norm_num

end Outlets
