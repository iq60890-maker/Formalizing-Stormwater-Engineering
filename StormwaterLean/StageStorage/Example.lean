/-
Stage–storage — check: published NRCS examples reproduced from the definitions.

1. NEH Part 630, Chapter 17, Flood Routing (210-VI-NEH, Amend. 69, April 2014), Table 17-1,
   p. 17-5 (repeated as Table 17-9, p. 17-18): elevation, surface area and storage at a
   reservoir site, by the average-end-area method.
2. NEH Part 650, Chapter 11, Ponds and Reservoirs (210-650-H, 2nd Ed., Feb 2021), §650.1117 C,
   pp. 650-11.82 to 650-11.83: volume of an excavated pond by the prismoidal formula
   (12 ft deep, bottom 40 ft × 100 ft, 4:1 ramp end, other slopes 2:1).
3. The same chapter, §650.1103 E, p. 650-11.20: the 0.4 rule, 3.2 acres × 12.5 ft → 16.0 ac-ft.

Units as printed: ft, acres, acre-ft (Table 17-1); ft, ft², ft³, yd³ (excavated pond).
-/
import StormwaterLean.StageStorage.Frustum

namespace Storage

/-! ## NEH 630 Table 17-1 -/

/-- Table 17-1, column 1: elevations (ft). -/
def t171Elev : ℕ → ℝ
  | 0 => 570 | 1 => 572 | 2 => 574 | 3 => 576 | 4 => 580 | 5 => 585 | 6 => 590 | 7 => 595
  | _ => 600

/-- Table 17-1, column 2: surface areas (acres). -/
def t171Area : ℕ → ℝ
  | 0 => 0 | 1 => 9.64 | 2 => 27.09 | 3 => 54.5 | 4 => 88.75 | 5 => 124.59 | 6 => 182.6
  | 7 => 228.67 | _ => 271.35

/-- A computed value `x` prints as `p` to two decimals: `|x − p| ≤ 0.005`. -/
def roundsTo (x p : ℝ) : Prop := |x - p| ≤ 0.005

/-- **Column 3 (average surface area)**: the exact means are 4.82, 18.365, 40.795, 71.625,
106.67, 153.595, 205.635, 250.01, and each prints as NEH's 4.82, 18.37, 40.80, 71.63, 106.67,
153.60, 205.64, 250.01. -/
theorem t171_col3 :
    roundsTo ((t171Area 0 + t171Area 1) / 2) 4.82 ∧
    roundsTo ((t171Area 1 + t171Area 2) / 2) 18.37 ∧
    roundsTo ((t171Area 2 + t171Area 3) / 2) 40.80 ∧
    roundsTo ((t171Area 3 + t171Area 4) / 2) 71.63 ∧
    roundsTo ((t171Area 4 + t171Area 5) / 2) 106.67 ∧
    roundsTo ((t171Area 5 + t171Area 6) / 2) 153.60 ∧
    roundsTo ((t171Area 6 + t171Area 7) / 2) 205.64 ∧
    roundsTo ((t171Area 7 + t171Area 8) / 2) 250.01 := by
  simp only [roundsTo, t171Area]
  norm_num [abs_le]

/-- **Column 4 (depth increments)**: 2, 2, 2, 4, 5, 5, 5, 5 ft. -/
theorem t171_col4 :
    t171Elev 1 - t171Elev 0 = 2 ∧ t171Elev 2 - t171Elev 1 = 2 ∧ t171Elev 3 - t171Elev 2 = 2 ∧
    t171Elev 4 - t171Elev 3 = 4 ∧ t171Elev 5 - t171Elev 4 = 5 ∧ t171Elev 6 - t171Elev 5 = 5 ∧
    t171Elev 7 - t171Elev 6 = 5 ∧ t171Elev 8 - t171Elev 7 = 5 := by
  simp only [t171Elev]; norm_num

/-- **Column 5 (storage increments, acre-ft)** from `increment`: the exact values 9.64, 36.73,
81.59, 286.5, 533.35, 767.975, 1028.175, 1250.05 print as NEH's 9.64, 36.73, 81.59, 286.50,
533.35, 767.98, 1,028.18, 1,250.05. -/
theorem t171_col5 :
    roundsTo (increment t171Elev t171Area 0) 9.64 ∧
    roundsTo (increment t171Elev t171Area 1) 36.73 ∧
    roundsTo (increment t171Elev t171Area 2) 81.59 ∧
    roundsTo (increment t171Elev t171Area 3) 286.50 ∧
    roundsTo (increment t171Elev t171Area 4) 533.35 ∧
    roundsTo (increment t171Elev t171Area 5) 767.98 ∧
    roundsTo (increment t171Elev t171Area 6) 1028.18 ∧
    roundsTo (increment t171Elev t171Area 7) 1250.05 := by
  simp only [roundsTo, increment, avgEndArea, t171Elev, t171Area]
  norm_num [abs_le]

/-- **Column 6 (accumulated storage, acre-ft)** from `accumulated`: 0.00, 9.64, 46.37, 127.96,
414.46, 947.81, 1,715.79, 2,743.96, 3,994.01, as printed. -/
theorem t171_col6 :
    roundsTo (accumulated t171Elev t171Area 0) 0 ∧
    roundsTo (accumulated t171Elev t171Area 1) 9.64 ∧
    roundsTo (accumulated t171Elev t171Area 2) 46.37 ∧
    roundsTo (accumulated t171Elev t171Area 3) 127.96 ∧
    roundsTo (accumulated t171Elev t171Area 4) 414.46 ∧
    roundsTo (accumulated t171Elev t171Area 5) 947.81 ∧
    roundsTo (accumulated t171Elev t171Area 6) 1715.79 ∧
    roundsTo (accumulated t171Elev t171Area 7) 2743.96 ∧
    roundsTo (accumulated t171Elev t171Area 8) 3994.01 := by
  simp only [roundsTo, accumulated, Finset.sum_range_succ, Finset.sum_range_zero, increment,
    avgEndArea, t171Elev, t171Area]
  norm_num [abs_le]

/-- **The total is exact**: the storage at elevation 600 ft is exactly 3,994.01 acre-ft. -/
theorem t171_total : accumulated t171Elev t171Area 8 = 3994.01 := by
  simp only [accumulated, Finset.sum_range_succ, Finset.sum_range_zero, increment,
    avgEndArea, t171Elev, t171Area]
  norm_num

/-- NEH accumulated the unrounded increments: the exact running total at 590 ft is
1,715.785 acre-ft (printed 1,715.79), and adding the printed 1,028.18 to the printed 1,715.79
would give 2,743.97, not the printed 2,743.96. -/
theorem t171_unrounded :
    accumulated t171Elev t171Area 6 = 1715.785 ∧ (1715.79 : ℝ) + 1028.18 = 2743.97 := by
  refine ⟨?_, by norm_num⟩
  simp only [accumulated, Finset.sum_range_succ, Finset.sum_range_zero, increment,
    avgEndArea, t171Elev, t171Area]
  norm_num

/-- Table 17-1's elevations rise. -/
theorem t171Elev_mono : Monotone t171Elev := by
  refine monotone_nat_of_le_succ fun n => ?_
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp only [t171Elev]; norm_num
  | n + 8 => simp [t171Elev]

/-- Table 17-1's areas are non-negative. -/
theorem t171Area_nonneg (i : ℕ) : 0 ≤ t171Area i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp only [t171Area]; norm_num
  | n + 8 => simp only [t171Area]; norm_num

/-- **Column 6 never decreases** (an instance of `accumulated_mono`). -/
theorem t171_mono : Monotone (accumulated t171Elev t171Area) :=
  accumulated_mono t171Elev_mono t171Area_nonneg

/-- **The bottom layer as a cone.** Table 17-1 starts from zero area at 570 ft. If the bottom
2 ft are cone-shaped, the frustum formula gives `2 × 9.64 / 3 = 6.43` acre-ft, and the printed
average-end-area value 9.64 is exactly 3/2 of that (the worst case of
`avgEndArea_le_three_halves_frustum`). -/
theorem t171_first_layer :
    frustum (t171Area 0) (t171Area 1) 2 = 19.28 / 3 ∧
    increment t171Elev t171Area 0 = 3 / 2 * frustum (t171Area 0) (t171Area 1) 2 := by
  simp only [t171Area, increment, t171Elev]
  rw [frustum_cone]
  constructor
  · norm_num
  · unfold avgEndArea; norm_num

/-- **The frustum total is below the printed total.** Summing the frustum formula over the eight
layers of Table 17-1 gives less than 3,994.01 acre-ft (an instance of
`frustum_le_avgEndArea`, strict in the first layer). -/
theorem t171_frustum_total_lt :
    ∑ i ∈ Finset.range 8,
        frustum (t171Area i) (t171Area (i + 1)) (t171Elev (i + 1) - t171Elev i) <
      3994.01 := by
  rw [← t171_total, accumulated]
  apply Finset.sum_lt_sum
  · intro i _
    exact frustum_le_avgEndArea (t171Area_nonneg _) (t171Area_nonneg _)
      (by linarith [t171Elev_mono (Nat.le_succ i)])
  · refine ⟨0, by simp, ?_⟩
    simp only [increment, t171Area, t171Elev, zero_add]
    rw [frustum_cone]; unfold avgEndArea; norm_num

/-! ## NEH 650 Ch. 11: excavated pond by the prismoidal formula -/

/-- The excavated pond: bottom 100 ft × 40 ft, end slopes 2:1 and 4:1 (`p = 6`), side slopes
2:1 and 2:1 (`q = 4`). -/
def efhArea (z : ℝ) : ℝ := basinArea 100 40 6 4 z

/-- **Top, middle and bottom areas** as printed: 172 × 88 = 15,136 ft², 4 × (136 × 64) =
34,816 ft², 40 × 100 = 4,000 ft². -/
theorem efh_areas :
    efhArea 12 = 172 * 88 ∧ 172 * 88 = (15136 : ℝ) ∧ 4 * efhArea 6 = 4 * (136 * 64) ∧
      4 * (136 * 64) = (34816 : ℝ) ∧ efhArea 0 = 40 * 100 ∧ (40 * 100 : ℝ) = 4000 := by
  simp only [efhArea, basinArea]; norm_num

/-- **The printed sum has a typo**: `A + 4B + C = 53,952` (the value the example then divides
by 6), not the 59,952 printed one line earlier. -/
theorem efh_sum : efhArea 12 + 4 * efhArea 6 + efhArea 0 = 53952 ∧ (53952 : ℝ) ≠ 59952 := by
  simp only [efhArea, basinArea]; norm_num

/-- **Volume**: the prismoidal formula gives `53,952 / 6 × 12 = 107,904 ft³`, which is the exact
volume of the pond by integration (`basin_storage`, `basin_prismoidal`). -/
theorem efh_volume :
    prismoidal (efhArea 0) (efhArea 6) (efhArea 12) 12 = 107904 ∧
      storage efhArea 0 12 = 107904 := by
  have he : efhArea = basinArea 100 40 6 4 := rfl
  rw [he, basin_storage]
  unfold prismoidal basinArea basinVolume
  norm_num

/-- **Cubic yards**: `107,904 / 27 = 3,996.4 yd³`, printed as 3,996 (rounded to 4,000). -/
theorem efh_cuyd : 3996 < (107904 : ℝ) / 27 ∧ (107904 : ℝ) / 27 < 3997 := by
  constructor <;> norm_num

/-- **Average end area would overestimate this pond** by exactly `p q D³ / 6 = 6,912 ft³`
(256 yd³, 6.4 %): `(15,136 + 4,000)/2 × 12 = 114,816 ft³`. -/
theorem efh_avgEndArea :
    avgEndArea (efhArea 0) (efhArea 12) 12 = 114816 ∧
      avgEndArea (efhArea 0) (efhArea 12) 12 - storage efhArea 0 12 = 6912 := by
  have he : efhArea = basinArea 100 40 6 4 := rfl
  rw [he, basin_storage]
  unfold avgEndArea basinArea basinVolume
  norm_num

/-- **Unit conversions printed in the example**: 1 yd³ = 27/43,560 acre-ft ≈ 0.00062, and
1 yd³ = 27 × 1728 / 231 ≈ 202.0 US gallons. -/
theorem efh_units :
    0.000619 < (27 : ℝ) / 43560 ∧ (27 : ℝ) / 43560 < 0.000620 ∧
      201.9 < (27 * 1728 : ℝ) / 231 ∧ (27 * 1728 : ℝ) / 231 < 202.0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- **Storage in acre-feet**: the exact volume is `107,904 / 43,560 = 2.477` acre-ft; the
printed 2.48 comes from the rounded 4,000 yd³ × 0.00062. -/
theorem efh_acft :
    2.47 < (107904 : ℝ) / 43560 ∧ (107904 : ℝ) / 43560 < 2.48 ∧ (4000 : ℝ) * 0.00062 = 2.48 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- **Gallons per acre-foot**: exactly `43,560 × 1728 / 231 = 325,851.4`; the chapter prints
325,857 (p. 650-11.20), about 6 gallons high. -/
theorem gal_per_acft :
    325851 < (43560 * 1728 : ℝ) / 231 ∧ (43560 * 1728 : ℝ) / 231 < 325852 := by
  constructor <;> norm_num

/-! ## NEH 650 Ch. 11: the 0.4 rule -/

/-- **The 0.4 rule example** (p. 650-11.20): 3.2 acres at 12.5 ft depth gives
`0.4 × 12.5 × 3.2 = 16.0` acre-ft, the exact capacity of the power-law pond with `k = 3/2`. -/
theorem efh_rule04 :
    (0.4 : ℝ) * 12.5 * 3.2 = 16 ∧ storage (powerLawArea 3.2 12.5 (3 / 2)) 0 12.5 = 16 := by
  refine ⟨by norm_num, ?_⟩
  rw [storage_powerLaw (by norm_num) (by norm_num)]
  norm_num

end Storage
