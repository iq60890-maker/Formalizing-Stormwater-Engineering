/-
Routing — validation: three published NRCS routing examples reproduced from the Lean definitions.

Source: USDA-NRCS, National Engineering Handbook Part 630, Chapter 17, Flood Routing
        (210-VI-NEH, Amend. 69, April 2014).
1. Example 17-1, pp. 17-11 to 17-17 (storage-indication routing through a channel reach):
   reach travel time (eq. 17-4) "Tt = 10,000 (234) / (3,600 (800)) = 0.813 h"; Table 17-5
   (working curve, `Δt = 0.5` h); Table 17-7 (summary operations table, 0.0 to 9.0 h).
2. Example 17-2, pp. 17-17 to 17-25 (storage-indication routing through a flood-water
   retarding reservoir): Table 17-11 (two working curves, `Δt = 0.5` and `0.1` day);
   Table 17-12 (operations table, 0.0 to 10.0 days); "The peak outflow is 364 cubic feet per
   second … the peak elevation is 589.9 feet, and the peak storage is 646.4 cubic feet per
   second-days … multiply … by 1.983 to obtain 1,282 acre-feet".
3. Example 17-4, pp. 17-37 to 17-42 (Muskingum-Cunge): `Qpi = 684.18` ft³/s, `T = 44.6` ft,
   `S = 0.00091`, `c = 1.3873 (684.18)/220.9 = 4.297` ft/s, `Δt = 0.1` h, "∆x = 2,735 ft",
   reach length 2,600 ft, "X = −0.254", "K = 605.07 s", "C0 = 3.103", "C1 = 0.028",
   "C2 = 0.355", "C3 = 0.617", "Cg = 0.595", "Dg = 1.508", "Dg(critical) … = 3.93";
   Table 17-18 (inflow and outflow, 10.0 to 13.6 h).

Tables are entered exactly as printed, as rational numbers, so every check below is exact
arithmetic on the printed values. Units as printed: ft³/s, h, days, ft.
-/
import StormwaterLean.Routing.Cunge

namespace Routing

/-- **Linear interpolation in a table** (as the handbook reads its working curves): for an
increasing list of abscissas `xs` and values `ys`, the straight-line value at `x` on the first
segment whose right end is at or beyond `x`. -/
def interp : List ℚ → List ℚ → ℚ → ℚ
  | [], _, _ => 0
  | x₀ :: xs, ys, x =>
    match xs, ys with
    | x₁ :: _, y₀ :: y₁ :: _ =>
      if x ≤ x₁ then y₀ + (x - x₀) / (x₁ - x₀) * (y₁ - y₀) else interp xs ys.tail x
    | _, _ => 0

/-- The `n`-th entry of a table (0 past its end). -/
abbrev tab (l : List ℚ) (n : ℕ) : ℚ := l.getD n 0

/-! ## Example 17-1: storage-indication routing through a channel reach -/

/-- **Reach travel time** (eq. 17-4): `Tt = L A / (3600 Q) = 10000 · 234 / (3600 · 800)
= 0.8125` h, which the handbook prints as 0.813 h. -/
theorem ex171_travel_time : (10000 : ℝ) * 234 / (3600 * 800) = 0.8125 := by norm_num

/-- Table 17-5, column 1: outflow `O₂` (ft³/s). -/
def ex171O : List ℚ :=
  [0, 50, 150, 300, 800, 1500, 3500, 5000, 7000, 10000]

/-- Table 17-5, column 4: `S₂/Δt` (ft³/s), `Δt = 0.5` h. -/
def ex171S : List ℚ :=
  [0, 1436/10, 2739/10, 4939/10, 13014/10, 2600, 66056/10, 9075, 112222/10, 142639/10]

/-- Table 17-5, column 5: the working curve `S₂/Δt + O₂/2` (ft³/s). -/
def ex171P : List ℚ :=
  [0, 1686/10, 3489/10, 6439/10, 17014/10, 3350, 83556/10, 11575, 147222/10, 192639/10]

/-- Table 17-7, column 2: inflow (ft³/s) at 0.0, 0.5, …, 9.0 h. -/
def ex171I : List ℚ :=
  [0, 1250, 2500, 3750, 5000, 4375, 3750, 3125, 2500, 1875, 1250, 625, 0, 0, 0, 0, 0, 0, 0]

/-- Table 17-7, column 3: average inflow (ft³/s). -/
def ex171Avg : List ℚ :=
  [0, 625, 1875, 3125, 4375, 4688, 4063, 3438, 2813, 2188, 1563, 938, 313, 0, 0, 0, 0, 0, 0]

/-- Table 17-7, column 4: `S₂/Δt + O₂/2` (ft³/s). -/
def ex171W : List ℚ :=
  [0, 625, 2210, 4319, 6807, 8614, 9056, 8668, 7835, 6731, 5443, 4045, 2580, 1407, 746, 398, 223, 143, 100]

/-- Table 17-7, column 5: outflow (ft³/s). -/
def ex171Out : List ℚ :=
  [0, 290, 1016, 1887, 2881, 3620, 3827, 3645, 3292, 2851, 2336, 1778, 1173, 661, 348, 175, 80, 42, 30]

/-- Table 17-5 is internally consistent: column 5 is column 4 plus half of column 1. -/
theorem ex171_working_curve : ∀ i < 10, tab ex171P i = tab ex171S i + tab ex171O i / 2 := by
  decide +kernel

/-- **The working curve meets Step 1's conditions.** At the table nodes the carry-over term
`S₂/Δt − O₂/2` starts at 0 and strictly increases, so it is never negative (the handbook's
condition against negative outflow, `recession_nonneg_iff`) and it increases with outflow (the
condition used for peak attenuation, `outflow_le_inflow_peak`). -/
theorem ex171_carry :
    tab ex171S 0 - tab ex171O 0 / 2 = 0 ∧
      ∀ i < 9, tab ex171S i - tab ex171O i / 2 < tab ex171S (i + 1) - tab ex171O (i + 1) / 2 := by
  decide +kernel

/-- Column 3 is the average of consecutive inflows, rounded to a whole number. -/
theorem ex171_avg : ∀ n < 19, 1 ≤ n →
    |tab ex171Avg n - (tab ex171I (n - 1) + tab ex171I n) / 2| ≤ 1 / 2 := by
  decide +kernel

/-- **Column 4 follows eq. 17-3** (`avg inflow + previous column 4 − previous outflow`) exactly
in 14 of the 18 rows. -/
theorem ex171_col4 : ∀ n ∈ [1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17],
    tab ex171W n = tab ex171Avg n + tab ex171W (n - 1) - tab ex171Out (n - 1) := by
  decide +kernel

/-- In the other four rows (3.0, 3.5, 4.0 and 9.0 h) the printed value is off by exactly 1:
e.g. at 3.0 h the handbook prints `4,063 + 8,614 − 3,620 = 9,056`, whose sum is 9,057. -/
theorem ex171_col4_off_by_one : ∀ n ∈ [6, 7, 8, 18],
    |tab ex171W n - (tab ex171Avg n + tab ex171W (n - 1) - tab ex171Out (n - 1))| = 1 := by
  decide +kernel

/-- **Column 5 is read from the working curve**: interpolating the printed column 4 in Table
17-5 gives the printed outflow, rounded, in 16 of the 18 rows. -/
theorem ex171_outflow : ∀ n < 19, n ≠ 6 → n ≠ 7 →
    |interp ex171P ex171O (tab ex171W n) - tab ex171Out n| < 1 / 2 := by
  decide +kernel

/-- In the other two rows the printed outflow is within 1 ft³/s of the interpolated value:
3,826.3 against the printed 3,827 at 3.0 h, and 3,645.6 against the printed 3,645 at 3.5 h. -/
theorem ex171_outflow_two :
    3826.3 < interp ex171P ex171O (tab ex171W 6) ∧ interp ex171P ex171O (tab ex171W 6) < 3826.4 ∧
      3645.5 < interp ex171P ex171O (tab ex171W 7) ∧
      interp ex171P ex171O (tab ex171W 7) < 3645.6 := by
  decide +kernel

/-- **The printed table obeys Step 2's rising rule** (`outflow_rises_iff`): in every interval
the outflow rises exactly when the average outflow is below the average inflow. -/
theorem ex171_rises : ∀ n < 19, 1 ≤ n →
    (tab ex171Out (n - 1) < tab ex171Out n ↔
      tab ex171Out (n - 1) + tab ex171Out n < tab ex171I (n - 1) + tab ex171I n) := by
  decide +kernel

/-- **Attenuation and the peak on the falling limb.** The inflow peaks at 5,000 ft³/s at 2.0 h;
the outflow peaks at 3,827 ft³/s at 3.0 h, lower and later. The inflow drops below the outflow
between 2.5 and 3.0 h, which is where the outflow peak sits (`peak_on_inflow`). -/
theorem ex171_peak :
    (∀ n < 19, tab ex171I n ≤ 5000) ∧ tab ex171I 4 = 5000 ∧
      (∀ n < 19, tab ex171Out n ≤ 3827) ∧ tab ex171Out 6 = 3827 ∧ (3827 : ℚ) < 5000 ∧
      tab ex171Out 5 < tab ex171I 5 ∧ tab ex171I 6 < tab ex171Out 6 := by
  decide +kernel

/-! ## Example 17-2: storage-indication routing through a reservoir -/

/-- Table 17-11, column 1: elevation (ft). -/
def ex172E : List ℚ :=
  [580, 5812/10, 5822/10, 5832/10, 5842/10, 585, 587, 5875/10, 588, 5885/10, 590, 592, 595]

/-- Table 17-11, column 2: discharge (ft³/s). -/
def ex172O : List ℚ :=
  [0, 116/10, 328/10, 603/10, 928/10, 1146/10, 149, 2036/10, 289, 353, 365, 382, 401]

/-- Table 17-11, column 3: storage (ft³/s-days). -/
def ex172St : List ℚ :=
  [0, 645/10, 1183/10, 1721/10, 2259/10, 2689/10, 4238/10, 4625/10, 5012/10, 5399/10, 6561/10, 8635/10, 11745/10]

/-- Table 17-11, column 4: `O₂/2` as printed (ft³/s). -/
def ex172H : List ℚ :=
  [0, 6, 16, 30, 46, 57, 75, 102, 145, 177, 183, 191, 201]

/-- Table 17-11, column 5: `S₂/Δt` for `Δt = 0.5` day (ft³/s). -/
def ex172S5 : List ℚ :=
  [0, 129, 237, 344, 452, 538, 848, 925, 1002, 1080, 1312, 1727, 2349]

/-- Table 17-11, column 6: working curve for `Δt = 0.5` day (ft³/s). -/
def ex172P5 : List ℚ :=
  [0, 135, 253, 374, 498, 595, 922, 1027, 1147, 1256, 1495, 1918, 2549]

/-- Table 17-11, column 7: `S₂/Δt` for `Δt = 0.1` day (ft³/s). -/
def ex172S1 : List ℚ :=
  [0, 645, 1183, 1721, 2259, 2689, 4238, 4625, 5012, 5399, 6561, 8635, 11745]

/-- Table 17-11, column 8: working curve for `Δt = 0.1` day (ft³/s). -/
def ex172P1 : List ℚ :=
  [0, 651, 1200, 1751, 2305, 2746, 4312, 4727, 5157, 5576, 6743, 8826, 11945]

/-- Table 17-12, column 2: inflow (ft³/s). Rows: 0.0, 0.5, …, 4.5 days (rows 0–9); 4.5 days again on the 0.1-day curve (row 10); 4.6, …, 6.0 days (rows 11–25); 6.0 days again on the 0.5-day curve (row 26); 6.5, …, 10.0 days (rows 27–34). -/
def ex172I : List ℚ :=
  [0, 70, 79, 84, 88, 99, 110, 128, 156, 245, 245, 269, 308, 380, 522, 2002, 1049, 577, 393, 312, 267, 217, 200, 184, 174, 164, 164, 138, 118, 106, 94, 88, 82, 75, 67]

/-- Table 17-12, column 3: average inflow (ft³/s); 0 on the two curve-change rows, where none is printed. -/
def ex172Avg : List ℚ :=
  [0, 35, 74, 82, 86, 94, 104, 119, 142, 200, 0, 257, 288, 344, 451, 1262, 1526, 813, 485, 352, 290, 242, 208, 192, 179, 169, 0, 151, 128, 112, 100, 91, 85, 78, 71]

/-- Table 17-12, column 4: `S₂/Δt + O₂/2` (ft³/s). -/
def ex172W : List ℚ :=
  [0, 35, 106, 179, 245, 308, 367, 427, 495, 603, 2784, 2926, 3095, 3317, 3641, 4769, 6085, 6540, 6662, 6650, 6576, 6454, 6300, 6132, 5952, 5764, 1295, 1091, 970, 908, 860, 809, 757, 703, 648]

/-- Table 17-12, column 5: outflow (ft³/s). -/
def ex172Out : List ℚ :=
  [0, 3, 9, 19, 31, 45, 59, 74, 92, 115, 115, 119, 122, 127, 134, 212, 358, 363, 364, 364, 363, 362, 360, 359, 357, 355, 355, 249, 174, 147, 142, 137, 132, 126, 120]

/-- The working curve used in row `n` of Table 17-12: `Δt = 0.1` day in rows 10–25, otherwise
`Δt = 0.5` day. -/
def ex172Curve (n : ℕ) : List ℚ := if 10 ≤ n ∧ n ≤ 25 then ex172P1 else ex172P5

/-- Table 17-11 is consistent to the printed whole numbers: each working curve is its `S₂/Δt`
column plus the `O₂/2` column, within 1 ft³/s (the columns were rounded separately; e.g. at
587.0 ft, `848 + 75 = 923` against the printed 922). -/
theorem ex172_working_curves : ∀ i < 13,
    |tab ex172P5 i - (tab ex172S5 i + tab ex172H i)| ≤ 1 ∧
      |tab ex172P1 i - (tab ex172S1 i + tab ex172H i)| ≤ 1 := by
  decide +kernel

/-- **Both working curves meet Step 1's conditions**: the carry-over term `S₂/Δt − O₂/2` starts
at 0 and strictly increases at the nodes, for `Δt = 0.5` day and for `Δt = 0.1` day. Since
`(S₂/Δt + O₂/2) − O₂ = S₂/Δt − O₂/2`, this is the handbook's observation that "the line of equal
values is well to the left of the working curves". -/
theorem ex172_carry :
    (tab ex172S5 0 - tab ex172H 0 = 0 ∧ ∀ i < 12, tab ex172S5 i - tab ex172H i <
      tab ex172S5 (i + 1) - tab ex172H (i + 1)) ∧
    (tab ex172S1 0 - tab ex172H 0 = 0 ∧ ∀ i < 12, tab ex172S1 i - tab ex172H i <
      tab ex172S1 (i + 1) - tab ex172H (i + 1)) := by
  decide +kernel

/-- Column 3 is the average of consecutive inflows, rounded (every `.5` goes to the even
neighbour, e.g. 74.5 → 74 and 81.5 → 82). -/
theorem ex172_avg : ∀ n < 35, 1 ≤ n → n ≠ 10 → n ≠ 26 →
    |tab ex172Avg n - (tab ex172I (n - 1) + tab ex172I n) / 2| ≤ 1 / 2 := by
  decide +kernel

/-- **Column 4 follows eq. 17-3** exactly in 28 of the 32 routing rows. -/
theorem ex172_col4 : ∀ n ∈ [1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24,
      25, 27, 28, 29, 31, 32, 33, 34],
    tab ex172W n = tab ex172Avg n + tab ex172W (n - 1) - tab ex172Out (n - 1) := by
  decide +kernel

/-- In the other four rows (2.0, 5.1, 5.6 and 8.0 days) the printed value is off by at most 2. -/
theorem ex172_col4_close : ∀ n ∈ [4, 16, 21, 30],
    |tab ex172W n - (tab ex172Avg n + tab ex172W (n - 1) - tab ex172Out (n - 1))| ≤ 2 := by
  decide +kernel

/-- **Column 5 is read from the working curve in use**: interpolating the printed column 4
gives the printed outflow, rounded, in 33 of the 35 rows. -/
theorem ex172_outflow : ∀ n < 35, n ≠ 3 → n ≠ 29 →
    |interp (ex172Curve n) ex172O (tab ex172W n) - tab ex172Out n| < 1 / 2 := by
  decide +kernel

/-- In the other two rows the printed outflow is within 1 ft³/s: the interpolated values are
19.51 at 1.5 days (printed 19) and 147.53 at 7.5 days (printed 147), to two decimals. -/
theorem ex172_outflow_two :
    19.5 < interp (ex172Curve 3) ex172O (tab ex172W 3) ∧
      interp (ex172Curve 3) ex172O (tab ex172W 3) < 19.51 ∧
      147.52 < interp (ex172Curve 29) ex172O (tab ex172W 29) ∧
      interp (ex172Curve 29) ex172O (tab ex172W 29) < 147.53 := by
  decide +kernel

/-- **Changing curves at 4.5 days.** Read with the printed outflow 115, the 0.1-day curve gives
about 2,764; the printed 2,784 is what the unrounded outflow (603 interpolated on the 0.5-day
curve, 115.44) gives. -/
theorem ex172_switch_4_5 :
    |interp ex172O ex172P1 (interp ex172P5 ex172O 603) - 2784| < 1 / 2 ∧
      |interp ex172O ex172P1 115 - 2764| < 1 / 2 := by
  decide +kernel

/-- **Changing curves at 6.0 days**: likewise the printed 1,295 is what the unrounded outflow
(5,764 interpolated on the 0.1-day curve) gives; the printed outflow 355 would give 1,296. -/
theorem ex172_switch_6_0 :
    |interp ex172O ex172P5 (interp ex172P1 ex172O 5764) - 1295| < 1 / 2 ∧
      |interp ex172O ex172P5 355 - 1296| < 1 / 2 := by
  decide +kernel

/-- **The printed table obeys Step 2's rising rule** in every routing interval (the two
curve-change rows repeat a time and are skipped). -/
theorem ex172_rises : ∀ n < 35, 1 ≤ n → n ≠ 10 → n ≠ 26 →
    (tab ex172Out (n - 1) < tab ex172Out n ↔
      tab ex172Out (n - 1) + tab ex172Out n < tab ex172I (n - 1) + tab ex172I n) := by
  decide +kernel

/-- **Attenuation and the peak on the falling limb.** The inflow peaks at 2,002 ft³/s at 5.0
days; the outflow peaks at 364 ft³/s at 5.3 and 5.4 days. The inflow is above 364 at 5.3 days
(393) and below it at 5.4 days (312): the outflow peak sits where the inflow crosses it. -/
theorem ex172_peak :
    (∀ n < 35, tab ex172I n ≤ 2002) ∧ tab ex172I 15 = 2002 ∧
      (∀ n < 35, tab ex172Out n ≤ 364) ∧ tab ex172Out 18 = 364 ∧ tab ex172Out 19 = 364 ∧
      tab ex172Out 18 < tab ex172I 18 ∧ tab ex172I 19 < tab ex172Out 19 := by
  decide +kernel

/-- **Peak storage and elevation**: interpolating the peak outflow 364 in Table 17-11 gives
646.42 ft³/s-days (handbook: 646.4) and 589.875 ft (handbook: 589.9), and
`646.4 × 1.983 = 1281.8` acre-feet (handbook: 1,282). -/
theorem ex172_peak_storage :
    |interp ex172O ex172St 364 - 646.4| < 0.05 ∧ interp ex172O ex172E 364 = 589.875 ∧
      |(646.4 : ℚ) * 1.983 - 1282| < 1 / 2 := by
  decide +kernel

/-! ## Example 17-4: Muskingum-Cunge -/

/-- **Reference celerity** (eqs. 17-25, 17-31): `c = 1.3873 · 684.18 / 220.9` lies between 4.2965
and 4.2975 ft/s, which prints as the handbook's 4.297. -/
theorem ex174_celerity :
    4.2965 < (1.3873 : ℝ) * 684.18 / 220.9 ∧ (1.3873 : ℝ) * 684.18 / 220.9 < 4.2975 := by
  norm_num

/-- **Distance step** (eq. 17-21) with `c = 4.297` ft/s and `Δt = 0.1 · 3600` s: 2,735 ft
(rounded), longer than the 2,600-ft reach, so the reach is one step. -/
theorem ex174_dx :
    |0.5 * ((4.297 : ℝ) * 3600 * 0.1 + 684.18 / (44.6 * 0.00091 * 4.297)) - 2735| < 0.5 := by
  rw [abs_lt]; constructor <;> norm_num

/-- **Weighting factor** (eq. 17-20) with `Δx = 2600` ft: `X` lies between −0.2545 and −0.2535,
the handbook's −0.254; it is negative, as `mcX_nonneg_iff` predicts, because the 2,600-ft step is
shorter than `Q/(T S c)`, about 3,923 ft. -/
theorem ex174_X :
    -0.2545 < mcX 684.18 44.6 0.00091 4.297 2600 ∧ mcX 684.18 44.6 0.00091 4.297 2600 < -0.2535 ∧
      (2600 : ℝ) < 684.18 / (44.6 * 0.00091 * 4.297) := by
  unfold mcX; norm_num

/-- **Storage constant** (eq. 17-22): `K = 2600 / 4.297` lies between 605.07 and 605.08 s. -/
theorem ex174_K : 605.07 < (2600 : ℝ) / 4.297 ∧ (2600 : ℝ) / 4.297 < 605.08 := by norm_num

/-- **Routing coefficients** (eqs. 17-8 to 17-11) from the handbook's `X = −0.254`,
`K = 605.07` s and `Δt = 360` s: each rounds to the printed value (3.103, 0.028, 0.355, 0.617). -/
theorem ex174_coeffs :
    |mC0 360 605.07 (-0.254) - 3.103| < 0.0005 ∧ |mC1 360 605.07 (-0.254) - 0.028| < 0.0005 ∧
      |mC2 360 605.07 (-0.254) - 0.355| < 0.0005 ∧ |mC3 360 605.07 (-0.254) - 0.617| < 0.0005 := by
  unfold mC1 mC2 mC3 mC0
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

/-- The handbook's check `0.028 + 0.355 + 0.617 = 1.00`, and the exact coefficients sum to 1
(`mC_sum`). -/
theorem ex174_sum : (0.028 : ℝ) + 0.355 + 0.617 = 1 ∧
    mC1 360 605.07 (-0.254) + mC2 360 605.07 (-0.254) + mC3 360 605.07 (-0.254) = 1 :=
  ⟨by norm_num, mC_sum (mC0_pos (by norm_num) (by norm_num) (by norm_num)).ne'⟩

/-- **Courant and grid Reynolds numbers** (eqs. 17-33, 17-35): `Cg = 360/605.07` is 0.595
(rounded) and `Dg = 1 − 2(−0.254) = 1.508`. -/
theorem ex174_Cg_Dg :
    |(360 : ℝ) / 605.07 - 0.595| < 0.0005 ∧ (1 : ℝ) - 2 * (-0.254) = 1.508 := by
  refine ⟨?_, by norm_num⟩
  rw [abs_lt]; constructor <;> norm_num

/-- **Within the accuracy limit** (eq. 17-36): `Dg = 1.508` is below `e^(2.3 Cg)` (the handbook
gives 3.93; the bound `eˣ ≥ 1 + x + x²/2` already gives more than 3.3). -/
theorem ex174_within_limit : (1.508 : ℝ) < criticalDg (360 / 605.07) := by
  have h := le_criticalDg_of (Cg := 360 / 605.07) (D := 3.3) (by norm_num) (by norm_num)
  linarith

/-- **All three coefficients are non-negative** (the condition `|1 − Dg| ≤ Cg ≤ 1 + Dg` of
`mc_nonneg_iff` holds: 0.508 ≤ 0.595 ≤ 2.508), so `muskRoute_le` guarantees the outflow never
exceeds the inflow peak. -/
theorem ex174_nonneg :
    0 ≤ mC1 360 605.07 (-0.254) ∧ 0 ≤ mC2 360 605.07 (-0.254) ∧ 0 ≤ mC3 360 605.07 (-0.254) := by
  have h := (mc_nonneg_iff (Δt := 360) (K := 605.07) (D := 1.508) (by norm_num) (by norm_num)
    (by norm_num)).2 ⟨by rw [abs_le]; constructor <;> norm_num, by norm_num⟩
  have hX : ((1 : ℝ) - 1.508) / 2 = -0.254 := by norm_num
  rwa [hX] at h

/-- Table 17-18: inflow (ft³/s) at 10.0, 10.1, …, 13.6 h. -/
def ex174I : List ℚ :=
  [0, 74/100, 113/100, 163/100, 227/100, 306/100, 401/100, 515/100, 648/100, 803/100, 982/100, 1189/100, 1429/100, 1709/100, 2037/100, 2427/100, 2931/100, 3703/100, 507/10, 7668/100, 11972/100, 17904/100, 2542/10, 34467/100, 44298/100, 53383/100, 60492/100, 65285/100, 67815/100, 68418/100, 67205/100, 6453/10, 60862/100, 56241/100, 50994/100, 45953/100, 41694/100]

/-- Table 17-18: outflow (ft³/s) at 10.0, 10.1, …, 13.6 h. -/
def ex174O : List ℚ :=
  [0, 26/100, 58/100, 97/100, 145/100, 204/100, 277/100, 365/100, 47/10, 593/100, 737/100, 904/100, 1099/100, 1325/100, 1588/100, 1899/100, 228/10, 2803/100, 3633/100, 5106/100, 7615/100, 1139/10, 16553/100, 23161/100, 30981/100, 39307/100, 47222/100, 54006/100, 59224/100, 62728/100, 64477/100, 64572/100, 63254/100, 60697/100, 57128/100, 52989/100, 48782/100]

/-- **Table 17-18 follows eq. 17-7** with the printed coefficients `0.028, 0.355, 0.617`: every
one of the 36 computed outflows is within 0.0065 ft³/s of the printed value. -/
theorem ex174_table : ∀ n < 37, 1 ≤ n →
    |28 / 1000 * tab ex174I (n - 1) + 355 / 1000 * tab ex174I n + 617 / 1000 * tab ex174O (n - 1)
      - tab ex174O n| ≤ 65 / 10000 := by
  decide +kernel

/-- In 33 of the 36 rows the agreement is to the printed two decimals (within 0.005). -/
theorem ex174_table_round : ∀ n < 37, 1 ≤ n → n ≠ 12 → n ≠ 14 → n ≠ 15 →
    |28 / 1000 * tab ex174I (n - 1) + 355 / 1000 * tab ex174I n + 617 / 1000 * tab ex174O (n - 1)
      - tab ex174O n| < 5 / 1000 := by
  decide +kernel

/-- **Attenuation and the peak on the falling limb.** The inflow peaks at 684.18 ft³/s at 12.9 h;
the outflow peaks at 645.72 ft³/s at 13.1 h. The inflow falls below the outflow between 13.0 h
(672.05 above 644.77) and 13.1 h (645.30 below 645.72): at the outflow peak the two are within
0.42 ft³/s. -/
theorem ex174_peak :
    (∀ n < 37, tab ex174I n ≤ 684.18) ∧ tab ex174I 29 = 684.18 ∧
      (∀ n < 37, tab ex174O n ≤ 645.72) ∧ tab ex174O 31 = 645.72 ∧
      tab ex174O 30 < tab ex174I 30 ∧ tab ex174I 31 < tab ex174O 31 ∧
      tab ex174O 31 - tab ex174I 31 = 0.42 := by
  decide +kernel

end Routing
