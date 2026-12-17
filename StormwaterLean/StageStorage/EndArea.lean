/-
Stage–storage — Step 2: the average-end-area method and the storage table.

Source: USDA-NRCS, National Engineering Handbook Part 630, Chapter 17, Flood Routing
        (210-VI-NEH, Amend. 69, April 2014), §630.1702(a), Steps 1–6 and Table 17-1, p. 17-5;
        the same procedure in Example 17-2, Table 17-9, p. 17-18. NEH Part 650, Chapter 11
        (Feb 2021), §650.1103 E, p. 650-11.20, recommends it "if a more accurate answer is
        required".

  column 3  average surface area  `(Aᵢ + Aᵢ₊₁) / 2`
  column 4  depth increment       `eᵢ₊₁ − eᵢ`
  column 5  storage increment     `(Aᵢ + Aᵢ₊₁) / 2 · (eᵢ₊₁ − eᵢ)`
  column 6  accumulated storage   `Σ` of column 5

Main results: the method is exact when the area varies linearly with stage between contours
(so the table is the exact storage of the "linearly interpolated" pond); it never
underestimates a layer whose area grows convexly with stage (any pond with straight side
slopes, see Steps 3–4) and never overestimates a concave layer; the accumulated column is
non-decreasing.

Units: any consistent units (NEH 630 Table 17-1: ft, acres, acre-ft).
-/
import StormwaterLean.StageStorage.Basic

namespace Storage

open intervalIntegral MeasureTheory Set

/-! ## One layer -/

/-- **Average-end-area volume** of one layer: the mean of the bottom and top surface areas times
the depth increment, `(A₁ + A₂)/2 · d` (NEH 630 Table 17-1, columns 3–5). -/
noncomputable def avgEndArea (A₁ A₂ d : ℝ) : ℝ := (A₁ + A₂) / 2 * d

/-- The average-end-area volume of a layer with non-negative areas and depth is non-negative. -/
theorem avgEndArea_nonneg {A₁ A₂ d : ℝ} (h₁ : 0 ≤ A₁) (h₂ : 0 ≤ A₂) (hd : 0 ≤ d) :
    0 ≤ avgEndArea A₁ A₂ d := by
  unfold avgEndArea; positivity

/-- The method is symmetric: it does not matter which contour is called "bottom". -/
theorem avgEndArea_comm (A₁ A₂ d : ℝ) : avgEndArea A₁ A₂ d = avgEndArea A₂ A₁ d := by
  unfold avgEndArea; ring

/-- Larger contour areas give a larger layer volume. -/
theorem avgEndArea_mono {A₁ A₂ B₁ B₂ d : ℝ} (h₁ : A₁ ≤ B₁) (h₂ : A₂ ≤ B₂) (hd : 0 ≤ d) :
    avgEndArea A₁ A₂ d ≤ avgEndArea B₁ B₂ d := by
  unfold avgEndArea
  exact mul_le_mul_of_nonneg_right (by linarith) hd

/-- Integral of a linear area: `∫_a^b (α + β z) dz = (b − a)(α + β (a + b)/2)`. -/
theorem integral_linear (α β a b : ℝ) :
    ∫ z in a..b, (α + β * z) = (b - a) * α + β * ((b ^ 2 - a ^ 2) / 2) := by
  have h1 : IntervalIntegrable (fun _ : ℝ => α) volume a b := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun z : ℝ => β * z) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]

/-- **Exact for linear area.** If the surface area varies linearly with stage across a layer,
the average-end-area volume is the exact storage of that layer. -/
theorem avgEndArea_exact_of_linear {A : ℝ → ℝ} {a b α β : ℝ} (hab : a ≤ b)
    (hlin : ∀ z ∈ Icc a b, A z = α + β * z) :
    storage A a b = avgEndArea (A a) (A b) (b - a) := by
  have hcongr : storage A a b = ∫ z in a..b, (α + β * z) := by
    unfold storage
    refine integral_congr fun z hz => ?_
    rw [uIcc_of_le hab] at hz
    exact hlin z hz
  rw [hcongr, integral_linear, hlin a (left_mem_Icc.2 hab), hlin b (right_mem_Icc.2 hab)]
  unfold avgEndArea; ring

/-- The chord of a convex function: on `[a, b]`, a convex area lies below the straight line
joining its end values. -/
theorem convex_le_chord {A : ℝ → ℝ} {a b z : ℝ} (hab : a < b) (hconv : ConvexOn ℝ (Icc a b) A)
    (hz : z ∈ Icc a b) :
    A z ≤ A a + (A b - A a) / (b - a) * (z - a) := by
  have hba : 0 < b - a := by linarith
  have hne : b - a ≠ 0 := hba.ne'
  have hw₁ : 0 ≤ (b - z) / (b - a) := div_nonneg (by linarith [hz.2]) hba.le
  have hw₂ : 0 ≤ (z - a) / (b - a) := div_nonneg (by linarith [hz.1]) hba.le
  have hsum : (b - z) / (b - a) + (z - a) / (b - a) = 1 := by field_simp; ring
  have key := hconv.2 (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hw₁ hw₂ hsum
  have hzeq : ((b - z) / (b - a)) • a + ((z - a) / (b - a)) • b = z := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [hzeq, smul_eq_mul, smul_eq_mul] at key
  calc A z ≤ (b - z) / (b - a) * A a + (z - a) / (b - a) * A b := key
    _ = A a + (A b - A a) / (b - a) * (z - a) := by field_simp; ring

/-- **Never underestimates a convex layer.** If the surface area is a convex function of stage
across a layer (it grows at an increasing rate, as in every pond with straight side slopes), the
average-end-area volume is at least the true storage. -/
theorem storage_le_avgEndArea_of_convex {A : ℝ → ℝ} (hA : Continuous A) {a b : ℝ}
    (hab : a ≤ b) (hconv : ConvexOn ℝ (Icc a b) A) :
    storage A a b ≤ avgEndArea (A a) (A b) (b - a) := by
  rcases hab.lt_or_eq with hlt | heq
  · set β := (A b - A a) / (b - a)
    have hline : ∀ z ∈ Icc a b, (fun z => (A a - β * a) + β * z) z = (A a - β * a) + β * z :=
      fun _ _ => rfl
    have hend₁ : (A a - β * a) + β * a = A a := by ring
    have hend₂ : (A a - β * a) + β * b = A b := by
      simp only [β]; field_simp; ring
    have hexact : storage (fun z => (A a - β * a) + β * z) a b =
        avgEndArea (A a) (A b) (b - a) := by
      rw [avgEndArea_exact_of_linear hab hline]
      show avgEndArea ((A a - β * a) + β * a) ((A a - β * a) + β * b) (b - a) = _
      rw [hend₁, hend₂]
    rw [← hexact]
    unfold storage
    refine integral_mono_on hab (hA.intervalIntegrable _ _)
      ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _) ?_
    intro z hz
    have := convex_le_chord hlt hconv hz
    simp only [β] at this ⊢
    linarith
  · subst heq; simp [storage_self, avgEndArea]

/-- **Never overestimates a concave layer.** If the surface area grows at a decreasing rate
across a layer (concave in stage), the average-end-area volume is at most the true storage. -/
theorem avgEndArea_le_storage_of_concave {A : ℝ → ℝ} (hA : Continuous A) {a b : ℝ}
    (hab : a ≤ b) (hconc : ConcaveOn ℝ (Icc a b) A) :
    avgEndArea (A a) (A b) (b - a) ≤ storage A a b := by
  have h := storage_le_avgEndArea_of_convex hA.neg hab hconc.neg
  have hneg : storage (-A) a b = -storage A a b := by
    unfold storage; simp only [Pi.neg_apply]; exact intervalIntegral.integral_neg
  rw [hneg] at h
  simp only [Pi.neg_apply] at h
  unfold avgEndArea at h ⊢
  linarith

/-! ## The storage table (NEH 630 Table 17-1) -/

/-- **Storage increment** of layer `i` in the table (column 5): average-end-area volume between
contour `i` (stage `e i`, area `a i`) and contour `i + 1`. -/
noncomputable def increment (e a : ℕ → ℝ) (i : ℕ) : ℝ :=
  avgEndArea (a i) (a (i + 1)) (e (i + 1) - e i)

/-- **Accumulated storage** at contour `n` (column 6): the sum of the first `n` increments. -/
noncomputable def accumulated (e a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, increment e a i

/-- The table starts at zero storage at the lowest contour. -/
theorem accumulated_zero (e a : ℕ → ℝ) : accumulated e a 0 = 0 := by
  simp [accumulated]

/-- Each row of column 6 is the previous row plus the increment of column 5 (Step 6). -/
theorem accumulated_succ (e a : ℕ → ℝ) (n : ℕ) :
    accumulated e a (n + 1) = accumulated e a n + increment e a n := by
  simp [accumulated, Finset.sum_range_succ]

/-- With rising contour stages and non-negative areas, every increment is non-negative. -/
theorem increment_nonneg {e a : ℕ → ℝ} (he : Monotone e) (ha : ∀ i, 0 ≤ a i) (i : ℕ) :
    0 ≤ increment e a i :=
  avgEndArea_nonneg (ha i) (ha (i + 1)) (by linarith [he (Nat.le_succ i)])

/-- **The table is non-decreasing**: accumulated storage never falls going up the table. -/
theorem accumulated_mono {e a : ℕ → ℝ} (he : Monotone e) (ha : ∀ i, 0 ≤ a i) :
    Monotone (accumulated e a) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [accumulated_succ]
  linarith [increment_nonneg he ha n]

/-- **The table is the exact storage of the linearly interpolated pond.** If the area varies
linearly with stage between consecutive contours (and matches the contour areas), the
accumulated storage of the table equals the true storage from the lowest contour. -/
theorem accumulated_eq_storage_of_linear {A : ℝ → ℝ} (hA : Continuous A) {e a : ℕ → ℝ}
    (he : Monotone e) (ha : ∀ i, a i = A (e i))
    (hlin : ∀ i, ∃ α β : ℝ, ∀ z ∈ Icc (e i) (e (i + 1)), A z = α + β * z) (n : ℕ) :
    accumulated e a n = storage A (e 0) (e n) := by
  rw [← storage_sum hA e n]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨α, β, h⟩ := hlin i
  rw [increment, ha, ha, avgEndArea_exact_of_linear (he (Nat.le_succ i)) h]

/-- **The table never underestimates a pond with convex area.** If the area is a convex
function of stage between consecutive contours (for example, any pond with straight side
slopes), the accumulated storage of the table is at least the true storage. -/
theorem storage_le_accumulated_of_convex {A : ℝ → ℝ} (hA : Continuous A) {e a : ℕ → ℝ}
    (he : Monotone e) (ha : ∀ i, a i = A (e i))
    (hconv : ∀ i, ConvexOn ℝ (Icc (e i) (e (i + 1))) A) (n : ℕ) :
    storage A (e 0) (e n) ≤ accumulated e a n := by
  rw [← storage_sum hA e n]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [increment, ha, ha]
  exact storage_le_avgEndArea_of_convex hA (he (Nat.le_succ i)) (hconv i)

end Storage
