/-
Stage–storage — Step 4: the frustum (conic) method, and how it compares with average end area.

Source: USDA-NRCS, National Engineering Handbook Part 631 (Geology), Subpart X, Sediment
        Deposition (August 2024), §631X.5(B)(6)–(7), p. 35, the "modified prismoidal equation"
        (after SCS Technical Bulletin 524, 1939):

  `V = L/3 · (A_l + √(A_l A_u) + A_u)`
      L = contour interval, A_l, A_u = areas of the lower and upper contours,
      applied progressively from the bottom of the reservoir and summed.

This is the volume of a frustum of a cone or pyramid; stormwater software calls it the "conic"
method. Main results: the formula is exact whenever the linear size of the water surface
(√area) grows linearly with stage, i.e. uniform side slopes with similar contour shapes;
derived from the prismoidal formula of Step 3; average end area minus frustum is
`d (√A₁ − √A₂)² / 6 ≥ 0`, and at most half the frustum volume (the worst case is a layer that
starts from a point); splitting a uniformly sloped layer leaves the frustum total unchanged;
average end area applied to `n` equal layers of such a pond overestimates by
`d (√A₂ − √A₁)² / (6 n²)`, which falls as `1/n²`.

Units: any consistent units (NEH 631: ft, acres, acre-ft).
-/
import StormwaterLean.StageStorage.Prismoidal

namespace Storage

open intervalIntegral MeasureTheory Set

/-- **Frustum (conic) volume** of a layer of depth `d` between contour areas `A₁` and `A₂`:
`V = d/3 · (A₁ + A₂ + √(A₁ A₂))` (NEH 631 Subpart X, "modified prismoidal equation"). -/
noncomputable def frustum (A₁ A₂ d : ℝ) : ℝ := d / 3 * (A₁ + A₂ + Real.sqrt (A₁ * A₂))

/-- The frustum formula written with the square roots of the areas (side-length scale). -/
theorem frustum_sq {s₁ s₂ : ℝ} (h₁ : 0 ≤ s₁) (h₂ : 0 ≤ s₂) (d : ℝ) :
    frustum (s₁ ^ 2) (s₂ ^ 2) d = d / 3 * (s₁ ^ 2 + s₂ ^ 2 + s₁ * s₂) := by
  unfold frustum
  rw [← mul_pow, Real.sqrt_sq (mul_nonneg h₁ h₂)]

/-- Same formula, with `√A₁` and `√A₂` named explicitly. -/
theorem frustum_eq_sqrt {A₁ : ℝ} (h₁ : 0 ≤ A₁) (A₂ d : ℝ) :
    frustum A₁ A₂ d =
      d / 3 * (A₁ + A₂ + Real.sqrt A₁ * Real.sqrt A₂) := by
  unfold frustum; rw [Real.sqrt_mul h₁]

/-- The frustum method is symmetric in the two contours. -/
theorem frustum_comm (A₁ A₂ d : ℝ) : frustum A₁ A₂ d = frustum A₂ A₁ d := by
  unfold frustum; rw [mul_comm A₁ A₂]; ring

/-- **A cone or pyramid**: a layer that starts from a point (`A₁ = 0`) holds `d A₂ / 3`. -/
theorem frustum_cone (A₂ d : ℝ) : frustum 0 A₂ d = d * A₂ / 3 := by
  unfold frustum; simp; ring

/-- The cone formula agrees with Step 1's power-law pond with exponent `k = 2`. -/
theorem frustum_cone_eq_powerLaw {A D : ℝ} (hD : D ≠ 0) :
    frustum 0 A D = storage (powerLawArea A D 2) 0 D := by
  rw [frustum_cone, storage_powerLaw hD (by norm_num)]; ring

/-- Equal end areas give a prism: `frustum A A d = A d`. -/
theorem frustum_self {A : ℝ} (hA : 0 ≤ A) (d : ℝ) : frustum A A d = A * d := by
  unfold frustum; rw [Real.sqrt_mul_self hA]; ring

/-- The frustum volume of a layer with non-negative areas and depth is non-negative. -/
theorem frustum_nonneg {A₁ A₂ d : ℝ} (h₁ : 0 ≤ A₁) (h₂ : 0 ≤ A₂) (hd : 0 ≤ d) :
    0 ≤ frustum A₁ A₂ d := by
  unfold frustum; positivity

/-- **Bracketed by the end areas**: with `A₁ ≤ A₂`, the frustum volume lies between the
bottom-area and the top-area estimates `d A₁` and `d A₂`. -/
theorem frustum_between {A₁ A₂ d : ℝ} (h₁ : 0 ≤ A₁) (h12 : A₁ ≤ A₂) (hd : 0 ≤ d) :
    d * A₁ ≤ frustum A₁ A₂ d ∧ frustum A₁ A₂ d ≤ d * A₂ := by
  have h₂ : 0 ≤ A₂ := h₁.trans h12
  rw [frustum_eq_sqrt h₁]
  have hs : Real.sqrt A₁ ≤ Real.sqrt A₂ := Real.sqrt_le_sqrt h12
  have hs₁ := Real.sqrt_nonneg A₁
  have e₁ := Real.sq_sqrt h₁
  have e₂ := Real.sq_sqrt h₂
  constructor
  · have : A₁ ≤ Real.sqrt A₁ * Real.sqrt A₂ := by nlinarith
    nlinarith
  · have : Real.sqrt A₁ * Real.sqrt A₂ ≤ A₂ := by nlinarith
    nlinarith

/-- **Frustum as a prismoidal formula**: the frustum is the prismoidal formula with mid-depth
area `((√A₁ + √A₂)/2)²`, the area halfway up a uniformly sloped layer. -/
theorem frustum_eq_prismoidal {A₁ A₂ : ℝ} (h₁ : 0 ≤ A₁) (h₂ : 0 ≤ A₂) (d : ℝ) :
    frustum A₁ A₂ d =
      prismoidal A₁ (((Real.sqrt A₁ + Real.sqrt A₂) / 2) ^ 2) A₂ d := by
  rw [frustum_eq_sqrt h₁]
  unfold prismoidal
  have e₁ := Real.sq_sqrt h₁
  have e₂ := Real.sq_sqrt h₂
  linear_combination (-d / 6) * e₁ + (-d / 6) * e₂

/-- **Exact for uniform side slopes.** If the square root of the area (the linear size of the
water surface) varies linearly with stage, `A z = (m + k z)²`, with a non-negative size at both
contours, the frustum formula gives the exact storage of the layer. Derived from the
prismoidal formula (Step 3), since such an area is quadratic in stage. -/
theorem frustum_exact {A : ℝ → ℝ} {m k x y : ℝ} (hA : ∀ z, A z = (m + k * z) ^ 2) (hxy : x ≤ y)
    (hx : 0 ≤ m + k * x) (hy : 0 ≤ m + k * y) :
    storage A x y = frustum (A x) (A y) (y - x) := by
  have hcub : ∀ z ∈ Icc x y, A z = cubic (m ^ 2) (2 * m * k) (k ^ 2) 0 z := by
    intro z _; rw [hA]; unfold cubic; ring
  rw [prismoidal_exact hxy hcub, hA x, hA y, frustum_sq hx hy, hA]
  unfold prismoidal; ring

/-! ## Frustum versus average end area -/

/-- **The size of the average-end-area error.** For any two contour areas,
`avgEndArea − frustum = d (√A₁ − √A₂)² / 6`. -/
theorem avgEndArea_sub_frustum {A₁ A₂ : ℝ} (h₁ : 0 ≤ A₁) (h₂ : 0 ≤ A₂) (d : ℝ) :
    avgEndArea A₁ A₂ d - frustum A₁ A₂ d = d * (Real.sqrt A₁ - Real.sqrt A₂) ^ 2 / 6 := by
  rw [frustum_eq_sqrt h₁]
  unfold avgEndArea
  have e₁ := Real.sq_sqrt h₁
  have e₂ := Real.sq_sqrt h₂
  linear_combination (-d / 6) * e₁ + (-d / 6) * e₂

/-- **Average end area is never below the frustum** (for a layer of non-negative depth). -/
theorem frustum_le_avgEndArea {A₁ A₂ d : ℝ} (h₁ : 0 ≤ A₁) (h₂ : 0 ≤ A₂) (hd : 0 ≤ d) :
    frustum A₁ A₂ d ≤ avgEndArea A₁ A₂ d := by
  have := avgEndArea_sub_frustum h₁ h₂ d
  have : 0 ≤ d * (Real.sqrt A₁ - Real.sqrt A₂) ^ 2 / 6 := by positivity
  linarith

/-- **The two methods agree only for a prism**: for a layer of positive depth, average end
area equals the frustum exactly when the two contour areas are equal. -/
theorem frustum_eq_avgEndArea_iff {A₁ A₂ d : ℝ} (h₁ : 0 ≤ A₁) (h₂ : 0 ≤ A₂) (hd : 0 < d) :
    frustum A₁ A₂ d = avgEndArea A₁ A₂ d ↔ A₁ = A₂ := by
  have key := avgEndArea_sub_frustum h₁ h₂ d
  constructor
  · intro h
    have h0 : d * (Real.sqrt A₁ - Real.sqrt A₂) ^ 2 / 6 = 0 := by linarith
    have : (Real.sqrt A₁ - Real.sqrt A₂) ^ 2 = 0 := by
      rcases mul_eq_zero.1 (div_eq_zero_iff.1 h0 |>.resolve_right (by norm_num)) with h | h
      · exact absurd h hd.ne'
      · exact h
    have hs : Real.sqrt A₁ = Real.sqrt A₂ := by nlinarith [sq_nonneg (Real.sqrt A₁ - Real.sqrt A₂)]
    rw [← Real.sq_sqrt h₁, ← Real.sq_sqrt h₂, hs]
  · rintro rfl
    rw [frustum_self h₁, avgEndArea]; ring

/-- **At most 50 % too high.** Average end area never exceeds 3/2 of the frustum volume
(for a non-negative lower area `A₁`, any `A₂` and non-negative depth). -/
theorem avgEndArea_le_three_halves_frustum {A₁ A₂ d : ℝ} (h₁ : 0 ≤ A₁) (hd : 0 ≤ d) : avgEndArea A₁ A₂ d ≤ 3 / 2 * frustum A₁ A₂ d := by
  rw [frustum_eq_sqrt h₁]
  unfold avgEndArea
  have : 0 ≤ d * (Real.sqrt A₁ * Real.sqrt A₂) := by positivity
  nlinarith

/-- **The 50 % is reached for a cone**: a layer starting from a point (`A₁ = 0`) is
overestimated by average end area by exactly half of its true (cone) volume. -/
theorem avgEndArea_cone (A₂ d : ℝ) : avgEndArea 0 A₂ d = 3 / 2 * frustum 0 A₂ d := by
  rw [frustum_cone]; unfold avgEndArea; ring

/-- **Frustum = 2/3 average end area + 1/3 geometric-mean estimate.** -/
theorem frustum_eq_weighted (A₁ A₂ d : ℝ) :
    frustum A₁ A₂ d = 2 / 3 * avgEndArea A₁ A₂ d + 1 / 3 * (d * Real.sqrt (A₁ * A₂)) := by
  unfold frustum avgEndArea; ring

/-! ## Adding contours -/

/-- **Splitting a uniformly sloped layer does not change the frustum total.** If the side
length grows linearly from `s₁` to `s₂`, adding an intermediate contour at fraction `t` of the
depth (side length `s₁ + t (s₂ − s₁)`) gives two frustums that add up to the original one. -/
theorem frustum_split {s₁ s₂ t d : ℝ} (h₁ : 0 ≤ s₁) (h₂ : 0 ≤ s₂) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    frustum (s₁ ^ 2) ((s₁ + t * (s₂ - s₁)) ^ 2) (t * d) +
        frustum ((s₁ + t * (s₂ - s₁)) ^ 2) (s₂ ^ 2) ((1 - t) * d) =
      frustum (s₁ ^ 2) (s₂ ^ 2) d := by
  have hm : 0 ≤ s₁ + t * (s₂ - s₁) := by nlinarith
  rw [frustum_sq h₁ hm, frustum_sq hm h₂, frustum_sq h₁ h₂]
  ring

/-- Area of a **uniformly sloped layer** of depth `d`: the side length `√A` grows linearly from
`s₁` at the bottom (`z = 0`) to `s₂` at the top (`z = d`). -/
noncomputable def slopedArea (s₁ s₂ d z : ℝ) : ℝ := (s₁ + (s₂ - s₁) / d * z) ^ 2

/-- Stage of contour `i` when a layer of depth `d` is cut into `n` equal layers. -/
noncomputable def layerStage (d : ℝ) (n i : ℕ) : ℝ := d * i / n

/-- The side length of a uniformly sloped layer is non-negative throughout the layer. -/
theorem slopedSide_nonneg {s₁ s₂ d z : ℝ} (h₁ : 0 ≤ s₁) (h₂ : 0 ≤ s₂) (hd : 0 < d)
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ d) : 0 ≤ s₁ + (s₂ - s₁) / d * z := by
  have e : s₁ + (s₂ - s₁) / d * z = s₁ * (1 - z / d) + s₂ * (z / d) := by
    field_simp; ring
  rw [e]
  have : z / d ≤ 1 := (div_le_one hd).2 hz₁
  have : 0 ≤ z / d := div_nonneg hz₀ hd.le
  nlinarith

/-- Side length at contour `i` of `n` equal layers: `s₁ + (s₂ − s₁) i / n`. -/
theorem slopedSide_layer (s₁ s₂ : ℝ) {d : ℝ} (hd : d ≠ 0) (n i : ℕ) :
    s₁ + (s₂ - s₁) / d * layerStage d n i = s₁ + (s₂ - s₁) * i / n := by
  unfold layerStage; field_simp

/-- **Average end area converges like `1/n²`.** Cut a uniformly sloped layer of depth `d` into
`n` equal layers and build the NEH 630 table from the `n + 1` contour areas. The table's total
exceeds the true storage by exactly `d (s₂ − s₁)² / (6 n²)`: doubling the number of contours
cuts the error to a quarter. -/
theorem avgEndArea_layers_error {s₁ s₂ d : ℝ} (h₁ : 0 ≤ s₁) (h₂ : 0 ≤ s₂) (hd : 0 < d)
    {n : ℕ} (hn : 0 < n) :
    accumulated (layerStage d n) (fun i => slopedArea s₁ s₂ d (layerStage d n i)) n -
        storage (slopedArea s₁ s₂ d) 0 d =
      d * (s₂ - s₁) ^ 2 / (6 * n ^ 2) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hstage0 : layerStage d n 0 = 0 := by simp [layerStage]
  have hstageN : layerStage d n n = d := by unfold layerStage; field_simp
  have hcont : Continuous (slopedArea s₁ s₂ d) := by unfold slopedArea; fun_prop
  -- the stages are inside `[0, d]` and increase
  have hin : ∀ i, i ≤ n → 0 ≤ layerStage d n i ∧ layerStage d n i ≤ d := by
    intro i hi
    unfold layerStage
    have hi' : (i : ℝ) ≤ n := Nat.cast_le.2 hi
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hnpos]; nlinarith
  have hstep : ∀ i, layerStage d n (i + 1) - layerStage d n i = d / n := by
    intro i; unfold layerStage; push_cast; field_simp; ring
  -- each layer: average end area minus the true (frustum) volume
  have hlayer : ∀ i ∈ Finset.range n,
      increment (layerStage d n) (fun i => slopedArea s₁ s₂ d (layerStage d n i)) i -
        storage (slopedArea s₁ s₂ d) (layerStage d n i) (layerStage d n (i + 1)) =
      d * (s₂ - s₁) ^ 2 / (6 * n ^ 3) := by
    intro i hi
    have hi1 : i + 1 ≤ n := Finset.mem_range.1 hi
    obtain ⟨a₀, a₁⟩ := hin i (by omega)
    obtain ⟨b₀, b₁⟩ := hin (i + 1) hi1
    have hx := slopedSide_nonneg h₁ h₂ hd a₀ a₁
    have hy := slopedSide_nonneg h₁ h₂ hd b₀ b₁
    have hle : layerStage d n i ≤ layerStage d n (i + 1) := by linarith [hstep i, div_pos hd hnpos]
    have hA₁ : 0 ≤ slopedArea s₁ s₂ d (layerStage d n i) := by unfold slopedArea; positivity
    have hA₂ : 0 ≤ slopedArea s₁ s₂ d (layerStage d n (i + 1)) := by
      unfold slopedArea; positivity
    rw [frustum_exact (A := slopedArea s₁ s₂ d) (m := s₁) (k := (s₂ - s₁) / d) (fun z => rfl)
      hle hx hy, increment, avgEndArea_sub_frustum hA₁ hA₂, hstep i]
    unfold slopedArea
    rw [Real.sqrt_sq hx, Real.sqrt_sq hy, slopedSide_layer s₁ s₂ hd.ne' n i,
      slopedSide_layer s₁ s₂ hd.ne' n (i + 1)]
    push_cast
    field_simp
    ring
  have htot : storage (slopedArea s₁ s₂ d) 0 d =
      ∑ i ∈ Finset.range n,
        storage (slopedArea s₁ s₂ d) (layerStage d n i) (layerStage d n (i + 1)) := by
    rw [storage_sum hcont, hstage0, hstageN]
  rw [htot, accumulated, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hlayer,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

end Storage
