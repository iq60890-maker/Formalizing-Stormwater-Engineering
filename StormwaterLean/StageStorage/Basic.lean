/-
Stage–storage — Step 1: storage as the accumulated surface area.

Source: USDA-NRCS, National Engineering Handbook Part 630, Chapter 17, Flood Routing
        (210-VI-NEH, Amend. 69, April 2014), §630.1702(a), p. 17-5: the elevation–storage
        relation is built from the surface area at each elevation, read from a contour map.
        NEH Part 650 (Engineering Field Handbook), Chapter 11, Ponds and Reservoirs
        (210-650-H, 2nd Ed., Feb 2021), §650.1102 E, p. 650-11.20: the quick estimate
        "pond capacity = 0.4 × surface area × maximum depth".

  storage  `V(h) = ∫_{h₀}^{h} A(z) dz`      (the exact relation every method approximates)

The table methods of NEH 630 (average end area), the prismoidal formula and the frustum formula
of later steps are all ways of evaluating this one integral from a few contour areas. This file
proves what holds for every pond: storage adds up layer by layer, grows with stage, has the
surface area as its derivative, and can be inverted (one stage for each storage).

Units: any consistent units, e.g. stage in ft, area in acres, storage in acre-ft (NEH 630
Table 17-1), or ft, ft², ft³.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

namespace Storage

open intervalIntegral MeasureTheory Set

/-! ## Storage between two stages -/

/-- **Storage between two stages.** The volume of water between stage `h₁` and stage `h₂` in a
pond whose water surface area at stage `z` is `A z`: `V = ∫_{h₁}^{h₂} A(z) dz`. With `h₁` the
pond bottom (or the permanent pool), this is the elevation–storage relation of NEH 630
§630.1702(a). -/
noncomputable def storage (A : ℝ → ℝ) (h₁ h₂ : ℝ) : ℝ := ∫ z in h₁..h₂, A z

/-- No depth, no storage: `V(h₀, h₀) = 0`. -/
theorem storage_self (A : ℝ → ℝ) (h : ℝ) : storage A h h = 0 := by
  simp [storage]

/-- **Layers add up.** The storage up to `h₂` is the storage up to `h₁` plus the storage of the
layer between `h₁` and `h₂`. This is why NEH 630 Table 17-1 may accumulate storage increments
(column 6 = running sum of column 5). -/
theorem storage_add {A : ℝ → ℝ} (hA : Continuous A) (h₀ h₁ h₂ : ℝ) :
    storage A h₀ h₁ + storage A h₁ h₂ = storage A h₀ h₂ := by
  unfold storage
  exact integral_add_adjacent_intervals (hA.intervalIntegrable _ _) (hA.intervalIntegrable _ _)

/-- **Accumulation of any number of layers.** For contour stages `e 0, e 1, …, e n`, the sum of
the layer storages equals the storage from `e 0` to `e n` (telescoping). -/
theorem storage_sum {A : ℝ → ℝ} (hA : Continuous A) (e : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, storage A (e i) (e (i + 1)) = storage A (e 0) (e n) := by
  unfold storage
  exact sum_integral_adjacent_intervals (fun k _ => hA.intervalIntegrable _ _)

/-- Storage is never negative when the area is never negative and `h₁ ≤ h₂`. -/
theorem storage_nonneg {A : ℝ → ℝ} {h₁ h₂ : ℝ} (h : h₁ ≤ h₂)
    (hA : ∀ z ∈ Icc h₁ h₂, 0 ≤ A z) : 0 ≤ storage A h₁ h₂ := by
  unfold storage
  exact integral_nonneg h hA

/-- A layer whose area is positive inside it holds a positive volume. -/
theorem storage_pos {A : ℝ → ℝ} (hA : Continuous A) {h₁ h₂ : ℝ} (h : h₁ < h₂)
    (hpos : ∀ z ∈ Ioo h₁ h₂, 0 < A z) : 0 < storage A h₁ h₂ := by
  unfold storage
  exact intervalIntegral_pos_of_pos_on (hA.intervalIntegrable _ _) hpos h

/-! ## Storage grows with stage -/

/-- **Storage is non-decreasing in stage** when the surface area is non-negative. -/
theorem storage_mono {A : ℝ → ℝ} (hA : Continuous A) {h₀ h₁ h₂ : ℝ} (h : h₁ ≤ h₂)
    (hnn : ∀ z ∈ Icc h₁ h₂, 0 ≤ A z) : storage A h₀ h₁ ≤ storage A h₀ h₂ := by
  rw [← storage_add hA h₀ h₁ h₂]
  linarith [storage_nonneg h hnn]

/-- **Storage is strictly increasing in stage** when the surface area is positive: a higher
water level always holds more water. -/
theorem storage_strictMono {A : ℝ → ℝ} (hA : Continuous A) {h₀ h₁ h₂ : ℝ} (h : h₁ < h₂)
    (hpos : ∀ z ∈ Ioo h₁ h₂, 0 < A z) : storage A h₀ h₁ < storage A h₀ h₂ := by
  rw [← storage_add hA h₀ h₁ h₂]
  linarith [storage_pos hA h hpos]

/-- **The derivative of storage is the surface area**, `dV/dh = A(h)` (fundamental theorem of
calculus): one more foot of stage adds about one foot times the current water surface. -/
theorem storage_hasDerivAt {A : ℝ → ℝ} (hA : Continuous A) (h₀ h : ℝ) :
    HasDerivAt (storage A h₀) (A h) h :=
  (hA.integral_hasStrictDerivAt h₀ h).hasDerivAt

/-- Storage is a continuous function of stage (no jumps). -/
theorem storage_continuous {A : ℝ → ℝ} (hA : Continuous A) (h₀ : ℝ) :
    Continuous (storage A h₀) :=
  continuous_iff_continuousAt.2 fun h => (storage_hasDerivAt hA h₀ h).continuousAt

/-! ## Bounds for ponds that widen upward -/

/-- Integral of a constant area over a layer: `∫_{h₁}^{h₂} c dz = (h₂ − h₁) c`. -/
theorem storage_const (c h₁ h₂ : ℝ) : storage (fun _ => c) h₁ h₂ = (h₂ - h₁) * c := by
  simp [storage]

/-- **Lower bound.** In a pond that widens upward (area non-decreasing in stage), a layer holds
at least its bottom area times its depth. -/
theorem bottom_le_storage {A : ℝ → ℝ} (hA : Continuous A) {h₁ h₂ : ℝ} (h : h₁ ≤ h₂)
    (hmono : MonotoneOn A (Icc h₁ h₂)) : (h₂ - h₁) * A h₁ ≤ storage A h₁ h₂ := by
  rw [← storage_const]
  unfold storage
  refine integral_mono_on h (continuous_const.intervalIntegrable _ _) (hA.intervalIntegrable _ _) ?_
  intro z hz
  exact hmono (left_mem_Icc.2 h) hz hz.1

/-- **Upper bound.** In a pond that widens upward, a layer holds at most its top area times its
depth. Together with `bottom_le_storage`, the true storage of every layer lies between the
"bottom-area" and the "top-area" estimates. -/
theorem storage_le_top {A : ℝ → ℝ} (hA : Continuous A) {h₁ h₂ : ℝ} (h : h₁ ≤ h₂)
    (hmono : MonotoneOn A (Icc h₁ h₂)) : storage A h₁ h₂ ≤ (h₂ - h₁) * A h₂ := by
  rw [← storage_const]
  unfold storage
  refine integral_mono_on h (hA.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) ?_
  intro z hz
  exact hmono hz (right_mem_Icc.2 h) hz.2

/-! ## Stage from storage -/

/-- **Stage from storage is well defined.** If the surface area is positive above the bottom
`h₀`, then for every storage `V` between `0` and the storage at the top stage `H` there is
exactly one stage `h` in `[h₀, H]` holding `V`. This is what lets routing read the water level
from the stored volume. -/
theorem stage_of_storage_existsUnique {A : ℝ → ℝ} (hA : Continuous A) {h₀ H V : ℝ}
    (hH : h₀ ≤ H) (hpos : ∀ z ∈ Ioo h₀ H, 0 < A z) (hV : V ∈ Icc 0 (storage A h₀ H)) :
    ∃! h, h ∈ Icc h₀ H ∧ storage A h₀ h = V := by
  have hcont : ContinuousOn (storage A h₀) (Icc h₀ H) := (storage_continuous hA h₀).continuousOn
  have hV' : V ∈ Icc (storage A h₀ h₀) (storage A h₀ H) := by rwa [storage_self]
  obtain ⟨h, hh, hVh⟩ := intermediate_value_Icc hH hcont hV'
  refine ⟨h, ⟨hh, hVh⟩, ?_⟩
  rintro k ⟨hk, hVk⟩
  have hsub : ∀ {a b : ℝ}, a ∈ Icc h₀ H → b ∈ Icc h₀ H → Ioo a b ⊆ Ioo h₀ H :=
    fun ha hb => Ioo_subset_Ioo ha.1 hb.2
  rcases lt_trichotomy k h with hlt | heq | hgt
  · have := storage_strictMono (h₀ := h₀) hA hlt (fun z hz => hpos z (hsub hk hh hz))
    linarith
  · exact heq
  · have := storage_strictMono (h₀ := h₀) hA hgt (fun z hz => hpos z (hsub hh hk hz))
    linarith

/-- Two stages holding the same storage are the same stage (the inverse is single-valued). -/
theorem stage_injective {A : ℝ → ℝ} (hA : Continuous A) {h₀ H h k : ℝ}
    (hpos : ∀ z ∈ Ioo h₀ H, 0 < A z) (hh : h ∈ Icc h₀ H) (hk : k ∈ Icc h₀ H)
    (heq : storage A h₀ h = storage A h₀ k) : h = k := by
  rcases lt_trichotomy h k with hlt | he | hgt
  · have := storage_strictMono (h₀ := h₀) hA hlt
      (fun z hz => hpos z (Ioo_subset_Ioo hh.1 hk.2 hz))
    linarith
  · exact he
  · have := storage_strictMono (h₀ := h₀) hA hgt
      (fun z hz => hpos z (Ioo_subset_Ioo hk.1 hh.2 hz))
    linarith

/-! ## The power-law pond and the NRCS 0.4 rule -/

/-- A **power-law pond**: water surface area `A(z) = A_top · (z/D)^k` at height `z` above the
lowest point, reaching `A_top` at full depth `D`. `k = 1`: area grows linearly with depth;
`k = 2`: cone, pyramid or any shape with uniform side slopes from a point. -/
noncomputable def powerLawArea (Atop D k z : ℝ) : ℝ := Atop * (z / D) ^ k

/-- **Capacity of a power-law pond**: `V = A_top · D / (k + 1)`, by integration. -/
theorem storage_powerLaw {Atop D k : ℝ} (hD : D ≠ 0) (hk : -1 < k) :
    storage (powerLawArea Atop D k) 0 D = Atop * D / (k + 1) := by
  unfold storage powerLawArea
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun x => x ^ k) hD, zero_div, div_self hD,
    integral_rpow (Or.inl hk), Real.one_rpow,
    Real.zero_rpow (by linarith : k + 1 ≠ 0), smul_eq_mul]
  ring

/-- The NRCS rule-of-thumb factor: capacity ÷ (surface area × maximum depth) for a power-law
pond is `1/(k+1)`. -/
theorem powerLaw_factor {Atop D k : ℝ} (hD : D ≠ 0) (hk : -1 < k) :
    storage (powerLawArea Atop D k) 0 D = 1 / (k + 1) * (Atop * D) := by
  rw [storage_powerLaw hD hk]; ring

/-- **The 0.4 rule.** NEH 650 Ch. 11's "capacity = 0.4 × surface area × maximum depth" is
exact precisely for the power-law pond with exponent `k = 3/2`. -/
theorem factor_eq_04_iff {k : ℝ} (hk : -1 < k) : 1 / (k + 1) = 0.4 ↔ k = 3 / 2 := by
  have h : k + 1 ≠ 0 := by linarith
  constructor
  · intro h1; field_simp at h1; linarith
  · rintro rfl; norm_num

/-- A cone or pyramid (`k = 2`) holds one third of surface area × depth. -/
theorem factor_cone : (1 : ℝ) / (2 + 1) = 1 / 3 := by norm_num

/-- The factor `1/(k+1)` falls as the exponent rises: ponds whose area grows faster with depth
(steeper growth from a narrow bottom) hold less for the same surface area and depth. -/
theorem factor_strictAnti {k₁ k₂ : ℝ} (hk₁ : -1 < k₁) (h : k₁ < k₂) :
    1 / (k₂ + 1) < 1 / (k₁ + 1) :=
  one_div_lt_one_div_of_lt (by linarith) (by linarith)

end Storage
