/-
Stage–storage — Step 3: the prismoidal formula and the basin with sloped sides.

Source: USDA-NRCS, National Engineering Handbook Part 650 (Engineering Field Handbook),
        Chapter 11, Ponds and Reservoirs (210-650-H, 2nd Ed., Feb 2021), §650.1117 C,
        "Estimating the volume of an excavated pond", pp. 650-11.82 to 650-11.83:

  prismoidal formula  `V = (A + 4B + C)/6 · D`
      A = area at the ground surface, B = area at mid-depth, C = area at the bottom,
      D = depth (divided by 27 there to give cubic yards).

Main results: the prismoidal formula is exact for every area that is a polynomial of degree at
most three in stage (Simpson's rule); the excavated rectangular pond with straight side slopes
has quadratic area, so the formula is exact for it and gives a closed form
`V = L W D + (L q + W p) D²/2 + p q D³/3`; the average-end-area method overestimates that pond
by exactly `p q D³ / 6`; and the average-end-area method is the prismoidal formula with the
mid-depth area replaced by the mean of the end areas.

Units: any consistent units (NEH 650 example: ft, ft², ft³).
-/
import StormwaterLean.StageStorage.EndArea

namespace Storage

open intervalIntegral MeasureTheory Set

/-- **Prismoidal formula** (NEH 650 Ch. 11, p. 650-11.83): `V = d/6 · (A₁ + 4 Aₘ + A₂)` from the
bottom area `A₁`, the mid-depth area `Aₘ` and the top area `A₂` of a layer of depth `d`. -/
noncomputable def prismoidal (A₁ Am A₂ d : ℝ) : ℝ := d / 6 * (A₁ + 4 * Am + A₂)

/-- A cubic area law `c₀ + c₁ z + c₂ z² + c₃ z³`. -/
def cubic (c₀ c₁ c₂ c₃ z : ℝ) : ℝ := c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3

/-- The antiderivative of the cubic is `c₀ z + c₁ z²/2 + c₂ z³/3 + c₃ z⁴/4`. -/
theorem cubic_hasDerivAt (c₀ c₁ c₂ c₃ x : ℝ) :
    HasDerivAt (fun z => c₀ * z + c₁ * z ^ 2 / 2 + c₂ * z ^ 3 / 3 + c₃ * z ^ 4 / 4)
      (cubic c₀ c₁ c₂ c₃ x) x := by
  have h := ((((hasDerivAt_id x).const_mul c₀).add
    (((hasDerivAt_pow 2 x).const_mul c₁).div_const 2)).add
    (((hasDerivAt_pow 3 x).const_mul c₂).div_const 3)).add
    (((hasDerivAt_pow 4 x).const_mul c₃).div_const 4)
  convert h using 1
  · funext z; simp only [Pi.add_apply, id]
  · unfold cubic; norm_num; ring

/-- Integral of a cubic area over a layer, by the fundamental theorem of calculus. -/
theorem integral_cubic (c₀ c₁ c₂ c₃ a b : ℝ) :
    storage (cubic c₀ c₁ c₂ c₃) a b =
      (c₀ * b + c₁ * b ^ 2 / 2 + c₂ * b ^ 3 / 3 + c₃ * b ^ 4 / 4) -
        (c₀ * a + c₁ * a ^ 2 / 2 + c₂ * a ^ 3 / 3 + c₃ * a ^ 4 / 4) := by
  unfold storage
  refine integral_eq_sub_of_hasDerivAt (fun x _ => cubic_hasDerivAt c₀ c₁ c₂ c₃ x) ?_
  exact (by unfold cubic; fun_prop : Continuous (cubic c₀ c₁ c₂ c₃)).intervalIntegrable _ _

/-- **The prismoidal formula is exact for cubic areas** (Simpson's rule): for any area that is a
polynomial of degree ≤ 3 in stage, `∫_a^b A = (b − a)/6 · (A(a) + 4 A((a+b)/2) + A(b))`. -/
theorem prismoidal_exact_cubic (c₀ c₁ c₂ c₃ a b : ℝ) :
    storage (cubic c₀ c₁ c₂ c₃) a b =
      prismoidal (cubic c₀ c₁ c₂ c₃ a) (cubic c₀ c₁ c₂ c₃ ((a + b) / 2))
        (cubic c₀ c₁ c₂ c₃ b) (b - a) := by
  rw [integral_cubic]; unfold prismoidal cubic; ring

/-- **Exact for any area that agrees with a cubic on the layer.** -/
theorem prismoidal_exact {A : ℝ → ℝ} {a b c₀ c₁ c₂ c₃ : ℝ} (hab : a ≤ b)
    (hA : ∀ z ∈ Icc a b, A z = cubic c₀ c₁ c₂ c₃ z) :
    storage A a b = prismoidal (A a) (A ((a + b) / 2)) (A b) (b - a) := by
  have hcongr : storage A a b = storage (cubic c₀ c₁ c₂ c₃) a b := by
    unfold storage
    refine integral_congr fun z hz => ?_
    rw [uIcc_of_le hab] at hz
    exact hA z hz
  rw [hcongr, prismoidal_exact_cubic, hA a (left_mem_Icc.2 hab), hA b (right_mem_Icc.2 hab),
    hA _ ⟨by linarith, by linarith⟩]

/-- **Average end area is a prismoidal formula with a guessed middle.** Replacing the measured
mid-depth area by the mean of the end areas turns the prismoidal formula into the
average-end-area formula. -/
theorem prismoidal_mean_mid (A₁ A₂ d : ℝ) :
    prismoidal A₁ ((A₁ + A₂) / 2) A₂ d = avgEndArea A₁ A₂ d := by
  unfold prismoidal avgEndArea; ring

/-- **Average end area minus prismoidal** = `(2/3) d ((A₁ + A₂)/2 − Aₘ)`: the average-end-area
method overestimates exactly when the mid-depth area is below the mean of the end areas. -/
theorem avgEndArea_sub_prismoidal (A₁ Am A₂ d : ℝ) :
    avgEndArea A₁ A₂ d - prismoidal A₁ Am A₂ d = 2 / 3 * d * ((A₁ + A₂) / 2 - Am) := by
  unfold prismoidal avgEndArea; ring

/-- **Error of average end area for quadratic area.** If the area is `c₀ + c₁ z + c₂ z²`, the
average-end-area volume exceeds the true storage by exactly `c₂ (b − a)³ / 6`. -/
theorem avgEndArea_sub_storage_quadratic (c₀ c₁ c₂ a b : ℝ) :
    avgEndArea (cubic c₀ c₁ c₂ 0 a) (cubic c₀ c₁ c₂ 0 b) (b - a) -
      storage (cubic c₀ c₁ c₂ 0) a b = c₂ * (b - a) ^ 3 / 6 := by
  rw [integral_cubic]; unfold avgEndArea cubic; ring

/-! ## The excavated pond with sloped sides (NEH 650 Ch. 11 example) -/

/-- **Water surface area of a rectangular pond with straight side slopes** at depth `z` above
the bottom: bottom length `L`, bottom width `W`; `p` = sum of the two end slopes (horizontal
per vertical) and `q` = sum of the two side slopes, so the surface is
`(L + p z) × (W + q z)`. -/
def basinArea (L W p q z : ℝ) : ℝ := (L + p * z) * (W + q * z)

/-- **Closed-form volume of the sloped rectangular pond** of depth `D`:
`V = L W D + (L q + W p) D²/2 + p q D³/3`. -/
noncomputable def basinVolume (L W p q D : ℝ) : ℝ :=
  L * W * D + (L * q + W * p) * D ^ 2 / 2 + p * q * D ^ 3 / 3

/-- The pond's surface area is a quadratic in depth. -/
theorem basinArea_eq_cubic (L W p q z : ℝ) :
    basinArea L W p q z = cubic (L * W) (L * q + W * p) (p * q) 0 z := by
  unfold basinArea cubic; ring

/-- **Volume of the sloped pond by integration** of its surface area over depth. -/
theorem basin_storage (L W p q D : ℝ) :
    storage (basinArea L W p q) 0 D = basinVolume L W p q D := by
  have : basinArea L W p q = cubic (L * W) (L * q + W * p) (p * q) 0 :=
    funext (basinArea_eq_cubic L W p q)
  rw [this, integral_cubic]; unfold basinVolume; ring

/-- **The NEH 650 prismoidal formula is exact for the sloped pond**: ground-surface, mid-depth
and bottom areas give the true volume, not an approximation. -/
theorem basin_prismoidal (L W p q D : ℝ) :
    prismoidal (basinArea L W p q 0) (basinArea L W p q (D / 2)) (basinArea L W p q D) D =
      basinVolume L W p q D := by
  unfold prismoidal basinArea basinVolume; ring

/-- **Equal side slopes** `Z` on all four sides (`p = q = 2Z`): the familiar trapezoidal-basin
formula `V = L W D + (L + W) Z D² + (4/3) Z² D³`. -/
theorem basinVolume_equal_slopes (L W Z D : ℝ) :
    basinVolume L W (2 * Z) (2 * Z) D = L * W * D + (L + W) * Z * D ^ 2 + 4 / 3 * Z ^ 2 * D ^ 3 := by
  unfold basinVolume; ring

/-- **How much average end area overestimates the sloped pond**: exactly `p q D³ / 6`, from the
bottom and top areas alone. The error grows with the cube of the depth and vanishes only for
vertical walls on at least one pair of sides. -/
theorem basin_avgEndArea_sub (L W p q D : ℝ) :
    avgEndArea (basinArea L W p q 0) (basinArea L W p q D) D - basinVolume L W p q D =
      p * q * D ^ 3 / 6 := by
  unfold avgEndArea basinArea basinVolume; ring

/-- Average end area never underestimates a pond whose side slopes are non-negative. -/
theorem basinVolume_le_avgEndArea {L W p q D : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hD : 0 ≤ D) :
    basinVolume L W p q D ≤ avgEndArea (basinArea L W p q 0) (basinArea L W p q D) D := by
  have := basin_avgEndArea_sub L W p q D
  have : 0 ≤ p * q * D ^ 3 / 6 := by positivity
  linarith

end Storage
