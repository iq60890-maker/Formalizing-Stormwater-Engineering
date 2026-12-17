/-
Weirs and orifices — Step 1: the orifice equation from Bernoulli.

Source: USDA-NRCS, National Engineering Handbook Part 650, Engineering Field Handbook,
        Chapter 3, Hydraulics (210-650-H, 2nd Ed., July 2022), §650.0307 Orifice Flow,
        pp. 650-3.56 to 650-3.58:

  D(1) Bernoulli from point 1 (reservoir) to point 2 (vena contracta):
         v₁²/2g + p₁/γ = v₂²/2g + p₂/γ + h₁
  D(2) v₂ = √(2g (p₁/γ − p₂/γ + v₁²/2g − h₁))
  D(3) free discharge (p₂ = 0), large tank (v₁ ≈ 0), p₁/γ = h:   v = √(2g (h − h₁))
  D(4) theoretical velocity                                      v_t = √(2 g h)
  E(1) eq. 3-32   v = C_v √(2 g h)
  E(2)            C_c = a₂ / a
  E(3)            Q = a₂ v₂ = C_c a C_v √(2 g h)
  E(4) eq. 3-33   Q = C_d a √(2 g h),  C_d = C_c C_v
  F(2) a submerged orifice uses the same equation (head = difference of the two water levels).

Main results: Bernoulli forces the velocity formula (the non-negative root is unique); the
orifice equation is the product of the two coefficients; discharge is zero at zero head, strictly
increasing and continuous in head, grows like √h (four times the head gives twice the flow);
the head that passes a given discharge is unique, `h = Q² / (2 g C_d² a²)`; a higher tailwater
on a submerged orifice gives less flow.

Units: any consistent units (EFH: ft, ft², ft³/s, g = 32.2 ft/s²).
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Outlets

open Real Set

/-! ## Bernoulli to Torricelli -/

/-- **EFH 650-3 D(1)–(2)**: if Bernoulli's equation holds between the reservoir (point 1) and
the vena contracta (point 2), and the jet velocity `v₂` is non-negative, then
`v₂ = √(2g (p₁/γ − p₂/γ + v₁²/2g − h₁))`. The `p/γ` terms are pressure heads. -/
theorem bernoulli_velocity {g v₁ v₂ P₁ P₂ h₁ : ℝ} (hg : 0 < g) (hv : 0 ≤ v₂)
    (hB : v₁ ^ 2 / (2 * g) + P₁ = v₂ ^ 2 / (2 * g) + P₂ + h₁) :
    v₂ = √(2 * g * (P₁ - P₂ + v₁ ^ 2 / (2 * g) - h₁)) := by
  have : 2 * g * (P₁ - P₂ + v₁ ^ 2 / (2 * g) - h₁) = v₂ ^ 2 := by
    field_simp; field_simp at hB; linarith
  rw [this, Real.sqrt_sq hv]

/-- **EFH 650-3 D(3)**: free discharge (`p₂ = 0`), a large tank (`v₁ = 0`) and pressure head
`p₁/γ = h` give `v = √(2g (h − h₁))`. -/
theorem velocity_free_discharge {g v h h₁ : ℝ} (hg : 0 < g) (hv : 0 ≤ v)
    (hB : (0 : ℝ) ^ 2 / (2 * g) + h = v ^ 2 / (2 * g) + 0 + h₁) :
    v = √(2 * g * (h - h₁)) := by
  rw [bernoulli_velocity hg hv hB]; congr 1; ring

/-- **Theoretical velocity** of an orifice jet under head `h`: `v_t = √(2 g h)`
(EFH 650-3 D(4), Torricelli's law). -/
noncomputable def theoryVel (g h : ℝ) : ℝ := √(2 * g * h)

/-- **EFH 650-3 D(4)** (Torricelli): with the head measured to the vena contracta (`h₁ = 0`),
Bernoulli gives exactly the theoretical velocity `√(2 g h)`. -/
theorem torricelli {g v h : ℝ} (hg : 0 < g) (hv : 0 ≤ v)
    (hB : (0 : ℝ) ^ 2 / (2 * g) + h = v ^ 2 / (2 * g) + 0 + 0) :
    v = theoryVel g h := by
  rw [velocity_free_discharge hg hv hB, theoryVel, sub_zero]

/-- Conversely, the theoretical velocity satisfies Bernoulli's equation for any head `h ≥ 0`:
its velocity head `v_t²/2g` equals `h`. -/
theorem theoryVel_velocity_head {g h : ℝ} (hg : 0 < g) (hh : 0 ≤ h) :
    theoryVel g h ^ 2 / (2 * g) = h := by
  rw [theoryVel, Real.sq_sqrt (by positivity)]; field_simp

/-! ## The orifice equation -/

/-- **Orifice equation** (EFH eq. 3-33): `Q = C_d a √(2 g h)` for discharge coefficient `C_d`,
orifice area `a` and head `h`. -/
noncomputable def orificeQ (Cd a g h : ℝ) : ℝ := Cd * a * √(2 * g * h)

/-- **EFH 650-3 E(3)–(4)**: discharge = (contracted jet area `C_c a`) × (actual velocity
`C_v √(2gh)`, eq. 3-32), which is eq. 3-33 with `C_d = C_c C_v`. -/
theorem orificeQ_of_coefficients (Cc Cv a g h : ℝ) :
    (Cc * a) * (Cv * theoryVel g h) = orificeQ (Cc * Cv) a g h := by
  rw [orificeQ, theoryVel]; ring

/-- No head, no flow: `Q(0) = 0`. -/
theorem orificeQ_zero (Cd a g : ℝ) : orificeQ Cd a g 0 = 0 := by
  simp [orificeQ]

/-- Orifice discharge is never negative (non-negative coefficient and area). -/
theorem orificeQ_nonneg {Cd a : ℝ} (hCd : 0 ≤ Cd) (ha : 0 ≤ a) (g h : ℝ) :
    0 ≤ orificeQ Cd a g h := by
  unfold orificeQ; positivity

/-- Orifice discharge is positive under any positive head. -/
theorem orificeQ_pos {Cd a g h : ℝ} (hCd : 0 < Cd) (ha : 0 < a) (hg : 0 < g) (hh : 0 < h) :
    0 < orificeQ Cd a g h := by
  unfold orificeQ; have : 0 < √(2 * g * h) := Real.sqrt_pos.2 (by positivity)
  positivity

/-- **More head, more flow**: orifice discharge is strictly increasing in head for `h ≥ 0`. -/
theorem orificeQ_strictMonoOn {Cd a g : ℝ} (hCd : 0 < Cd) (ha : 0 < a) (hg : 0 < g) :
    StrictMonoOn (orificeQ Cd a g) (Ici 0) := by
  intro x hx y _ hxy
  unfold orificeQ
  have : √(2 * g * x) < √(2 * g * y) :=
    Real.sqrt_lt_sqrt (by have := mem_Ici.1 hx; positivity) (by nlinarith)
  exact mul_lt_mul_of_pos_left this (mul_pos hCd ha)

/-- Orifice discharge is continuous in head (no jumps in the rating curve). -/
theorem orificeQ_continuous (Cd a g : ℝ) : Continuous (orificeQ Cd a g) := by
  unfold orificeQ; fun_prop

/-- A larger orifice passes proportionally more: `Q` is linear in the area `a`. -/
theorem orificeQ_mul_area (k Cd a g h : ℝ) :
    orificeQ Cd (k * a) g h = k * orificeQ Cd a g h := by
  unfold orificeQ; ring

/-- **Square-root law**: four times the head gives exactly twice the discharge. -/
theorem orificeQ_four_mul (Cd a g h : ℝ) :
    orificeQ Cd a g (4 * h) = 2 * orificeQ Cd a g h := by
  unfold orificeQ
  have : 2 * g * (4 * h) = 2 ^ 2 * (2 * g * h) := by ring
  rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring

/-- **Scaling**: multiplying the head by `k ≥ 0` multiplies discharge by `√k`. -/
theorem orificeQ_scale {Cd a g h k : ℝ} (hk : 0 ≤ k) :
    orificeQ Cd a g (k * h) = √k * orificeQ Cd a g h := by
  unfold orificeQ
  have : 2 * g * (k * h) = k * (2 * g * h) := by ring
  rw [this, Real.sqrt_mul hk]; ring

/-- Squaring the orifice equation: `Q² = C_d² a² · 2 g h` for `h ≥ 0`. -/
theorem orificeQ_sq {Cd a g h : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) :
    orificeQ Cd a g h ^ 2 = Cd ^ 2 * a ^ 2 * (2 * g * h) := by
  unfold orificeQ; rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two hg) hh)]

/-- **Head for a given discharge**: the head that passes `Q ≥ 0` through the orifice is
`h = Q² / (2 g C_d² a²)`. -/
noncomputable def orificeHead (Cd a g Q : ℝ) : ℝ := Q ^ 2 / (2 * g * Cd ^ 2 * a ^ 2)

/-- The head formula inverts the orifice equation. -/
theorem orificeQ_orificeHead {Cd a g Q : ℝ} (hCd : 0 < Cd) (ha : 0 < a) (hg : 0 < g)
    (hQ : 0 ≤ Q) : orificeQ Cd a g (orificeHead Cd a g Q) = Q := by
  unfold orificeQ orificeHead
  have : 2 * g * (Q ^ 2 / (2 * g * Cd ^ 2 * a ^ 2)) = (Q / (Cd * a)) ^ 2 := by
    field_simp
  rw [this, Real.sqrt_sq (by positivity)]; field_simp

/-- **Unique head**: for each discharge `Q ≥ 0` exactly one head `h ≥ 0` passes it, namely
`orificeHead`. Routing needs this to read stage from outflow. -/
theorem orifice_head_unique {Cd a g Q h : ℝ} (hCd : 0 < Cd) (ha : 0 < a) (hg : 0 < g)
    (hQ : 0 ≤ Q) (hh : 0 ≤ h) (hEq : orificeQ Cd a g h = Q) : h = orificeHead Cd a g Q := by
  have h₀ : 0 ≤ orificeHead Cd a g Q := by unfold orificeHead; positivity
  exact (orificeQ_strictMonoOn hCd ha hg).injOn hh h₀
    (by rw [hEq, orificeQ_orificeHead hCd ha hg hQ])

/-! ## Submerged orifice -/

/-- **Submerged orifice** (EFH 650-3 F(2)): eq. 3-33 with the head equal to the difference
between the upstream and downstream water levels. -/
noncomputable def submergedQ (Cd a g hUp hDown : ℝ) : ℝ := orificeQ Cd a g (hUp - hDown)

/-- A higher tailwater reduces the flow through a submerged orifice (strictly, while the
upstream level is still the higher one). -/
theorem submergedQ_lt_of_tail {Cd a g hUp t₁ t₂ : ℝ} (hCd : 0 < Cd) (ha : 0 < a)
    (hg : 0 < g) (ht : t₁ < t₂) (hle : t₂ ≤ hUp) :
    submergedQ Cd a g hUp t₂ < submergedQ Cd a g hUp t₁ :=
  orificeQ_strictMonoOn hCd ha hg (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith))
    (by linarith)

/-- Equal water levels on both sides: no flow through a submerged orifice. -/
theorem submergedQ_self (Cd a g h : ℝ) : submergedQ Cd a g h h = 0 := by
  rw [submergedQ, sub_self, orificeQ_zero]

end Outlets
