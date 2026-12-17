/-
Time of concentration — Step 2b: derivation of the kinematic-wave time of equilibrium for
sheet flow on a plane with Manning friction, the physical basis of TR-55 Eq. 3-3.

Source: TR-55 (1986) Chapter 3 ("Manning's kinematic solution", Overton and Meadows 1976);
        NEH Part 630 Chapter 15; the kinematic wave model of overland flow
        (Henderson 1966, Open Channel Flow, §11.2; Woolhiser and Liggett 1967).

Physical assumptions, each a hypothesis or definition below:
1. A plane of unit width, length `L`, slope `s`, roughness `n`, under a constant rainfall
   excess intensity `i` (flow per unit area).
2. Manning friction (kinematic wave): discharge per unit width `q = α y^(5/3)`, with
   `α = 1.49 √s / n` in US units.
3. At equilibrium, continuity gives `q(x) = i x` at distance `x` from the top.
4. Disturbances travel at the kinematic celerity `c = dq/dy`.

Result: the time for a disturbance to travel from the top to the outlet,
`tₑ = ∫₀ᴸ dx / c(x) = (L/α)^0.6 / i^0.4 = (n L / (1.49 √s))^0.6 / i^0.4`.
Roughness and slope enter only through `n/√s`, exactly as in TR-55 Eq. 3-3
(`sheetTt_eq_manning_ratio`). TR-55 then replaces `i` by a 2-year rainfall relation fitted by
Overton and Meadows; that empirical step changes the exponent of `nL` from 0.6 to 0.8 and is
not a derivation, so it is not formalized.
-/
import StormwaterLean.TimeOfConcentration.SheetFlow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace Tc

open Real

/-- Equilibrium flow depth at distance `x` from the top of the plane:
`y(x) = (i x / α)^(3/5)`, the solution of `α y^(5/3) = i x`. -/
noncomputable def kwDepth (α i x : ℝ) : ℝ := (i * x / α) ^ ((3 : ℝ) / 5)

/-- **Continuity + Manning.** The equilibrium depth carries exactly the rain falling upslope:
`α y(x)^(5/3) = i x`. -/
theorem kwDepth_discharge {α i x : ℝ} (hα : 0 < α) (hi : 0 ≤ i) (hx : 0 ≤ x) :
    α * kwDepth α i x ^ ((5 : ℝ) / 3) = i * x := by
  unfold kwDepth
  rw [← Real.rpow_mul (by positivity)]
  norm_num
  field_simp

/-- Kinematic wave celerity for Manning flow, `c = dq/dy = (5/3) α y^(2/3)`. -/
noncomputable def kwCelerity (α y : ℝ) : ℝ := 5 / 3 * α * y ^ ((2 : ℝ) / 3)

/-- The celerity is the derivative of Manning's discharge `q = α y^(5/3)` with respect to depth. -/
theorem hasDerivAt_manning_discharge {α y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => α * y ^ ((5 : ℝ) / 3)) (kwCelerity α y) y := by
  have h := (Real.hasDerivAt_rpow_const (p := (5 : ℝ) / 3) (Or.inl hy.ne')).const_mul α
  convert h using 1
  unfold kwCelerity
  norm_num
  ring

/-- Celerity along the equilibrium profile: `c(x) = (5/3) α^(3/5) i^(2/5) x^(2/5)`. -/
theorem kwCelerity_kwDepth {α i x : ℝ} (hα : 0 < α) (hi : 0 ≤ i) (hx : 0 ≤ x) :
    kwCelerity α (kwDepth α i x) =
      5 / 3 * α ^ ((3 : ℝ) / 5) * i ^ ((2 : ℝ) / 5) * x ^ ((2 : ℝ) / 5) := by
  unfold kwCelerity kwDepth
  rw [← Real.rpow_mul (by positivity), Real.div_rpow (by positivity) hα.le,
    Real.mul_rpow hi hx]
  norm_num
  have : 0 < α ^ ((2 : ℝ) / 5) := by positivity
  have h35 : α ^ ((3 : ℝ) / 5) = α / α ^ ((2 : ℝ) / 5) := by
    rw [eq_div_iff this.ne', ← Real.rpow_add hα]; norm_num
  rw [h35]
  field_simp

/-- Travel time of a disturbance from the top to the outlet, `tₑ = ∫₀ᴸ dx / c(x)`. -/
noncomputable def kwTravelTime (α i L : ℝ) : ℝ := ∫ x in (0 : ℝ)..L, 1 / kwCelerity α (kwDepth α i x)

/-- **Kinematic time of equilibrium (derivation).** Integrating `1/c` along the plane gives
`tₑ = (L/α)^(3/5) / i^(2/5)`. -/
theorem kwTravelTime_eq {α i L : ℝ} (hα : 0 < α) (hi : 0 < i) (hL : 0 ≤ L) :
    kwTravelTime α i L = (L / α) ^ ((3 : ℝ) / 5) / i ^ ((2 : ℝ) / 5) := by
  unfold kwTravelTime
  set C : ℝ := (5 / 3 * α ^ ((3 : ℝ) / 5) * i ^ ((2 : ℝ) / 5))⁻¹ with hC
  have hcongr : Set.EqOn (fun x => 1 / kwCelerity α (kwDepth α i x))
      (fun x => C * x ^ (-((2 : ℝ) / 5))) (Set.uIcc 0 L) := by
    intro x hx
    rw [Set.uIcc_of_le hL] at hx
    simp only
    rw [kwCelerity_kwDepth hα hi.le hx.1, Real.rpow_neg hx.1, hC, one_div, mul_inv]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num))]
  rw [Real.zero_rpow (by norm_num)]
  norm_num
  rw [hC, Real.div_rpow hL hα.le]
  have : 0 < α ^ ((3 : ℝ) / 5) := by positivity
  have : 0 < i ^ ((2 : ℝ) / 5) := by positivity
  field_simp

/-- Kinematic time of equilibrium in TR-55 units (Manning constant 1.49, `α = 1.49 √s / n`):
`tₑ = (n L / (1.49 √s))^0.6 / i^0.4`, in seconds when `L` is in ft and `i` in ft/s. -/
noncomputable def kwTe (n L s i : ℝ) : ℝ := kwTravelTime (1.49 * √s / n) i L

/-- **Closed form.** `tₑ = (n L / (1.49 √s))^(3/5) / i^(2/5)`: roughness and slope enter only
through `n / √s`, the same combination as TR-55 Eq. 3-3. -/
theorem kwTe_eq {n L s i : ℝ} (hn : 0 < n) (hL : 0 ≤ L) (hs : 0 < s) (hi : 0 < i) :
    kwTe n L s i = (n * L / (1.49 * √s)) ^ ((3 : ℝ) / 5) / i ^ ((2 : ℝ) / 5) := by
  have : 0 < √s := Real.sqrt_pos.mpr hs
  unfold kwTe
  rw [kwTravelTime_eq (by positivity) hi hL, div_div_eq_mul_div, mul_comm L n]

/-- **Rougher is slower (kinematic).** The kinematic equilibrium time strictly increases
with `n`, as in TR-55 Eq. 3-3. -/
theorem kwTe_strictMono_n {n₁ n₂ L s i : ℝ} (hn : 0 < n₁) (h : n₁ < n₂) (hL : 0 < L)
    (hs : 0 < s) (hi : 0 < i) : kwTe n₁ L s i < kwTe n₂ L s i := by
  have : 0 < √s := Real.sqrt_pos.mpr hs
  rw [kwTe_eq hn hL.le hs hi, kwTe_eq (hn.trans h) hL.le hs hi]
  gcongr

/-- **Steeper is faster (kinematic).** The kinematic equilibrium time strictly decreases with
slope, as in TR-55 Eq. 3-3. -/
theorem kwTe_strictAnti_s {n L s₁ s₂ i : ℝ} (hn : 0 < n) (hL : 0 < L) (hs : 0 < s₁)
    (h : s₁ < s₂) (hi : 0 < i) : kwTe n L s₂ i < kwTe n L s₁ i := by
  have : 0 < √s₁ := Real.sqrt_pos.mpr hs
  have : √s₁ < √s₂ := Real.sqrt_lt_sqrt hs.le h
  rw [kwTe_eq hn hL.le hs hi, kwTe_eq hn hL.le (hs.trans h) hi]
  gcongr

/-- **Kinematic length exponent is 0.6.** Multiplying the length by `k ≥ 0` multiplies the
kinematic time by `k^0.6`, compared with `k^0.8` in TR-55 Eq. 3-3 (`sheetTt_scale_L`). -/
theorem kwTe_scale_L {n L s i k : ℝ} (hk : 0 ≤ k) (hn : 0 < n) (hL : 0 ≤ L) (hs : 0 < s)
    (hi : 0 < i) : kwTe n (k * L) s i = k ^ ((3 : ℝ) / 5) * kwTe n L s i := by
  have : 0 < √s := Real.sqrt_pos.mpr hs
  rw [kwTe_eq hn (mul_nonneg hk hL) hs hi, kwTe_eq hn hL hs hi,
    show n * (k * L) / (1.49 * √s) = k * (n * L / (1.49 * √s)) by ring,
    Real.mul_rpow hk (by positivity)]
  ring

end Tc
