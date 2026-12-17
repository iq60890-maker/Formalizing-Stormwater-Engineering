/-
Weirs and orifices — Step 2: the weir equations, derived by integrating thin orifice strips.

Source: USDA-NRCS, National Engineering Handbook Part 650, Engineering Field Handbook,
        Chapter 3, Hydraulics (210-650-H, 2nd Ed., July 2022), §650.0306 Weir Flow,
        pp. 650-3.46 to 650-3.55:

  eq. 3-25   Q_w = C_w L_w H_w^{3/2}                     basic weir equation
  eq. 3-26   L_e = L_w − 0.1 N H                          end contractions (N = 1 or 2)
  eq. 3-27   Q_w = C_w L_w (H_w + v²/2g)^{3/2}            velocity of approach
  K(3)(ii)   Q = 3.33 H_w^{3/2} (L − 0.2 H_w)             sharp-crested contracted weir
  K(4)(iii)  Q_w = 3.33 L_w H_w^{3/2}                     sharp-crested suppressed weir
  eq. 3-29   Q_w = 3.33 L_w ((H_w + h_v)^{3/2} − h_v^{3/2})  suppressed, velocity of approach
  eq. 3-31   Q_w = 2.52 H_w^{2.47}                        90-degree V-notch
  Fig. 3-47  C_w: broad crested 2.6–3.1, ogee 3.2–4.1, sharp crested 3.2–3.3; 3.1 is the
             coefficient for broad-crested weirs commonly used in soil conservation work (I).

The integrations are the classical derivation: each thin horizontal strip of the overflow at
depth `z` below the water surface is an orifice (Step 1) with velocity `√(2 g z)`. The handbook
states the equations without deriving them.

Main results: integrating the strips gives the 3/2-power law with `C_w = (2/3) C_d √(2g)`; at
g = 32.2 ft/s² the printed 3.33 means `C_d ≈ 0.6224`; the weir equation is zero at zero head,
strictly increasing, and scales as `k^{3/2}`; the contracted-weir formula of K(3)(ii) is eq. 3-26
with N = 2, and it increases with head only up to `H = 3L` (and is zero at `H = 5L`); eq. 3-29 is
the exact strip integral with approach velocity and always lies between eq. 3-25 and eq. 3-27;
the V-notch strip integral gives `(8/15) C_d √(2g) tan(θ/2) H^{5/2}`, and the printed 2.52 means
`C_d ≈ 0.5888` for that form; eq. 3-31's exponent 2.47 gives less flow than `H^{5/2}` exactly when
`H > 1 ft`.

Units: any consistent units for the derivations; ft and ft³/s, g = 32.2 ft/s², for the printed
coefficients.
-/
import StormwaterLean.Outlets.Orifice
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Outlets

open Real Set intervalIntegral MeasureTheory

/-! ## The strip integral -/

/-- **Strip integral**: `∫₀ᴴ √(c z) dz = (2/3) √c H^{3/2}` for `c ≥ 0`. With `c = 2g` this
adds up the Torricelli velocities of all strips of a nappe of depth `H`. -/
theorem integral_sqrt_mul {c : ℝ} (hc : 0 ≤ c) (H : ℝ) :
    ∫ z in (0 : ℝ)..H, √(c * z) = 2 / 3 * √c * H ^ ((3 : ℝ) / 2) := by
  have hf : (fun z : ℝ => √(c * z)) = fun z => √c * z ^ ((1 : ℝ) / 2) := by
    funext z; rw [Real.sqrt_mul hc, Real.sqrt_eq_rpow z]
  rw [hf, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
    Real.zero_rpow (by norm_num)]
  norm_num; ring

/-- Same integral when every strip also carries the approach velocity head `h_v ≥ 0`:
`∫₀ᴴ √(c (z + h_v)) dz = (2/3) √c ((H + h_v)^{3/2} − h_v^{3/2})`. -/
theorem integral_sqrt_mul_add {c H hv : ℝ} (hc : 0 ≤ c) :
    ∫ z in (0 : ℝ)..H, √(c * (z + hv)) =
      2 / 3 * √c * ((H + hv) ^ ((3 : ℝ) / 2) - hv ^ ((3 : ℝ) / 2)) := by
  have hf : (fun z : ℝ => √(c * (z + hv))) = fun z => √c * (z + hv) ^ ((1 : ℝ) / 2) := by
    funext z; rw [Real.sqrt_mul hc, Real.sqrt_eq_rpow (z + hv)]
  rw [hf, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right (fun x => x ^ ((1 : ℝ) / 2)) hv,
    integral_rpow (Or.inl (by norm_num)), zero_add]
  norm_num; ring

/-! ## The rectangular weir -/

/-- **Weir equation** (EFH eq. 3-25): `Q = C_w L H^{3/2}` for weir coefficient `C_w`, crest
length `L` and head `H` above the crest. -/
noncomputable def weirQ (Cw L H : ℝ) : ℝ := Cw * L * H ^ ((3 : ℝ) / 2)

/-- Weir coefficient implied by a strip discharge coefficient `C_d`: `C_w = (2/3) C_d √(2g)`. -/
noncomputable def weirCoeff (Cd g : ℝ) : ℝ := 2 / 3 * Cd * √(2 * g)

/-- **Weir equation by integration**: summing orifice strips `C_d L √(2 g z) dz` from the
water surface (`z = 0`) down to the crest (`z = H`) gives exactly eq. 3-25 with
`C_w = (2/3) C_d √(2g)`. This is where the exponent 3/2 comes from. -/
theorem weir_by_integration {Cd L g : ℝ} (hg : 0 ≤ g) (H : ℝ) :
    ∫ z in (0 : ℝ)..H, Cd * L * √(2 * g * z) = weirQ (weirCoeff Cd g) L H := by
  rw [intervalIntegral.integral_const_mul, integral_sqrt_mul (by positivity) H, weirQ,
    weirCoeff]; ring

/-- No head, no flow over a weir. -/
theorem weirQ_zero (Cw L : ℝ) : weirQ Cw L 0 = 0 := by
  simp [weirQ]

/-- Weir discharge is non-negative. -/
theorem weirQ_nonneg {Cw L H : ℝ} (hC : 0 ≤ Cw) (hL : 0 ≤ L) (hH : 0 ≤ H) :
    0 ≤ weirQ Cw L H := by
  unfold weirQ; positivity

/-- **More head, more flow**: weir discharge is strictly increasing in head for `H ≥ 0`. -/
theorem weirQ_strictMonoOn {Cw L : ℝ} (hC : 0 < Cw) (hL : 0 < L) :
    StrictMonoOn (weirQ Cw L) (Ici 0) := by
  intro x hx y _ hxy
  unfold weirQ
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (mem_Ici.1 hx) hxy (by norm_num))
    (mul_pos hC hL)

/-- Weir discharge is continuous in head for `H ≥ 0`. -/
theorem weirQ_continuousOn (Cw L : ℝ) : ContinuousOn (weirQ Cw L) (Ici 0) := by
  unfold weirQ
  exact continuousOn_const.mul
    (continuousOn_id.rpow_const fun _ _ => Or.inr (by norm_num))

/-- A longer crest passes proportionally more: `Q` is linear in the crest length. -/
theorem weirQ_mul_length (k Cw L H : ℝ) : weirQ Cw (k * L) H = k * weirQ Cw L H := by
  unfold weirQ; ring

/-- **3/2-power scaling**: multiplying the head by `k ≥ 0` multiplies discharge by `k^{3/2}`. -/
theorem weirQ_scale {Cw L H k : ℝ} (hk : 0 ≤ k) (hH : 0 ≤ H) :
    weirQ Cw L (k * H) = k ^ ((3 : ℝ) / 2) * weirQ Cw L H := by
  unfold weirQ; rw [Real.mul_rpow hk hH]; ring

/-- Doubling the head multiplies weir flow by `2√2 ≈ 2.83`. -/
theorem weirQ_two_mul {Cw L H : ℝ} (hH : 0 ≤ H) :
    weirQ Cw L (2 * H) = 2 * √2 * weirQ Cw L H := by
  rw [weirQ_scale (by norm_num) hH]
  congr 1
  rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
    ← Real.sqrt_eq_rpow]

/-! ## The printed coefficients -/

/-- `8.0249 < √64.4 < 8.025`, i.e. `√(2g)` at g = 32.2 ft/s². -/
theorem sqrt_644_bounds : 8.0249 < √(2 * 32.2) ∧ √(2 * 32.2) < 8.025 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- **The 3.33 of the sharp-crested weir** (EFH K(3)(ii), K(4)(iii)): at g = 32.2 ft/s², the
strip derivation gives `C_w = 3.33` exactly when `C_d = 4.995/√64.4`, which lies in
`(0.6224, 0.6225)`. -/
theorem weirCoeff_eq_333_iff {Cd : ℝ} :
    weirCoeff Cd 32.2 = 3.33 ↔ Cd = 4.995 / √(2 * 32.2) := by
  have h := sqrt_644_bounds
  have hs : 0 < √(2 * 32.2) := by linarith
  unfold weirCoeff
  constructor
  · intro h1; field_simp; linarith
  · intro h1; rw [h1]; field_simp; norm_num

/-- The sharp-crested coefficient 3.33 corresponds to a strip discharge coefficient between
0.6224 and 0.6225. -/
theorem Cd_of_333_bounds : 0.6224 < 4.995 / √(2 * 32.2) ∧ 4.995 / √(2 * 32.2) < 0.6225 := by
  obtain ⟨h1, h2⟩ := sqrt_644_bounds
  have hs : 0 < √(2 * 32.2) := by linarith
  constructor
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

/-- The broad-crested coefficient 3.1 used in soil conservation work (EFH I) corresponds to a
strip discharge coefficient `4.65/√64.4` between 0.5794 and 0.5795. -/
theorem Cd_of_31_bounds :
    weirCoeff (4.65 / √(2 * 32.2)) 32.2 = 3.1 ∧
      0.5794 < 4.65 / √(2 * 32.2) ∧ 4.65 / √(2 * 32.2) < 0.5795 := by
  obtain ⟨h1, h2⟩ := sqrt_644_bounds
  have hs : 0 < √(2 * 32.2) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold weirCoeff; field_simp; norm_num
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

/-! ## End contractions -/

/-- **Effective crest length** with `N` end contractions (EFH eq. 3-26): `L_e = L − 0.1 N H`. -/
def effLength (L N H : ℝ) : ℝ := L - 0.1 * N * H

/-- **Contracted sharp-crested weir** (EFH K(3)(ii)): `Q = 3.33 H^{3/2} (L − 0.2 H)`. -/
noncomputable def contractedQ (L H : ℝ) : ℝ := 3.33 * H ^ ((3 : ℝ) / 2) * (L - 0.2 * H)

/-- The contracted-weir formula is eq. 3-25 (with `C_w = 3.33`) applied to the effective length of
eq. 3-26 with two end contractions. -/
theorem contractedQ_eq (L H : ℝ) : contractedQ L H = weirQ 3.33 (effLength L 2 H) H := by
  unfold contractedQ weirQ effLength; ring

/-- Contractions only remove flow: the contracted weir passes less than the same crest without
contractions (`H > 0`). -/
theorem contractedQ_lt_weirQ {L H : ℝ} (hH : 0 < H) : contractedQ L H < weirQ 3.33 L H := by
  unfold contractedQ weirQ
  have : 0 < H ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hH _
  nlinarith

/-- Derivative of the contracted-weir formula in head: `3.33 √H (1.5 L − 0.5 H)` for `H > 0`. -/
theorem contractedQ_hasDerivAt {L H : ℝ} (hH : 0 < H) :
    HasDerivAt (contractedQ L) (3.33 * H ^ ((1 : ℝ) / 2) * (1.5 * L - 0.5 * H)) H := by
  have h1 := (Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 2) (Or.inl hH.ne')).const_mul 3.33
  have h2 := h1.mul ((hasDerivAt_id H).const_mul 0.2 |>.const_sub L)
  have e1 : H ^ ((3 : ℝ) / 2 - 1) = H ^ ((1 : ℝ) / 2) := by norm_num
  have e2 : H ^ ((3 : ℝ) / 2) = H * H ^ ((1 : ℝ) / 2) := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hH, Real.rpow_one]
  have hf : contractedQ L = fun x => 3.33 * x ^ ((3 : ℝ) / 2) * (L - 0.2 * id x) := by
    funext x; rfl
  rw [hf]; convert h2 using 1; rw [e1, e2]; simp; ring

/-- **The contracted formula rises only up to `H = 3L`**: it is strictly increasing in head on
`[0, 3L]`. -/
theorem contractedQ_strictMonoOn (L : ℝ) :
    StrictMonoOn (contractedQ L) (Icc 0 (3 * L)) := by
  have hc : ContinuousOn (contractedQ L) (Icc 0 (3 * L)) := by
    unfold contractedQ
    exact (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr (by norm_num))).mul
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(contractedQ_hasDerivAt hx.1).deriv]
  have : 0 < x ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hx.1 _
  have : 0 < 1.5 * L - 0.5 * x := by linarith [hx.2]
  positivity

/-- **…and falls beyond `H = 3L`**: strictly decreasing in head on `[3L, ∞)`. -/
theorem contractedQ_strictAntiOn {L : ℝ} (hL : 0 < L) :
    StrictAntiOn (contractedQ L) (Ici (3 * L)) := by
  have hc : ContinuousOn (contractedQ L) (Ici (3 * L)) := by
    unfold contractedQ
    exact (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr (by norm_num))).mul
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
  refine strictAntiOn_of_deriv_neg (convex_Ici _) hc fun x hx => ?_
  rw [interior_Ici] at hx
  have hx0 : 0 < x := by linarith [mem_Ioi.1 hx]
  rw [(contractedQ_hasDerivAt hx0).deriv]
  have : 0 < x ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hx0 _
  have : 1.5 * L - 0.5 * x < 0 := by linarith [mem_Ioi.1 hx]
  have : 0 < 3.33 * x ^ ((1 : ℝ) / 2) := by positivity
  nlinarith

/-- The contracted formula is positive exactly for `0 < H < 5L` and zero at `H = 5L`. -/
theorem contractedQ_pos_iff {L H : ℝ} (hH : 0 < H) : 0 < contractedQ L H ↔ H < 5 * L := by
  unfold contractedQ
  have : 0 < 3.33 * H ^ ((3 : ℝ) / 2) := by have := Real.rpow_pos_of_pos hH ((3 : ℝ) / 2); positivity
  constructor
  · intro h; have := (pos_iff_pos_of_mul_pos h).1 this; linarith
  · intro h; exact mul_pos this (by linarith)

/-! ## Velocity of approach -/

/-- **Approach-velocity weir, simple form** (EFH eq. 3-27): `Q = C_w L (H + h_v)^{3/2}`,
with `h_v = v²/2g`. -/
noncomputable def weirQApproach (Cw L H hv : ℝ) : ℝ := Cw * L * (H + hv) ^ ((3 : ℝ) / 2)

/-- **Approach-velocity weir, full form** (EFH eq. 3-29, with general `C_w` in place of 3.33):
`Q = C_w L ((H + h_v)^{3/2} − h_v^{3/2})`. -/
noncomputable def weirQApproachFull (Cw L H hv : ℝ) : ℝ :=
  Cw * L * ((H + hv) ^ ((3 : ℝ) / 2) - hv ^ ((3 : ℝ) / 2))

/-- **Eq. 3-29 by integration**: when every strip carries the approach velocity head, so its
velocity is `√(2g (z + h_v))`, summing the strips gives exactly eq. 3-29. -/
theorem weirApproach_by_integration {Cd L g H hv : ℝ} (hg : 0 ≤ g) :
    ∫ z in (0 : ℝ)..H, Cd * L * √(2 * g * (z + hv)) =
      weirQApproachFull (weirCoeff Cd g) L H hv := by
  rw [intervalIntegral.integral_const_mul, integral_sqrt_mul_add (by positivity),
    weirQApproachFull, weirCoeff]; ring

/-- With still approach water (`h_v = 0`) both approach forms reduce to eq. 3-25. -/
theorem weirQApproach_zero (Cw L H : ℝ) :
    weirQApproach Cw L H 0 = weirQ Cw L H ∧ weirQApproachFull Cw L H 0 = weirQ Cw L H := by
  unfold weirQApproach weirQApproachFull weirQ
  simp [Real.zero_rpow (show ((3 : ℝ) / 2) ≠ 0 by norm_num)]

/-- **Eq. 3-29 lies between eq. 3-25 and eq. 3-27**: accounting for approach velocity always
adds flow, and the simple form 3-27 always adds at least as much as the full form 3-29. -/
theorem weirQ_le_approachFull_le_approach {Cw L H hv : ℝ} (hC : 0 ≤ Cw) (hL : 0 ≤ L)
    (hH : 0 ≤ H) (hv0 : 0 ≤ hv) :
    weirQ Cw L H ≤ weirQApproachFull Cw L H hv ∧
      weirQApproachFull Cw L H hv ≤ weirQApproach Cw L H hv := by
  unfold weirQ weirQApproachFull weirQApproach
  have hCL : 0 ≤ Cw * L := mul_nonneg hC hL
  have hsup := Real.add_rpow_le_rpow_add hH hv0 (p := (3 : ℝ) / 2) (by norm_num)
  have hp : 0 ≤ hv ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hv0 _
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith) hCL
  · exact mul_le_mul_of_nonneg_left (by linarith) hCL

/-! ## V-notch weir -/

/-- **V-notch weir by integration**: a notch of half-angle `θ/2` (`t = tan(θ/2)`) has top
width `2 t (H − z)` at depth `z` below the water surface; summing orifice strips
`C_d · 2 t (H − z) · √(2 g z) dz` gives `(8/15) C_d √(2g) t H^{5/2}`. -/
theorem vnotch_by_integration {Cd t g H : ℝ} (hg : 0 ≤ g) (hH : 0 ≤ H) :
    ∫ z in (0 : ℝ)..H, Cd * (2 * t * (H - z)) * √(2 * g * z) =
      8 / 15 * Cd * √(2 * g) * t * H ^ ((5 : ℝ) / 2) := by
  have hc : (0 : ℝ) ≤ 2 * g := by positivity
  have hEq : EqOn (fun z : ℝ => Cd * (2 * t * (H - z)) * √(2 * g * z))
      (fun z => (2 * Cd * t * √(2 * g)) * (H * z ^ ((1 : ℝ) / 2) - z ^ ((3 : ℝ) / 2)))
      (uIcc 0 H) := by
    intro z hz
    rw [uIcc_of_le hH] at hz
    simp only
    rw [Real.sqrt_mul hc, Real.sqrt_eq_rpow z,
      show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add' hz.1 (by norm_num),
      Real.rpow_one]
    ring
  rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((intervalIntegrable_rpow' (by norm_num)).const_mul H)
      (intervalIntegrable_rpow' (by norm_num)),
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
    integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num),
    Real.zero_rpow (by norm_num)]
  have e : H * H ^ ((3 : ℝ) / 2) = H ^ ((5 : ℝ) / 2) := by
    rw [show ((5 : ℝ) / 2) = 1 + 3 / 2 by norm_num, Real.rpow_add' hH (by norm_num),
      Real.rpow_one]
  norm_num
  rw [show H * (H ^ ((3 : ℝ) / 2) / (3 / 2)) = H ^ ((5 : ℝ) / 2) / (3 / 2) by rw [← e]; ring]
  ring

/-- **Theoretical V-notch equation** `Q = (8/15) C_d √(2g) tan(θ/2) H^{5/2}`, for the notch
angle `θ` and head `H` above the vertex. -/
noncomputable def vnotchQ (Cd θ g H : ℝ) : ℝ :=
  8 / 15 * Cd * √(2 * g) * Real.tan (θ / 2) * H ^ ((5 : ℝ) / 2)

/-- For the 90-degree notch of EFH Fig. 3-57 (sides at 45° from vertical) `tan(θ/2) = 1`. -/
theorem vnotchQ_ninety (Cd g H : ℝ) :
    vnotchQ Cd (π / 2) g H = 8 / 15 * Cd * √(2 * g) * H ^ ((5 : ℝ) / 2) := by
  unfold vnotchQ; rw [show π / 2 / 2 = π / 4 by ring, Real.tan_pi_div_four, mul_one]

/-- **EFH V-notch weir** (eq. 3-31): `Q = 2.52 H^{2.47}` (ft, ft³/s). -/
noncomputable def vnotchEFH (H : ℝ) : ℝ := 2.52 * H ^ (2.47 : ℝ)

/-- The leading 2.52 of eq. 3-31, read as the coefficient of the theoretical `H^{5/2}` law for a
90-degree notch at g = 32.2 ft/s², corresponds to `C_d = 4.725/√64.4`, between 0.5887 and
0.5888. -/
theorem vnotch_Cd_of_252 :
    8 / 15 * (4.725 / √(2 * 32.2)) * √(2 * 32.2) = 2.52 ∧
      0.5887 < 4.725 / √(2 * 32.2) ∧ 4.725 / √(2 * 32.2) < 0.5888 := by
  obtain ⟨h1, h2⟩ := sqrt_644_bounds
  have hs : 0 < √(2 * 32.2) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · field_simp; norm_num
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

/-- **Exponent 2.47 versus 5/2**: eq. 3-31 gives less flow than `2.52 H^{5/2}` exactly when the
head exceeds 1 ft (they agree at 1 ft). -/
theorem vnotchEFH_lt_iff {H : ℝ} (hH : 0 < H) :
    vnotchEFH H < 2.52 * H ^ ((5 : ℝ) / 2) ↔ 1 < H := by
  unfold vnotchEFH
  constructor
  · intro h
    by_contra hle; replace hle := not_lt.1 hle
    have : H ^ ((5 : ℝ) / 2) ≤ H ^ (2.47 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hH hle (by norm_num)
    linarith
  · intro h
    have : H ^ (2.47 : ℝ) < H ^ ((5 : ℝ) / 2) :=
      Real.rpow_lt_rpow_of_exponent_lt h (by norm_num)
    linarith

end Outlets
