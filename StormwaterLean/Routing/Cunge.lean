/-
Routing — Step 4: the Muskingum-Cunge method (wave celerity, the weighting factor X from equal
diffusivities, the Courant and grid Reynolds numbers, and the coefficient sign conditions).

Source: USDA-NRCS, National Engineering Handbook Part 630, Chapter 17, Flood Routing
        (210-VI-NEH, Amend. 69, April 2014), §630.1703(c) to (g), pp. 17-27 to 17-33:
  eq. 17-14  (1/T) ∂Q/∂x + ∂d/∂t = 0                          (continuity, T = top width)
  eq. 17-16  μ = Q / (2 T S₀)                                  (theoretical diffusivity)
  eq. 17-18  μₙ = c Δx (1/2 − X)                               (numerical diffusivity)
  eq. 17-19  c Δx (1/2 − X) = Q / (2 T S₀)                     ("Assume that the two
             diffusivities are equal")
  eq. 17-20  X = 1/2 (1 − Q / (T S₀ c Δx))
  eq. 17-21  Δx = 0.5 (c Δt + Q / (T S₀ c))
  eq. 17-22  K = Δx / c;  "The value of X for the Muskingum-Cunge may be positive or negative"
  eq. 17-23  Q = x A^m
  eq. 17-24/25  c = dQ/dA = x m A^(m−1) = m Q / A
  eq. 17-26  c = m V;  "A value of m less than 1.0 is unrealistic because the wave velocity or
             celerity is less than the average flow velocity"; "The exponent m is inversely
             related to the travel time"
  eq. 17-28  wide channel: m = 5/3
  eq. 17-32/33  Courant number Cg = c Δt / Δx = Δt / K       (the handbook's factor 3,600
             converts Δt in hours to seconds; here Δt and K share one time unit)
  eq. 17-34  grid Reynolds number Dg = Q / (T S c Δx)
  eq. 17-35  Dg = 1 − 2X
  eq. 17-36  Dg(critical) = e^(2.3 Cg); "If Dg is less than Dg (critical), the routing
             conditions are within the accuracy limits".

Units: any consistent units. One slope `S` is used for both eq. 17-20 (S₀) and eq. 17-34
(the reference friction slope), as in the handbook's Example 17-4.
-/
import StormwaterLean.Routing.Muskingum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Routing

open Real

/-! ## Wave celerity -/

/-- **Celerity from the power-law rating** (NEH eqs. 17-23 to 17-25): for `Q = x A^m` and `A > 0`,
`dQ/dA = m Q / A`. -/
theorem celerity_hasDerivAt {x m A : ℝ} (hA : 0 < A) :
    HasDerivAt (fun A => x * A ^ m) (m * (x * A ^ m) / A) A := by
  have h := (Real.hasDerivAt_rpow_const (p := m) (Or.inl hA.ne')).const_mul x
  convert h using 1
  rw [Real.rpow_sub_one hA.ne']
  field_simp

/-- **Celerity equals `m` times the mean velocity** (NEH eq. 17-26): `m Q / A = m V` with
`V = Q / A`. -/
theorem celerity_eq_mV (m Q A : ℝ) : m * Q / A = m * (Q / A) := by ring

/-- **Wide channel** (NEH eq. 17-28): with Manning's equation `Q = x A^(5/3)` the wave moves at
five thirds of the mean velocity. -/
theorem wide_channel_celerity {x A : ℝ} (hA : 0 < A) :
    HasDerivAt (fun A => x * A ^ (5 / 3 : ℝ)) (5 / 3 * (x * A ^ (5 / 3 : ℝ) / A)) A := by
  have h := celerity_hasDerivAt (x := x) (m := 5 / 3) hA
  rwa [celerity_eq_mV] at h

/-- **The wave outruns the water exactly when `m > 1`** (NEH p. 17-30: `m < 1` would make "the
wave velocity or celerity … less than the average flow velocity"). -/
theorem velocity_lt_celerity_iff {m V : ℝ} (hV : 0 < V) : V < m * V ↔ 1 < m := by
  constructor
  · intro h; by_contra h'; nlinarith [not_lt.1 h']
  · intro h; nlinarith

/-- **The storage constant is the velocity travel time divided by `m`** (eqs. 17-22, 17-26):
`K = Δx / (m V) = (Δx / V) / m`. So a larger `m` gives a shorter routing time (NEH p. 17-30:
"The exponent m is inversely related to the travel time"). -/
theorem cungeK_eq {Δx m V : ℝ} : Δx / (m * V) = (Δx / V) / m := by
  rw [div_div, mul_comm]

/-- `K = Δx/(m V)` strictly decreases as `m` increases (for `Δx, V > 0`). -/
theorem cungeK_strictAntiOn {Δx V : ℝ} (hΔx : 0 < Δx) (hV : 0 < V) :
    StrictAntiOn (fun m => Δx / (m * V)) (Set.Ioi 0) := by
  intro m₁ hm₁ m₂ _ h
  have hm₁ : (0 : ℝ) < m₁ := hm₁
  exact div_lt_div_of_pos_left hΔx (mul_pos hm₁ hV) (mul_lt_mul_of_pos_right h hV)

/-! ## Kinematic wave: celerity is the speed of the wave -/

/-- **Wave equation from continuity** (NEH eqs. 17-14 and 17-24): at a point where the
discharge depends on the area alone, `Q = g(A(t))` with `g'(A) = c`, and continuity reads
`∂Q/∂x + ∂A/∂t = 0`, the discharge obeys `∂Q/∂t + c ∂Q/∂x = 0`. -/
theorem kinematic_wave {g A : ℝ → ℝ} {t c At Qx : ℝ} (hg : HasDerivAt g c (A t))
    (hA : HasDerivAt A At t) (hcont : Qx + At = 0) :
    HasDerivAt (fun s => g (A s)) (-(c * Qx)) t := by
  have h : -(c * Qx) = c * At := by rw [show At = -Qx by linarith]; ring
  rw [h]
  exact hg.comp t hA

/-- **A kinematic wave travels unchanged**: `Q(x, t) = f(t − x/c)` solves
`∂Q/∂t + c ∂Q/∂x = 0` for any differentiable inflow hydrograph `f`. -/
theorem travelling_wave {f : ℝ → ℝ} {c x t f' : ℝ} (hc : c ≠ 0)
    (hf : HasDerivAt f f' (t - x / c)) :
    ∃ Qt Qx, HasDerivAt (fun s => f (s - x / c)) Qt t ∧
      HasDerivAt (fun y => f (t - y / c)) Qx x ∧ Qt + c * Qx = 0 := by
  have ht : HasDerivAt (fun s => s - x / c) 1 t := (hasDerivAt_id t).sub_const _
  have hx : HasDerivAt (fun y => t - y / c) (-(1 / c)) x := by
    have := ((hasDerivAt_id x).div_const c).const_sub t
    simpa using this
  refine ⟨f' * 1, f' * (-(1 / c)), hf.comp t ht, hf.comp x hx, ?_⟩
  field_simp
  ring

/-! ## The weighting factor X -/

/-- **Muskingum-Cunge weighting factor** (NEH eq. 17-20): `X = ½ (1 − Q / (T S c Δx))`. -/
noncomputable def mcX (Q T S c Δx : ℝ) : ℝ := 1 / 2 * (1 - Q / (T * S * c * Δx))

/-- **Grid Reynolds number** (NEH eq. 17-34): `Dg = Q / (T S c Δx)`. -/
noncomputable def gridReynolds (Q T S c Δx : ℝ) : ℝ := Q / (T * S * c * Δx)

/-- **Eq. 17-20 is equal diffusivities** (eq. 17-19): for positive `T, S, c, Δx`, `X` has the
value of eq. 17-20 exactly when the numerical diffusivity `c Δx (½ − X)` equals the physical
diffusivity `Q / (2 T S)`. -/
theorem mcX_iff_diffusivity {Q T S c Δx X : ℝ} (hT : 0 < T) (hS : 0 < S) (hc : 0 < c)
    (hΔx : 0 < Δx) :
    X = mcX Q T S c Δx ↔ c * Δx * (1 / 2 - X) = Q / (2 * T * S) := by
  unfold mcX
  have h1 : T * S * c * Δx ≠ 0 := by positivity
  have h2 : 2 * T * S ≠ 0 := by positivity
  have hcΔx : c * Δx ≠ 0 := by positivity
  constructor
  · intro h; rw [h]; field_simp; ring
  · intro h
    have hX : 1 / 2 - X = Q / (2 * T * S) / (c * Δx) := by
      rw [eq_div_iff hcΔx, ← h]; ring
    have : X = 1 / 2 - Q / (2 * T * S) / (c * Δx) := by linarith
    rw [this]; field_simp

/-- **Eq. 17-35**: `Dg = 1 − 2X`. -/
theorem gridReynolds_eq (Q T S c Δx : ℝ) :
    gridReynolds Q T S c Δx = 1 - 2 * mcX Q T S c Δx := by
  unfold gridReynolds mcX; ring

/-- `X = (1 − Dg)/2`. -/
theorem mcX_eq_gridReynolds (Q T S c Δx : ℝ) :
    mcX Q T S c Δx = (1 - gridReynolds Q T S c Δx) / 2 := by
  rw [gridReynolds_eq]; ring

/-- For a positive flow, the grid Reynolds number is positive. -/
theorem gridReynolds_pos {Q T S c Δx : ℝ} (hQ : 0 < Q) (hT : 0 < T) (hS : 0 < S) (hc : 0 < c)
    (hΔx : 0 < Δx) : 0 < gridReynolds Q T S c Δx := by
  unfold gridReynolds; positivity

/-- **X is always below ½** for a positive flow (so Muskingum-Cunge never reaches the
pure-translation limit `X = ½`). -/
theorem mcX_lt_half {Q T S c Δx : ℝ} (hQ : 0 < Q) (hT : 0 < T) (hS : 0 < S) (hc : 0 < c)
    (hΔx : 0 < Δx) : mcX Q T S c Δx < 1 / 2 := by
  rw [mcX_eq_gridReynolds]
  have := gridReynolds_pos hQ hT hS hc hΔx
  linarith

/-- **When X is negative** (NEH p. 17-29: X "may be positive or negative"): `X ≥ 0` exactly when
the distance step is at least `Q / (T S c)`. -/
theorem mcX_nonneg_iff {Q T S c Δx : ℝ} (hT : 0 < T) (hS : 0 < S) (hc : 0 < c)
    (hΔx : 0 < Δx) : 0 ≤ mcX Q T S c Δx ↔ Q / (T * S * c) ≤ Δx := by
  unfold mcX
  have hTSc : 0 < T * S * c := by positivity
  rw [div_le_iff₀ hTSc, ← sub_nonneg, show T * S * c * Δx = Δx * (T * S * c) by ring]
  have hpos : 0 < Δx * (T * S * c) := by positivity
  constructor
  · intro h
    have h' : Q / (Δx * (T * S * c)) ≤ 1 := by linarith
    rw [div_le_one hpos] at h'; linarith
  · intro h
    have h' : Q / (Δx * (T * S * c)) ≤ 1 := by rw [div_le_one hpos]; linarith
    linarith

/-- `X` increases with the distance step `Δx` (for a positive flow). -/
theorem mcX_strictMonoOn {Q T S c : ℝ} (hQ : 0 < Q) (hT : 0 < T) (hS : 0 < S) (hc : 0 < c) :
    StrictMonoOn (mcX Q T S c) (Set.Ioi 0) := by
  intro a ha b _ hab
  have ha : (0 : ℝ) < a := ha
  have hTSc : 0 < T * S * c := by positivity
  unfold mcX
  have : Q / (T * S * c * b) < Q / (T * S * c * a) :=
    div_lt_div_of_pos_left hQ (by positivity) (mul_lt_mul_of_pos_left hab hTSc)
  linarith

/-! ## Courant number and coefficients -/

/-- **Courant number** (NEH eq. 17-32): `Cg = c Δt / Δx`. -/
noncomputable def courant (c Δt Δx : ℝ) : ℝ := c * Δt / Δx

/-- **Eq. 17-33**: with `K = Δx / c` (eq. 17-22), `Cg = Δt / K`. -/
theorem courant_eq_dt_div_K (c Δt Δx : ℝ) :
    courant c Δt Δx = Δt / (Δx / c) := by
  unfold courant; rw [div_div_eq_mul_div]; ring

/-- **Coefficients in terms of Cg and Dg**: with `X = (1 − Dg)/2` and `Cg = Δt/K`,
`C₀ = Cg + Dg + 1`, `C₁ = (Cg − Dg + 1)/C₀`, `C₂ = (Cg + Dg − 1)/C₀`, `C₃ = (1 + Dg − Cg)/C₀`. -/
theorem mc_coeffs (Δt K D : ℝ) :
    mC0 Δt K ((1 - D) / 2) = Δt / K + D + 1 ∧
    mC1 Δt K ((1 - D) / 2) = (Δt / K - D + 1) / (Δt / K + D + 1) ∧
    mC2 Δt K ((1 - D) / 2) = (Δt / K + D - 1) / (Δt / K + D + 1) ∧
    mC3 Δt K ((1 - D) / 2) = (1 + D - Δt / K) / (Δt / K + D + 1) := by
  unfold mC1 mC2 mC3 mC0
  refine ⟨by ring, ?_, ?_, ?_⟩ <;> congr 1 <;> ring

/-- **All Muskingum-Cunge coefficients are non-negative exactly when `|1 − Dg| ≤ Cg ≤ 1 + Dg`**
(for `Dg > 0`, `Cg = Δt/K > 0`). -/
theorem mc_nonneg_iff {Δt K D : ℝ} (hΔt : 0 < Δt) (hK : 0 < K) (hD : 0 < D) :
    (0 ≤ mC1 Δt K ((1 - D) / 2) ∧ 0 ≤ mC2 Δt K ((1 - D) / 2) ∧ 0 ≤ mC3 Δt K ((1 - D) / 2)) ↔
      |1 - D| ≤ Δt / K ∧ Δt / K ≤ 1 + D := by
  have h0 : 0 < mC0 Δt K ((1 - D) / 2) := by
    rw [(mc_coeffs Δt K D).1]; have := div_pos hΔt hK; linarith
  rw [mC_nonneg_iff h0]
  have habs : 2 * |(1 - D) / 2| = |1 - D| := by
    rw [abs_div, abs_two]; ring
  rw [habs, show 2 * (1 - (1 - D) / 2) = 1 + D by ring]

/-! ## The accuracy limit -/

/-- **Critical grid Reynolds number** (NEH eq. 17-36): `Dg(critical) = e^(2.3 Cg)`. -/
noncomputable def criticalDg (Cg : ℝ) : ℝ := exp (2.3 * Cg)

/-- The accuracy limit grows with the Courant number: a larger time step relative to `K` allows
a larger grid Reynolds number. -/
theorem criticalDg_strictMono : StrictMono criticalDg := by
  intro a b h
  unfold criticalDg
  exact exp_lt_exp.2 (by linarith)

/-- For a positive Courant number the limit exceeds 1. -/
theorem one_lt_criticalDg {Cg : ℝ} (h : 0 < Cg) : 1 < criticalDg Cg := by
  unfold criticalDg; rw [← exp_zero]; exact exp_lt_exp.2 (by positivity)

/-- A checkable sufficient condition for eq. 17-36: since `eˣ ≥ 1 + x + x²/2` for `x ≥ 0`, a grid
Reynolds number at or below `1 + 2.3 Cg + (2.3 Cg)²/2` is within the limit. -/
theorem le_criticalDg_of {Cg D : ℝ} (hCg : 0 ≤ Cg)
    (hD : D ≤ 1 + 2.3 * Cg + (2.3 * Cg) ^ 2 / 2) : D ≤ criticalDg Cg := by
  unfold criticalDg
  have hx : 0 ≤ 2.3 * Cg := by positivity
  have h := Real.quadratic_le_exp_of_nonneg hx
  linarith

end Routing
