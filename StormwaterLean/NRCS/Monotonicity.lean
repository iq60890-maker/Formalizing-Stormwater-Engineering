/-
NRCS (SCS) Curve Number method — Step 5: monotonicity, rate of runoff, and large-storm limits.

Source: USDA-NRCS, Technical Release 55 (TR-55, 1986), Chapter 2, Eqs. 2-1 to 2-4;
        USDA-NRCS, National Engineering Handbook Part 630, Chapter 10
        (Eq. 10-9 and the discussion of the runoff curves, Figure 10-1 / TR-55 Figure 2-1).

Units convention: as in `StormwaterLean/NRCS/Basic.lean` (depths in inches). Every result here
except the curve-number lemmas holds in any consistent depth unit.

Contents:
* a lemma linking the Step 4 derivation to the Step 2 runoff `Q`;
* algebra helpers about the runoff curve `x ↦ x² / (x + S)`;
* `Q` is non-decreasing in rainfall `P` and strictly increasing once runoff has begun;
* `dQ/dP = Pₑ(Pₑ + 2S)/(Pₑ + S)²`, which lies strictly between 0 and 1, and `dQ/dP = 0` at the
  threshold `P = Iₐ`, so `Q` is differentiable for every rainfall depth;
* `Q` decreases with `S` and increases with the curve number `CN`;
* the retention `F` only grows, approaches `S` with an explicit error bound, and the runoff
  coefficient `Q/P` tends to 1 in very large storms.
-/
import StormwaterLean.NRCS.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Order.Field

namespace NRCS

open Filter Topology Set

/-! ## Basic facts once runoff has begun -/

/-- Once rainfall exceeds the initial abstraction, effective rainfall `Pₑ = P − Iₐ` is positive. -/
theorem Pe_pos {P lam S : ℝ} (h : Ia lam S < P) : 0 < Pe P lam S := by
  unfold Pe; linarith

/-- Once rainfall exceeds the initial abstraction, runoff is given by the formula
`Q = Pₑ² / (Pₑ + S)` (TR-55 Eq. 2-3). -/
theorem Q_eq_of_gt {P lam S : ℝ} (h : Ia lam S < P) :
    Q P lam S = Pe P lam S ^ 2 / (Pe P lam S + S) := by
  simp only [Q, not_le.mpr h, ↓reduceIte]

/-- The formula `Q = Pₑ² / (Pₑ + S)` also holds at the threshold `P = Iₐ`, where both sides are 0. -/
theorem Q_eq_of_ge {P lam S : ℝ} (h : Ia lam S ≤ P) :
    Q P lam S = Pe P lam S ^ 2 / (Pe P lam S + S) := by
  rcases h.eq_or_lt with h | h
  · have hPe : Pe P lam S = 0 := by unfold Pe; linarith
    rw [Q_eq_zero_of_le h.ge, hPe]
    simp
  · exact Q_eq_of_gt h

/-! ## Linking the derivation (Step 4) to the runoff formula (Step 2) -/

/-- **The derivation applies to the TR-55 runoff.** If a runoff depth `q` satisfies Mockus'
proportionality hypothesis `F/S = Q/Pₑ` (NEH 630 Ch. 10) for this storm's effective rainfall and
retention, then `q` is the runoff `Q` of TR-55 Eq. 2-3. -/
theorem Q_eq_of_proportionality {P lam S q : ℝ} (hS : 0 < S) (h : Ia lam S < P)
    (hyp : (Pe P lam S - q) / S = q / Pe P lam S) : q = Q P lam S := by
  rw [Q_eq_of_gt h]
  exact runoff_of_proportionality hS (Pe_pos h) hyp

/-! ## Algebra helpers: the runoff curve `x ↦ x² / (x + S)` -/

/-- The runoff curve `x²/(x + S)` never decreases as effective rainfall `x ≥ 0` grows (`S ≥ 0`). -/
theorem sq_div_add_mono {S x y : ℝ} (hS : 0 ≤ S) (hx : 0 ≤ x) (hxy : x ≤ y) :
    x ^ 2 / (x + S) ≤ y ^ 2 / (y + S) := by
  have hy : 0 ≤ y := hx.trans hxy
  rcases (add_nonneg hx hS).eq_or_lt with h0 | h0
  · rw [← h0, div_zero]
    exact div_nonneg (sq_nonneg y) (by linarith)
  · rw [div_le_div_iff₀ h0 (by linarith)]
    have key : y ^ 2 * (x + S) - x ^ 2 * (y + S) = (y - x) * (x * y + S * (x + y)) := by ring
    have : 0 ≤ (y - x) * (x * y + S * (x + y)) :=
      mul_nonneg (by linarith) (add_nonneg (mul_nonneg hx hy) (mul_nonneg hS (by linarith)))
    linarith

/-- The runoff curve `x²/(x + S)` strictly increases in effective rainfall `x ≥ 0` (`S ≥ 0`). -/
theorem sq_div_add_strictMono {S x y : ℝ} (hS : 0 ≤ S) (hx : 0 ≤ x) (hxy : x < y) :
    x ^ 2 / (x + S) < y ^ 2 / (y + S) := by
  have hy : 0 < y := lt_of_le_of_lt hx hxy
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    exact div_pos (pow_pos hy 2) (by linarith)
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    have key : y ^ 2 * (x + S) - x ^ 2 * (y + S) = (y - x) * (x * y + S * (x + y)) := by ring
    have : 0 < (y - x) * (x * y + S * (x + y)) :=
      mul_pos (by linarith) (add_pos_of_pos_of_nonneg (mul_pos h0 hy) (mul_nonneg hS (by linarith)))
    linarith

/-- For a fixed effective rainfall `x ≥ 0`, the runoff curve `x²/(x + S)` never increases as the
retention `S ≥ 0` grows. -/
theorem sq_div_add_anti_S {S T x : ℝ} (hS : 0 ≤ S) (hx : 0 ≤ x) (hST : S ≤ T) :
    x ^ 2 / (x + T) ≤ x ^ 2 / (x + S) := by
  rcases (add_nonneg hx hS).eq_or_lt with h0 | h0
  · have hx0 : x = 0 := by linarith
    simp [hx0]
  · exact div_le_div_of_nonneg_left (sq_nonneg x) h0 (by linarith)

/-- For a fixed positive effective rainfall `x`, the runoff curve `x²/(x + S)` strictly decreases
as the retention `S ≥ 0` grows. -/
theorem sq_div_add_strictAnti_S {S T x : ℝ} (hS : 0 ≤ S) (hx : 0 < x) (hST : S < T) :
    x ^ 2 / (x + T) < x ^ 2 / (x + S) :=
  div_lt_div_of_pos_left (pow_pos hx 2) (by linarith) (by linarith)

/-! ## Runoff increases with rainfall -/

/-- **More rain never means less runoff**: `Q` is non-decreasing in the rainfall depth `P`
(for any `λ` and `S ≥ 0`). -/
theorem Q_mono_P {P₁ P₂ lam S : ℝ} (hS : 0 ≤ S) (hP : P₁ ≤ P₂) : Q P₁ lam S ≤ Q P₂ lam S := by
  by_cases h1 : P₁ ≤ Ia lam S
  · rw [Q_eq_zero_of_le h1]
    exact Q_nonneg hS
  · have h1' := not_le.mp h1
    have h2 : Ia lam S < P₂ := lt_of_lt_of_le h1' hP
    rw [Q_eq_of_gt h1', Q_eq_of_gt h2]
    exact sq_div_add_mono hS (Pe_pos h1').le (by unfold Pe; linarith)

/-- **From the threshold on, every extra inch of rain adds runoff**: `Q` is strictly increasing in
`P` on `P ≥ Iₐ` (for `S ≥ 0`). -/
theorem Q_strictMonoOn_P {lam S : ℝ} (hS : 0 ≤ S) :
    StrictMonoOn (fun P => Q P lam S) (Ici (Ia lam S)) := by
  intro P₁ h1 P₂ _ hP
  simp only [mem_Ici] at h1
  simp only
  have h2 : Ia lam S < P₂ := lt_of_le_of_lt h1 hP
  rw [Q_eq_of_ge h1, Q_eq_of_gt h2]
  exact sq_div_add_strictMono hS (by unfold Pe; linarith) (by unfold Pe; linarith)

/-! ## The rate of runoff `dQ/dP` -/

/-- The derivative of the runoff curve in rainfall: `d/dP [Pₑ²/(Pₑ + S)] = Pₑ(Pₑ + 2S)/(Pₑ + S)²`,
wherever `Pₑ + S ≠ 0`. -/
theorem runoffCurve_hasDerivAt {P lam S : ℝ} (hd : Pe P lam S + S ≠ 0) :
    HasDerivAt (fun x => Pe x lam S ^ 2 / (Pe x lam S + S))
      (Pe P lam S * (Pe P lam S + 2 * S) / (Pe P lam S + S) ^ 2) P := by
  have hf : HasDerivAt (fun x => Pe x lam S) 1 P := by
    show HasDerivAt (fun x => x - Ia lam S) 1 P
    exact (hasDerivAt_id P).sub_const (Ia lam S)
  convert (hf.pow 2).div (hf.add_const S) hd using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- **The marginal runoff rate.** Once runoff has begun, `dQ/dP = Pₑ(Pₑ + 2S)/(Pₑ + S)²`. This is
the rate used when a storm's runoff is computed increment by increment. -/
theorem Q_hasDerivAt_P {P lam S : ℝ} (hS : 0 ≤ S) (h : Ia lam S < P) :
    HasDerivAt (fun x => Q x lam S)
      (Pe P lam S * (Pe P lam S + 2 * S) / (Pe P lam S + S) ^ 2) P := by
  have hd : Pe P lam S + S ≠ 0 := by have := Pe_pos h; positivity
  refine (runoffCurve_hasDerivAt hd).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds h] with x hx using Q_eq_of_gt hx

/-- Before rainfall reaches the initial abstraction, extra rain produces no runoff: `dQ/dP = 0`. -/
theorem Q_hasDerivAt_of_lt {P lam S : ℝ} (h : P < Ia lam S) :
    HasDerivAt (fun x => Q x lam S) 0 P := by
  refine (hasDerivAt_const P (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_lt_nhds h] with x hx using Q_eq_zero_of_le hx.le

/-- **Runoff starts smoothly.** At the threshold `P = Iₐ` the runoff curve has slope 0 from both
sides (for `S > 0`), so the TR-55 curve has no kink where runoff begins. -/
theorem Q_hasDerivAt_Ia {lam S : ℝ} (hS : 0 < S) :
    HasDerivAt (fun x => Q x lam S) 0 (Ia lam S) := by
  have hPe0 : Pe (Ia lam S) lam S = 0 := by unfold Pe; ring
  have hleft : HasDerivWithinAt (fun x => Q x lam S) 0 (Iic (Ia lam S)) (Ia lam S) :=
    (hasDerivWithinAt_const (Ia lam S) (Iic (Ia lam S)) (0 : ℝ)).congr_of_mem
      (fun x hx => Q_eq_zero_of_le hx) (mem_Iic.mpr le_rfl)
  have hd : Pe (Ia lam S) lam S + S ≠ 0 := by rw [hPe0]; exact (by linarith : (0:ℝ) + S ≠ 0)
  have hcurve := runoffCurve_hasDerivAt hd
  rw [hPe0, zero_mul, zero_div] at hcurve
  have hright : HasDerivWithinAt (fun x => Q x lam S) 0 (Ici (Ia lam S)) (Ia lam S) :=
    hcurve.hasDerivWithinAt.congr_of_mem (fun x hx => Q_eq_of_ge hx) (mem_Ici.mpr le_rfl)
  have hboth := hleft.union hright
  rw [Iic_union_Ici, hasDerivWithinAt_univ] at hboth
  exact hboth

/-- **The runoff curve is smooth everywhere**: for `S > 0`, `Q` is differentiable in `P` at every
rainfall depth, including the threshold `P = Iₐ`. -/
theorem Q_differentiable {lam S : ℝ} (hS : 0 < S) :
    Differentiable ℝ (fun x => Q x lam S) := by
  intro P
  rcases lt_trichotomy P (Ia lam S) with h | h | h
  · exact (Q_hasDerivAt_of_lt h).differentiableAt
  · rw [h]; exact (Q_hasDerivAt_Ia hS).differentiableAt
  · exact (Q_hasDerivAt_P hS.le h).differentiableAt

/-- The marginal runoff rate `Pₑ(Pₑ + 2S)/(Pₑ + S)²` is positive when `Pₑ > 0` and `S ≥ 0`. -/
theorem marginal_pos {x S : ℝ} (hx : 0 < x) (hS : 0 ≤ S) :
    0 < x * (x + 2 * S) / (x + S) ^ 2 := by
  positivity

/-- The marginal runoff rate `Pₑ(Pₑ + 2S)/(Pₑ + S)²` is below 1 when `S > 0`, because
`(Pₑ + S)² − Pₑ(Pₑ + 2S) = S²`. -/
theorem marginal_lt_one {x S : ℝ} (hx : 0 < x) (hS : 0 < S) :
    x * (x + 2 * S) / (x + S) ^ 2 < 1 := by
  rw [div_lt_one (by positivity)]
  nlinarith [mul_pos hS hS]

/-- **Each extra inch of rain yields between 0 and 1 inch of extra runoff**: once runoff has
begun (and `S > 0`), `0 < dQ/dP < 1`. -/
theorem dQdP_pos_lt_one {P lam S : ℝ} (hS : 0 < S) (h : Ia lam S < P) :
    0 < deriv (fun x => Q x lam S) P ∧ deriv (fun x => Q x lam S) P < 1 := by
  rw [(Q_hasDerivAt_P hS.le h).deriv]
  exact ⟨marginal_pos (Pe_pos h) hS.le, marginal_lt_one (Pe_pos h) hS⟩

/-! ## Runoff decreases with retention and increases with the curve number -/

/-- A larger retention `S` gives a larger initial abstraction `Iₐ = λS` (for `λ ≥ 0`). -/
theorem Ia_mono_S {lam S₁ S₂ : ℝ} (hl : 0 ≤ lam) (hS : S₁ ≤ S₂) : Ia lam S₁ ≤ Ia lam S₂ := by
  unfold Ia
  exact mul_le_mul_of_nonneg_left hS hl

/-- **A more absorbent watershed yields less runoff**: `Q` is non-increasing in the retention `S`
(for `λ ≥ 0` and `0 ≤ S₁ ≤ S₂`). -/
theorem Q_anti_S {P lam S₁ S₂ : ℝ} (hl : 0 ≤ lam) (hS₁ : 0 ≤ S₁) (hS : S₁ ≤ S₂) :
    Q P lam S₂ ≤ Q P lam S₁ := by
  by_cases h2 : P ≤ Ia lam S₂
  · rw [Q_eq_zero_of_le h2]
    exact Q_nonneg hS₁
  · have h2' := not_le.mp h2
    have h1 : Ia lam S₁ < P := lt_of_le_of_lt (Ia_mono_S hl hS) h2'
    have hPe : Pe P lam S₂ ≤ Pe P lam S₁ := by unfold Pe; linarith [Ia_mono_S hl hS]
    rw [Q_eq_of_gt h1, Q_eq_of_gt h2']
    calc Pe P lam S₂ ^ 2 / (Pe P lam S₂ + S₂)
        ≤ Pe P lam S₁ ^ 2 / (Pe P lam S₁ + S₂) :=
          sq_div_add_mono (hS₁.trans hS) (Pe_pos h2').le hPe
      _ ≤ Pe P lam S₁ ^ 2 / (Pe P lam S₁ + S₁) := sq_div_add_anti_S hS₁ (Pe_pos h1).le hS

/-- Strict version: if runoff has begun on the less absorbent watershed (`P > λS₁`) and
`S₁ < S₂`, the more absorbent watershed yields strictly less runoff (for `λ ≥ 0`, `S₁ ≥ 0`). -/
theorem Q_strictAnti_S {P lam S₁ S₂ : ℝ} (hl : 0 ≤ lam) (hS₁ : 0 ≤ S₁) (hS : S₁ < S₂)
    (h1 : Ia lam S₁ < P) : Q P lam S₂ < Q P lam S₁ := by
  by_cases h2 : P ≤ Ia lam S₂
  · rw [Q_eq_zero_of_le h2]
    exact Q_pos_of_gt hS₁ h1
  · have h2' := not_le.mp h2
    have hPe : Pe P lam S₂ ≤ Pe P lam S₁ := by unfold Pe; linarith [Ia_mono_S hl hS.le]
    rw [Q_eq_of_gt h1, Q_eq_of_gt h2']
    calc Pe P lam S₂ ^ 2 / (Pe P lam S₂ + S₂)
        ≤ Pe P lam S₁ ^ 2 / (Pe P lam S₁ + S₂) :=
          sq_div_add_mono (hS₁.trans hS.le) (Pe_pos h2').le hPe
      _ < Pe P lam S₁ ^ 2 / (Pe P lam S₁ + S₁) := sq_div_add_strictAnti_S hS₁ (Pe_pos h1) hS

/-- A higher curve number never gives a larger retention (`S` is non-increasing in `CN > 0`). -/
theorem S_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : S b ≤ S a := by
  rcases hab.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (S_strictAnti ha h).le

/-- **Higher curve number, more runoff**: for valid curve numbers `0 < CN₁ ≤ CN₂ ≤ 100` and
`λ ≥ 0`, the runoff from `CN₂` is at least the runoff from `CN₁`. -/
theorem runoff_mono_CN {P CN₁ CN₂ lam : ℝ} (hl : 0 ≤ lam) (h0 : 0 < CN₁) (h12 : CN₁ ≤ CN₂)
    (h100 : CN₂ ≤ 100) : runoff P CN₁ lam ≤ runoff P CN₂ lam :=
  Q_anti_S hl (S_nonneg (h0.trans_le h12) h100) (S_anti h0 h12)

/-- **Strictly more runoff once it has begun**: if `0 < CN₁ < CN₂ ≤ 100`, `λ ≥ 0`, and rainfall
exceeds the initial abstraction of the higher-CN watershed, then `CN₂` gives strictly more runoff. -/
theorem runoff_strictMono_CN {P CN₁ CN₂ lam : ℝ} (hl : 0 ≤ lam) (h0 : 0 < CN₁) (h12 : CN₁ < CN₂)
    (h100 : CN₂ ≤ 100) (hP : Ia lam (S CN₂) < P) : runoff P CN₁ lam < runoff P CN₂ lam :=
  Q_strictAnti_S hl (S_nonneg (h0.trans h12) h100) (S_strictAnti h0 h12) hP

/-! ## Retention during a storm and very large storms -/

/-- **Remaining retention capacity**: once runoff has begun, `S − F = S²/(Pₑ + S)`. -/
theorem S_sub_F_eq {P lam S : ℝ} (hS : 0 ≤ S) (h : Ia lam S < P) :
    S - F P lam S = S ^ 2 / (Pe P lam S + S) := by
  have hPe := Pe_pos h
  have hd : Pe P lam S + S ≠ 0 := by positivity
  rw [F_eq hS h]
  field_simp
  ring

/-- Retention never exceeds its potential maximum (for `S ≥ 0`, including `S = 0`). -/
theorem F_le_S {P lam S : ℝ} (hS : 0 ≤ S) (h : Ia lam S < P) : F P lam S ≤ S := by
  have hPe := Pe_pos h
  have : 0 ≤ S ^ 2 / (Pe P lam S + S) := by positivity
  linarith [S_sub_F_eq hS h]

/-- **How fast retention fills**: once runoff has begun, the unused capacity is at most
`S²/Pₑ`, so it shrinks at least as fast as `1/Pₑ`. -/
theorem S_sub_F_le {P lam S : ℝ} (hS : 0 ≤ S) (h : Ia lam S < P) :
    S - F P lam S ≤ S ^ 2 / Pe P lam S := by
  have hPe := Pe_pos h
  rw [S_sub_F_eq hS h]
  exact div_le_div_of_nonneg_left (sq_nonneg S) hPe (by linarith)

/-- **Retention only fills up during a storm**: `F` is non-decreasing in rainfall `P` (`S ≥ 0`). -/
theorem F_mono_P {P₁ P₂ lam S : ℝ} (hS : 0 ≤ S) (hP : P₁ ≤ P₂) : F P₁ lam S ≤ F P₂ lam S := by
  by_cases h1 : P₁ ≤ Ia lam S
  · have hF1 : F P₁ lam S = P₁ - Ia lam S := by
      unfold F Pe; rw [Q_eq_zero_of_le h1]; ring
    by_cases h2 : P₂ ≤ Ia lam S
    · have hF2 : F P₂ lam S = P₂ - Ia lam S := by
        unfold F Pe; rw [Q_eq_zero_of_le h2]; ring
      linarith
    · linarith [F_nonneg hS (not_le.mp h2)]
  · have h1' := not_le.mp h1
    have h2' : Ia lam S < P₂ := lt_of_lt_of_le h1' hP
    have e1 := S_sub_F_eq hS h1'
    have e2 := S_sub_F_eq hS h2'
    have hPe1 := Pe_pos h1'
    have : S ^ 2 / (Pe P₂ lam S + S) ≤ S ^ 2 / (Pe P₁ lam S + S) :=
      div_le_div_of_nonneg_left (sq_nonneg S) (by positivity) (by unfold Pe; linarith)
    linarith

/-- The unused retention capacity `S − F` tends to 0 in ever larger storms (`S ≥ 0`). -/
theorem S_sub_F_tendsto_zero {lam S : ℝ} (hS : 0 ≤ S) :
    Tendsto (fun P => S - F P lam S) atTop (𝓝 0) := by
  have hlin : Tendsto (fun P : ℝ => P - Ia lam S) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-Ia lam S) tendsto_id
  have hupper : Tendsto (fun P : ℝ => S ^ 2 / (P - Ia lam S)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (Ia lam S)] with P hP
    linarith [F_le_S hS hP]
  · filter_upwards [eventually_gt_atTop (Ia lam S)] with P hP
    exact S_sub_F_le hS hP

/-- **In a huge storm the soil reaches its potential retention**: `F → S` as `P → ∞` (`S ≥ 0`). -/
theorem F_tendsto_S {lam S : ℝ} (hS : 0 ≤ S) :
    Tendsto (fun P => F P lam S) atTop (𝓝 S) := by
  have := (tendsto_const_nhds (x := S)).sub (S_sub_F_tendsto_zero (lam := lam) hS)
  simpa using this

/-- **The runoff curve's asymptote**: `Q` gets arbitrarily close to the straight line
`P − Iₐ − S` in very large storms, since `Q − (P − Iₐ − S) = S − F` (`S ≥ 0`). -/
theorem Q_asymptote {lam S : ℝ} (hS : 0 ≤ S) :
    Tendsto (fun P => Q P lam S - (P - Ia lam S - S)) atTop (𝓝 0) := by
  refine (S_sub_F_tendsto_zero (lam := lam) hS).congr fun P => ?_
  unfold F Pe
  ring

/-- **Total losses are bounded**: whatever the storm, rainfall minus runoff never exceeds
`Iₐ + S = (1 + λ)S` (for `S ≥ 0`). -/
theorem losses_le {P lam S : ℝ} (hS : 0 ≤ S) : P - Q P lam S ≤ Ia lam S + S := by
  by_cases h : P ≤ Ia lam S
  · rw [Q_eq_zero_of_le h]; linarith
  · have h' := not_le.mp h
    have := water_balance P lam S
    linarith [F_le_S hS h']

/-- Once runoff has begun, the losses are at least the initial abstraction: `Iₐ ≤ P − Q`. -/
theorem losses_ge {P lam S : ℝ} (hS : 0 ≤ S) (h : Ia lam S < P) : Ia lam S ≤ P - Q P lam S := by
  have := water_balance P lam S
  linarith [F_nonneg hS h]

/-- **In a huge storm nearly all rain runs off**: the runoff coefficient `Q/P → 1` as `P → ∞`
(`S ≥ 0`). -/
theorem runoffCoeff_tendsto_one {lam S : ℝ} (hS : 0 ≤ S) :
    Tendsto (fun P => Q P lam S / P) atTop (𝓝 1) := by
  have hlo : Tendsto (fun P : ℝ => Ia lam S / P) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hhi : Tendsto (fun P : ℝ => (Ia lam S + S) / P) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hloss : Tendsto (fun P => (P - Q P lam S) / P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_gt_atTop (max (Ia lam S) 0)] with P hP
      have hP0 : 0 < P := lt_of_le_of_lt (le_max_right _ _) hP
      have hPI : Ia lam S < P := lt_of_le_of_lt (le_max_left _ _) hP
      exact div_le_div_of_nonneg_right (losses_ge hS hPI) hP0.le
    · filter_upwards [eventually_gt_atTop 0] with P hP
      exact div_le_div_of_nonneg_right (losses_le hS) hP.le
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub hloss
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with P hP
  field_simp
  ring

end NRCS
