/-
Unit hydrograph — Step 1: the triangular unit hydrograph and the peak rate factor 484.

Source: USDA-NRCS, National Engineering Handbook Part 630, Chapter 16 (March 2007),
        Appendix 16A, pp. 16A-1 to 16A-2: Eqs. 16A-1 to 16A-6, Figure 16A-1;
        the definitions of unit hydrograph and peak rate factor on pp. 16-1 to 16-4.

  volume   `Q = qp Tp / 2 + qp Tr / 2 = qp (Tp + Tr) / 2`          (16A-1)
  peak     `qp = 2Q / (Tp + Tr)`                                  (16A-2)
  shape    `K = 2 / (1 + Tr/Tp)`, `qp = K Q / Tp`                 (16A-3, 16A-4)
  units    `qp = 645.33 K A Q / Tp`                               (16A-5)
  NRCS     `Tr = 1.67 Tp`, `K = 0.75`, `qp = 484 A Q / Tp`        (16A-6)

Units (US customary, as in NEH 630): time in hours, runoff depth `Q` in inches, drainage area
`A` in square miles, discharge in ft³/s. The general results (volume, `K`) hold in any
consistent units; only `convFactor` = 645.33 is unit-specific.

The triangle is written with `max` and `min`, so it is a continuous function of time for every
choice of parameters. This makes the volume a genuine integral, proved by integrating the
rising and the falling limb.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace UH

open intervalIntegral

/-! ## The unit conversion 645.33 -/

/-- Square feet in one square mile: `5280² = 27 878 400`. -/
def sqftPerSqmi : ℝ := 5280 ^ 2

/-- The rate (ft³/s) that drains 1 inch of runoff from 1 square mile in 1 hour:
1 mi² × 1 in = 5280² ft² × (1/12) ft, spread over 3600 s (NEH 630 Eq. 16A-5, "645.33"). -/
noncomputable def convFactor : ℝ := sqftPerSqmi * (1 / 12) / 3600

/-- **Where 645.33 comes from.** The conversion factor is exactly `1936/3 = 645.333…`. -/
theorem convFactor_eq : convFactor = 1936 / 3 := by
  unfold convFactor sqftPerSqmi; norm_num

/-- The conversion factor is 645.33 to the two decimals printed in NEH 630. -/
theorem convFactor_approx : 645.33 < convFactor ∧ convFactor < 645.34 := by
  rw [convFactor_eq]; constructor <;> norm_num

/-- The conversion factor is positive. -/
theorem convFactor_pos : 0 < convFactor := by
  rw [convFactor_eq]; norm_num

/-- One inch of runoff over 1 mi² is `645.33 ft³/s·h`: the volume `1/12 · 5280² ft³` equals
`convFactor × 3600 s`. -/
theorem convFactor_volume : sqftPerSqmi * (1 / 12) = convFactor * 3600 := by
  unfold convFactor; ring

/-! ## The triangle -/

/-- The NRCS triangular unit hydrograph (NEH 630 Figure 16A-1): zero at `t = 0`, rising
linearly to the peak `qp` at the time to peak `Tp`, falling linearly to zero at the time base
`Tb = Tp + Tr`. Written as `qp · max 0 (min (t/Tp) ((Tp+Tr−t)/Tr))`. -/
noncomputable def tri (qp Tp Tr t : ℝ) : ℝ :=
  qp * max 0 (min (t / Tp) ((Tp + Tr - t) / Tr))

/-- The triangle is a continuous function of time (no jumps at `0`, `Tp` or `Tb`). -/
theorem tri_continuous (qp Tp Tr : ℝ) : Continuous (tri qp Tp Tr) := by
  unfold tri; fun_prop

/-- On the rising limb `0 ≤ t ≤ Tp` the flow is `qp · t / Tp`. -/
theorem tri_rising {qp Tp Tr t : ℝ} (hTp : 0 < Tp) (hTr : 0 < Tr) (h0 : 0 ≤ t) (h1 : t ≤ Tp) :
    tri qp Tp Tr t = qp * t / Tp := by
  have ha : t / Tp ≤ 1 := (div_le_one hTp).2 h1
  have hb : 1 ≤ (Tp + Tr - t) / Tr := (one_le_div hTr).2 (by linarith)
  have hc : 0 ≤ t / Tp := div_nonneg h0 hTp.le
  unfold tri
  rw [min_eq_left (ha.trans hb), max_eq_right hc]
  ring

/-- On the falling limb `Tp ≤ t ≤ Tp + Tr` the flow is `qp · (Tp + Tr − t) / Tr`. -/
theorem tri_falling {qp Tp Tr t : ℝ} (hTp : 0 < Tp) (hTr : 0 < Tr) (h0 : Tp ≤ t)
    (h1 : t ≤ Tp + Tr) : tri qp Tp Tr t = qp * (Tp + Tr - t) / Tr := by
  have ha : 1 ≤ t / Tp := (one_le_div hTp).2 h0
  have hb : (Tp + Tr - t) / Tr ≤ 1 := (div_le_one hTr).2 (by linarith)
  have hc : 0 ≤ (Tp + Tr - t) / Tr := div_nonneg (by linarith) hTr.le
  unfold tri
  rw [min_eq_right (hb.trans ha), max_eq_right hc]
  ring

/-- The triangle reaches the peak discharge `qp` exactly at the time to peak `Tp`. -/
theorem tri_peak {qp Tp Tr : ℝ} (hTp : 0 < Tp) (hTr : 0 < Tr) : tri qp Tp Tr Tp = qp := by
  rw [tri_rising hTp hTr hTp.le le_rfl]; field_simp

/-- No flow before the start of runoff (`t ≤ 0`). -/
theorem tri_eq_zero_of_nonpos {qp Tp Tr t : ℝ} (hTp : 0 < Tp) (ht : t ≤ 0) :
    tri qp Tp Tr t = 0 := by
  unfold tri
  rw [max_eq_left, mul_zero]
  exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg ht hTp.le)

/-- No flow after the end of the time base (`t ≥ Tp + Tr`). -/
theorem tri_eq_zero_of_ge {qp Tp Tr t : ℝ} (hTr : 0 < Tr) (ht : Tp + Tr ≤ t) :
    tri qp Tp Tr t = 0 := by
  unfold tri
  rw [max_eq_left, mul_zero]
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hTr.le)

/-- The flow is never negative (for `qp ≥ 0`). -/
theorem tri_nonneg {qp Tp Tr : ℝ} (hqp : 0 ≤ qp) (t : ℝ) : 0 ≤ tri qp Tp Tr t := by
  unfold tri; exact mul_nonneg hqp (le_max_left _ _)

/-- The flow never exceeds the peak `qp`. -/
theorem tri_le_peak {qp Tp Tr : ℝ} (hqp : 0 ≤ qp) (hTp : 0 < Tp) (hTr : 0 < Tr) (t : ℝ) :
    tri qp Tp Tr t ≤ qp := by
  have h1 : min (t / Tp) ((Tp + Tr - t) / Tr) ≤ 1 := by
    rcases le_total t Tp with h | h
    · exact (min_le_left _ _).trans ((div_le_one hTp).2 h)
    · exact (min_le_right _ _).trans ((div_le_one hTr).2 (by linarith))
  have h2 : max 0 (min (t / Tp) ((Tp + Tr - t) / Tr)) ≤ 1 := max_le zero_le_one h1
  unfold tri
  nlinarith

/-! ## Volume by integration (Eq. 16A-1) -/

/-- Volume under the rising limb: `∫₀^Tp qp t / Tp dt = qp Tp / 2`. -/
theorem rising_volume {qp Tp Tr : ℝ} (hTp : 0 < Tp) (hTr : 0 < Tr) :
    ∫ t in (0 : ℝ)..Tp, tri qp Tp Tr t = qp * Tp / 2 := by
  have h : ∫ t in (0 : ℝ)..Tp, tri qp Tp Tr t = ∫ t in (0 : ℝ)..Tp, qp / Tp * t := by
    refine integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hTp.le] at ht
    rw [tri_rising hTp hTr ht.1 ht.2]; ring
  rw [h, integral_const_mul, integral_id]
  field_simp; ring

/-- Volume under the falling limb: `∫_Tp^(Tp+Tr) qp (Tp+Tr−t)/Tr dt = qp Tr / 2`. -/
theorem falling_volume {qp Tp Tr : ℝ} (hTp : 0 < Tp) (hTr : 0 < Tr) :
    ∫ t in Tp..(Tp + Tr), tri qp Tp Tr t = qp * Tr / 2 := by
  have h : ∫ t in Tp..(Tp + Tr), tri qp Tp Tr t =
      ∫ t in Tp..(Tp + Tr), (qp / Tr * (Tp + Tr) - qp / Tr * t) := by
    refine integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    rw [tri_falling hTp hTr ht.1 ht.2]; field_simp
  rw [h, integral_sub, integral_const, integral_const_mul, integral_id]
  · simp only [smul_eq_mul]; field_simp; ring
  · exact intervalIntegrable_const
  · exact (continuous_const.mul continuous_id).intervalIntegrable _ _

/-- **Eq. 16A-1.** The volume under the triangle is `qp Tp/2 + qp Tr/2 = qp (Tp + Tr)/2`,
proved by integrating the two limbs. -/
theorem tri_volume {qp Tp Tr : ℝ} (hTp : 0 < Tp) (hTr : 0 < Tr) :
    ∫ t in (0 : ℝ)..(Tp + Tr), tri qp Tp Tr t = qp * (Tp + Tr) / 2 := by
  have hc := tri_continuous qp Tp Tr
  rw [← integral_add_adjacent_intervals (b := Tp) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), rising_volume hTp hTr, falling_volume hTp hTr]
  ring

/-- **Eq. 16A-2.** A triangle holding the runoff volume `Q` has peak `qp = 2Q / (Tp + Tr)`. -/
theorem peak_of_volume {qp Tp Tr Q : ℝ} (hTp : 0 < Tp) (hTr : 0 < Tr)
    (hV : ∫ t in (0 : ℝ)..(Tp + Tr), tri qp Tp Tr t = Q) : qp = 2 * Q / (Tp + Tr) := by
  rw [tri_volume hTp hTr] at hV
  have : 0 < Tp + Tr := by linarith
  field_simp; linarith

/-! ## The shape factor `K` and the rising-limb fraction (Eqs. 16A-3, 16A-4) -/

/-- The shape factor `K = 2 / (1 + Tr/Tp)` (NEH 630 Eq. 16A-3). -/
noncomputable def K (Tp Tr : ℝ) : ℝ := 2 / (1 + Tr / Tp)

/-- `K = 2 Tp / (Tp + Tr)`: twice the share of the time base taken by the rise. -/
theorem K_eq {Tp Tr : ℝ} (hTp : 0 < Tp) (hTr : 0 ≤ Tr) : K Tp Tr = 2 * Tp / (Tp + Tr) := by
  unfold K
  have : Tp + Tr ≠ 0 := by linarith
  field_simp

/-- **Eq. 16A-4.** `qp = K Q / Tp` is the same as `qp = 2Q / (Tp + Tr)`. -/
theorem peak_eq_K {Tp Tr Q : ℝ} (hTp : 0 < Tp) (hTr : 0 ≤ Tr) :
    2 * Q / (Tp + Tr) = K Tp Tr * Q / Tp := by
  rw [K_eq hTp hTr]
  have : Tp + Tr ≠ 0 := by linarith
  field_simp

/-- The share of the volume under the rising limb: `(qp Tp / 2) / (qp (Tp + Tr) / 2)`. -/
noncomputable def risingFraction (Tp Tr : ℝ) : ℝ := Tp / (Tp + Tr)

/-- The rising-limb share is the volume of the rising limb over the whole volume. -/
theorem risingFraction_eq_volumes {qp Tp Tr : ℝ} (hqp : 0 < qp) (hTp : 0 < Tp) (hTr : 0 < Tr) :
    risingFraction Tp Tr =
      (∫ t in (0 : ℝ)..Tp, tri qp Tp Tr t) / ∫ t in (0 : ℝ)..(Tp + Tr), tri qp Tp Tr t := by
  rw [rising_volume hTp hTr, tri_volume hTp hTr, risingFraction]
  have : Tp + Tr ≠ 0 := by linarith
  field_simp

/-- `K` is twice the rising-limb share: `K = 2 · Tp / (Tp + Tr)`. -/
theorem K_eq_two_mul_risingFraction {Tp Tr : ℝ} (hTp : 0 < Tp) (hTr : 0 ≤ Tr) :
    K Tp Tr = 2 * risingFraction Tp Tr := by
  rw [K_eq hTp hTr, risingFraction]; ring

/-- The time base from the rising-limb share: `Tb = Tp / fraction` (NEH: `Tb = 1/0.375`). -/
theorem timeBase_of_fraction {Tp Tr f : ℝ} (hTp : 0 < Tp) (hTr : 0 ≤ Tr)
    (hf : risingFraction Tp Tr = f) : Tp + Tr = Tp / f := by
  rw [← hf, risingFraction]
  have : Tp + Tr ≠ 0 := by linarith
  field_simp

/-! ## The peak rate factor (Eqs. 16A-5, 16A-6) -/

/-- The peak rate factor `PRF = 645.33 · K` (NEH 630 Eq. 16A-5 with Eq. 16A-6). -/
noncomputable def prf (Tp Tr : ℝ) : ℝ := convFactor * K Tp Tr

/-- **Eq. 16A-5.** A triangle carrying `Q` inches of runoff from `A` square miles has volume
`645.33 · A · Q` ft³/s·h, and its peak is `qp = PRF · A · Q / Tp` ft³/s. -/
theorem peak_rate_equation {qp Tp Tr A Q : ℝ} (hTp : 0 < Tp) (hTr : 0 < Tr)
    (hV : ∫ t in (0 : ℝ)..(Tp + Tr), tri qp Tp Tr t = convFactor * A * Q) :
    qp = prf Tp Tr * A * Q / Tp := by
  rw [peak_of_volume hTp hTr hV, peak_eq_K hTp hTr.le, prf]
  ring

/-- `PRF = 2 · 645.33 · (rising-limb share)`: the peak rate factor is fixed by the share of the
volume under the rising limb. -/
theorem prf_eq_fraction {Tp Tr : ℝ} (hTp : 0 < Tp) (hTr : 0 ≤ Tr) :
    prf Tp Tr = 2 * convFactor * risingFraction Tp Tr := by
  rw [prf, K_eq_two_mul_risingFraction hTp hTr]; ring

/-- **The 484, exactly.** If 3/8 (= 0.375) of the volume is under the rising limb, the peak rate
factor is exactly `2 · (1936/3) · 3/8 = 484`. -/
theorem prf_484 {Tp Tr : ℝ} (hTp : 0 < Tp) (hTr : 0 ≤ Tr) (hf : risingFraction Tp Tr = 3 / 8) :
    prf Tp Tr = 484 := by
  rw [prf_eq_fraction hTp hTr, hf, convFactor_eq]; norm_num

/-- A rising-limb share of 3/8 means `Tr = (5/3) Tp`: the exact value behind NEH's
`Tr = 1.67 Tp` and `Tb = 2.67 Tp`. -/
theorem fraction_38_iff {Tp Tr : ℝ} (hTp : 0 < Tp) (hTr : 0 ≤ Tr) :
    risingFraction Tp Tr = 3 / 8 ↔ Tr = 5 / 3 * Tp := by
  unfold risingFraction
  have : Tp + Tr ≠ 0 := by linarith
  rw [div_eq_iff this]
  constructor <;> intro h <;> linarith

/-- With the exact recession `Tr = (5/3) Tp`, `K = 3/4` (NEH: "K = 0.75") and `PRF = 484`. -/
theorem K_of_five_thirds {Tp : ℝ} (hTp : 0 < Tp) : K Tp (5 / 3 * Tp) = 3 / 4 := by
  unfold K; field_simp; norm_num

/-- With the exact recession `Tr = (5/3) Tp`, the peak rate factor is exactly 484. -/
theorem prf_five_thirds {Tp : ℝ} (hTp : 0 < Tp) : prf Tp (5 / 3 * Tp) = 484 := by
  rw [prf, K_of_five_thirds hTp, convFactor_eq]; norm_num

/-- With the rounded recession `Tr = 1.67 Tp` as printed, `PRF = 645.33 · 2/2.67` lies between
483.39 and 483.40: the "483.4" NEH 630 mentions on p. 16A-2. -/
theorem prf_167 {Tp : ℝ} (hTp : 0 < Tp) :
    483.39 < prf Tp (1.67 * Tp) ∧ prf Tp (1.67 * Tp) < 483.40 := by
  have : K Tp (1.67 * Tp) = 2 / 2.67 := by
    unfold K; congr 1; field_simp; norm_num
  rw [prf, this, convFactor_eq]
  constructor <;> norm_num

/-- **A longer recession lowers the peak.** The peak rate factor strictly decreases as the
recession ratio `Tr/Tp` grows (the flat, swampy end of the 600 … 100 range). -/
theorem prf_strictAnti_Tr {Tp Tr₁ Tr₂ : ℝ} (hTp : 0 < Tp) (h0 : 0 ≤ Tr₁) (h : Tr₁ < Tr₂) :
    prf Tp Tr₂ < prf Tp Tr₁ := by
  rw [prf_eq_fraction hTp h0, prf_eq_fraction hTp (h0.trans h.le), risingFraction,
    risingFraction]
  have h2 := convFactor_pos
  have : 0 < Tp + Tr₁ := by linarith
  gcongr

/-- **Upper bound.** For any triangle, `PRF < 2 · 645.33 = 1290.67`: half or more of the volume
can never be under a rising limb that is followed by a recession. -/
theorem prf_lt {Tp Tr : ℝ} (hTp : 0 < Tp) (hTr : 0 < Tr) : prf Tp Tr < 2 * convFactor := by
  rw [prf_eq_fraction hTp hTr.le, risingFraction]
  have h2 := convFactor_pos
  have : Tp / (Tp + Tr) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  nlinarith

/-- The peak rate factor is positive. -/
theorem prf_pos {Tp Tr : ℝ} (hTp : 0 < Tp) (hTr : 0 ≤ Tr) : 0 < prf Tp Tr := by
  rw [prf_eq_fraction hTp hTr, risingFraction]
  have h2 := convFactor_pos
  have : 0 < Tp + Tr := by linarith
  positivity

/-- Inverting the peak rate factor: a triangle with factor `PRF` puts the share
`PRF / (2 · 645.33)` of its volume under the rising limb (e.g. 300 ↦ 0.232). -/
theorem fraction_of_prf {Tp Tr : ℝ} (hTp : 0 < Tp) (hTr : 0 ≤ Tr) :
    risingFraction Tp Tr = prf Tp Tr / (2 * convFactor) := by
  rw [prf_eq_fraction hTp hTr]
  have := convFactor_pos
  field_simp

end UH
