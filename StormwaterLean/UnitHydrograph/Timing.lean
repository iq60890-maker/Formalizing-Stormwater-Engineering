/-
Unit hydrograph — Step 2: time to peak, lag, unit duration and the peak equation.

Source: USDA-NRCS, National Engineering Handbook Part 630, Chapter 16 (March 2007),
        Appendix 16A, pp. 16A-2 to 16A-3, Eqs. 16A-7 to 16A-13; lag `L = 0.6 Tc` from
        NEH 630 Chapter 15 (Eq. 15-2, formalized in Module 2 as `Tc.lagTc`).

  `Tp = ΔD/2 + L`                         (16A-7)
  `qp = 484 A Q / (ΔD/2 + L)`             (16A-8)
  `qp = 484 A Q / (ΔD/2 + 0.6 Tc)`        (16A-9)
  `Tc + ΔD = 1.7 Tp`                      (16A-10, inflection point of the DUH)
  `ΔD/2 + 0.6 Tc = Tp`                    (16A-11)
  `Tc + ΔD = 1.7 (ΔD/2 + 0.6 Tc)`         (16A-12)
  `ΔD = 0.133 Tc`                         (16A-13)
  "ΔD … should be no greater than 0.25 Tp" (p. 16A-3)

The coefficient 0.133 is the rounding of the exact value 2/15. The general theorem
`dD_of_inflection` replaces 1.7 by any inflection ratio `r`, which shows how sensitive the
NEH relations are to that one number.

Units: hours for all times, mi² for `A`, inches for `Q`, ft³/s for `qp`.
-/
import StormwaterLean.UnitHydrograph.Triangular
import StormwaterLean.TimeOfConcentration.Lag

namespace UH

/-- Time to peak `Tp = ΔD/2 + L` (NEH 630 Eq. 16A-7): half the unit duration `ΔD` plus the
lag `L` (time from the centre of the excess rainfall to the peak). -/
noncomputable def timeToPeak (ΔD L : ℝ) : ℝ := ΔD / 2 + L

/-- Time to peak from the time of concentration, with `L = 0.6 Tc` (Eq. 16A-11). -/
noncomputable def timeToPeakTc (ΔD Tc : ℝ) : ℝ := timeToPeak ΔD (0.6 * Tc)

/-- NRCS peak discharge of the unit hydrograph, `qp = 484 A Q / Tp` (Eq. 16A-6), with `A`
in mi², `Q` in inches, `Tp` in hours, `qp` in ft³/s. -/
noncomputable def peak484 (A Q Tp : ℝ) : ℝ := 484 * A * Q / Tp

/-- `timeToPeakTc ΔD Tc = ΔD/2 + 0.6 Tc`. -/
theorem timeToPeakTc_eq (ΔD Tc : ℝ) : timeToPeakTc ΔD Tc = ΔD / 2 + 0.6 * Tc := rfl

/-- The time to peak is positive when `ΔD ≥ 0` and the lag is positive. -/
theorem timeToPeak_pos {ΔD L : ℝ} (hD : 0 ≤ ΔD) (hL : 0 < L) : 0 < timeToPeak ΔD L := by
  unfold timeToPeak; linarith

/-- **Eq. 16A-8.** Substituting Eq. 16A-7 into Eq. 16A-6. -/
theorem peak484_lag (A Q ΔD L : ℝ) :
    peak484 A Q (timeToPeak ΔD L) = 484 * A * Q / (ΔD / 2 + L) := rfl

/-- **Eq. 16A-9.** Substituting `L = 0.6 Tc` as well. -/
theorem peak484_Tc (A Q ΔD Tc : ℝ) :
    peak484 A Q (timeToPeakTc ΔD Tc) = 484 * A * Q / (ΔD / 2 + 0.6 * Tc) := rfl

/-- The NRCS 484 peak is the triangle's peak with `Tr = (5/3) Tp` (Step 1), for every `Tp`. -/
theorem peak484_eq_prf {A Q Tp : ℝ} (hTp : 0 < Tp) :
    peak484 A Q Tp = prf Tp (5 / 3 * Tp) * A * Q / Tp := by
  rw [prf_five_thirds hTp, peak484]

/-! ## The inflection-point relation and `ΔD = 0.133 Tc` -/

/-- **General form of Eq. 16A-12.** If the recession's inflection point is at `r · Tp`, so that
`Tc + ΔD = r Tp`, and `Tp = ΔD/2 + 0.6 Tc`, then `(1 − r/2) ΔD = (0.6 r − 1) Tc`. -/
theorem dD_of_inflection {ΔD Tc r : ℝ} (h : Tc + ΔD = r * timeToPeakTc ΔD Tc) :
    (1 - r / 2) * ΔD = (0.6 * r - 1) * Tc := by
  rw [timeToPeakTc_eq] at h; linarith

/-- **Eqs. 16A-12 and 16A-13, exactly.** With the inflection at `1.7 Tp`, the unit duration is
`ΔD = (2/15) Tc = 0.1333… Tc`; NEH prints 0.133. The converse holds too, so `2/15` is the only
consistent value. -/
theorem dD_eq_of_17 {ΔD Tc : ℝ} :
    Tc + ΔD = 1.7 * timeToPeakTc ΔD Tc ↔ ΔD = 2 / 15 * Tc := by
  rw [timeToPeakTc_eq]
  constructor <;> intro h <;> linarith

/-- NEH's 0.133 is `2/15` rounded down: `0.133 Tc ≤ (2/15) Tc < 0.134 Tc` for `Tc > 0`. -/
theorem two_fifteenths_approx {Tc : ℝ} (hTc : 0 < Tc) :
    0.133 * Tc < 2 / 15 * Tc ∧ 2 / 15 * Tc < 0.134 * Tc := by
  constructor <;> nlinarith

/-- With the standard unit duration `ΔD = (2/15) Tc`, the time to peak is `Tp = (2/3) Tc`. -/
theorem timeToPeak_std (Tc : ℝ) : timeToPeakTc (2 / 15 * Tc) Tc = 2 / 3 * Tc := by
  rw [timeToPeakTc_eq]; ring

/-- With the standard unit duration, `ΔD = 0.2 Tp` (NEH p. 16A-3: "ΔD will be 0.2 Tp"). -/
theorem dD_eq_02_Tp (Tc : ℝ) : 2 / 15 * Tc = 0.2 * timeToPeakTc (2 / 15 * Tc) Tc := by
  rw [timeToPeak_std]; ring

/-- With the standard unit duration, the lag is 90 % of the time to peak (`0.6 / (2/3)`). -/
theorem lag_eq_09_Tp (Tc : ℝ) : 0.6 * Tc = 0.9 * timeToPeakTc (2 / 15 * Tc) Tc := by
  rw [timeToPeak_std]; ring

/-- **Peak equation in `Tc` alone.** With `ΔD = (2/15) Tc`, `qp = 484 A Q / ((2/3) Tc) =
726 A Q / Tc`. -/
theorem peak484_std {A Q Tc : ℝ} (hTc : 0 < Tc) :
    peak484 A Q (timeToPeakTc (2 / 15 * Tc) Tc) = 726 * A * Q / Tc := by
  rw [timeToPeak_std, peak484]; field_simp; ring

/-- **The 1.7 is needed.** For an inflection ratio `r < 2` and `Tc > 0`, the relations
`Tc + ΔD = r Tp` and `Tp = ΔD/2 + 0.6 Tc` give a positive unit duration exactly when
`r > 5/3 ≈ 1.667`. An inflection at `1.5 Tp`, for example, would force `ΔD < 0`. -/
theorem dD_pos_iff {ΔD Tc r : ℝ} (hTc : 0 < Tc) (hr : r < 2)
    (h : Tc + ΔD = r * timeToPeakTc ΔD Tc) : 0 < ΔD ↔ 5 / 3 < r := by
  have e := dD_of_inflection h
  have h2 : 0 < 1 - r / 2 := by linarith
  constructor
  · intro hD
    by_contra hc
    push Not at hc
    have : (0.6 * r - 1) * Tc ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hTc.le
    nlinarith
  · intro hr'
    have : 0 < (0.6 * r - 1) * Tc := mul_pos (by linarith) hTc
    nlinarith

/-- The unit duration as a function of the inflection ratio: `ΔD = (0.6 r − 1)/(1 − r/2) · Tc`
(for `r ≠ 2`); `r = 1.7` gives `2/15`. -/
theorem dD_formula {ΔD Tc r : ℝ} (hr : r ≠ 2) (h : Tc + ΔD = r * timeToPeakTc ΔD Tc) :
    ΔD = (0.6 * r - 1) / (1 - r / 2) * Tc := by
  have e := dD_of_inflection h
  have h2 : 1 - r / 2 ≠ 0 := by
    intro h0; apply hr; linarith
  field_simp
  linarith

/-! ## The 0.25 Tp limit on the unit duration -/

/-- **NEH's limit in terms of `Tc`.** "ΔD … should be no greater than 0.25 Tp" is the same as
`ΔD ≤ (6/35) Tc ≈ 0.171 Tc` (for `ΔD ≥ 0`). The standard `(2/15) Tc ≈ 0.133 Tc` is inside it. -/
theorem dD_limit_iff {ΔD Tc : ℝ} : ΔD ≤ 0.25 * timeToPeakTc ΔD Tc ↔ ΔD ≤ 6 / 35 * Tc := by
  rw [timeToPeakTc_eq]
  constructor <;> intro h <;> linarith

/-- **The same limit in terms of lag.** `ΔD ≤ 0.25 Tp` with `Tp = ΔD/2 + L` is the same as
`ΔD ≤ (2/7) L ≈ 0.286 L`, for any lag `L` (the "four intervals before the peak" rule). -/
theorem dD_limit_iff_lag {ΔD L : ℝ} : ΔD ≤ 0.25 * timeToPeak ΔD L ↔ ΔD ≤ 2 / 7 * L := by
  unfold timeToPeak
  constructor <;> intro h <;> linarith

/-- The standard unit duration satisfies NEH's 0.25 Tp limit (for `Tc ≥ 0`). -/
theorem dD_std_within_limit {Tc : ℝ} (hTc : 0 ≤ Tc) :
    2 / 15 * Tc ≤ 0.25 * timeToPeakTc (2 / 15 * Tc) Tc := by
  rw [dD_limit_iff]; nlinarith

/-! ## How the peak responds -/

/-- **Longer `Tc`, lower peak.** For fixed `A, Q > 0` and `ΔD ≥ 0`, the NRCS peak strictly
decreases as the time of concentration grows. -/
theorem peak484_strictAnti_Tc {A Q ΔD Tc₁ Tc₂ : ℝ} (hA : 0 < A) (hQ : 0 < Q) (hD : 0 ≤ ΔD)
    (h0 : 0 < Tc₁) (h : Tc₁ < Tc₂) :
    peak484 A Q (timeToPeakTc ΔD Tc₂) < peak484 A Q (timeToPeakTc ΔD Tc₁) := by
  rw [peak484_Tc, peak484_Tc]
  have : 0 < ΔD / 2 + 0.6 * Tc₁ := by linarith
  have : 0 < 484 * A * Q := by positivity
  gcongr

/-- **Longer unit duration, lower peak.** The peak strictly decreases with `ΔD`. -/
theorem peak484_strictAnti_dD {A Q ΔD₁ ΔD₂ Tc : ℝ} (hA : 0 < A) (hQ : 0 < Q) (hD : 0 ≤ ΔD₁)
    (h : ΔD₁ < ΔD₂) (hTc : 0 < Tc) :
    peak484 A Q (timeToPeakTc ΔD₂ Tc) < peak484 A Q (timeToPeakTc ΔD₁ Tc) := by
  rw [peak484_Tc, peak484_Tc]
  have : 0 < ΔD₁ / 2 + 0.6 * Tc := by linarith
  have : 0 < 484 * A * Q := by positivity
  gcongr

/-- The peak is proportional to the area and to the runoff depth (linearity in `A · Q`). -/
theorem peak484_mul (c A Q Tp : ℝ) : peak484 A (c * Q) Tp = c * peak484 A Q Tp := by
  unfold peak484; ring

/-! ## Link to Module 2: the NEH lag equation -/

/-- With Module 2's lag-method `Tc`, `0.6 Tc` is the NEH lag `L` (Eq. 15-2), so
`Tp = ΔD/2 + L` (Eq. 16A-7) and `Tp = ΔD/2 + 0.6 Tc` (Eq. 16A-11) agree. -/
theorem timeToPeakTc_lagTc (ΔD ℓ S Y : ℝ) :
    timeToPeakTc ΔD (Tc.lagTc ℓ S Y) = timeToPeak ΔD (Tc.lag ℓ S Y) := by
  rw [timeToPeakTc, Tc.lag_eq_mul_lagTc]

/-- **Higher CN, sooner and higher peak.** With the lag-method `Tc` of Module 2 and
`0 < CN₁ < CN₂ ≤ 100`, the higher curve number gives a strictly higher unit-hydrograph peak
(the same runoff depth arrives faster). Uses `Tc.lagTcCN_strictAnti`. -/
theorem peak484_strictMono_CN {A Q ΔD ℓ Y CN₁ CN₂ : ℝ} (hA : 0 < A) (hQ : 0 < Q) (hD : 0 ≤ ΔD)
    (hℓ : 0 < ℓ) (hY : 0 < Y) (h0 : 0 < CN₁) (h : CN₁ < CN₂) (h100 : CN₂ ≤ 100) :
    peak484 A Q (timeToPeakTc ΔD (Tc.lagTcCN ℓ CN₁ Y)) <
      peak484 A Q (timeToPeakTc ΔD (Tc.lagTcCN ℓ CN₂ Y)) :=
  peak484_strictAnti_Tc hA hQ hD (Tc.lagTcCN_pos hℓ (h0.trans h) h100 hY)
    (Tc.lagTcCN_strictAnti hℓ h0 h h100 hY)

end UH
