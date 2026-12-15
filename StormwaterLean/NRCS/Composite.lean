/-
NRCS Curve Number method — Step 7b: area-weighted CN versus area-weighted runoff.

Source: USDA-NRCS, Technical Release 55 (TR-55, 1986), Chapter 2 ("Runoff curve number
        computations", composite CN, Worksheet 2); USDA-NRCS, National Engineering Handbook
        Part 630, Chapter 10 (Eq. 10-9 to 10-11). TR-55 computes one runoff depth from an
        area-weighted ("composite") CN. The alternative is to compute runoff for each sub-area
        and area-weight the runoff depths.

Question: does weighting CN first always give less runoff than weighting the runoff depths?

Answer proved here (rainfall `P` in inches, `0 ≤ λ < 1`):

* As a function of CN, runoff is convex on `(0, 100]` exactly when `P ≤ 10/(1 + λ)` inches
  (8.33 in for λ = 0.20, 9.52 in for λ = 0.05). By Jensen's inequality, for every such storm the
  composite CN gives **less or equal** runoff than weighting the sub-area runoffs, for any number
  of sub-areas and any area fractions (`composite_CN_le`).
* The bound is sharp: for every storm above it there are two curve numbers for which the
  composite CN gives **more** runoff (`composite_CN_gt_exists`).
* For every watershed with unequal curve numbers, the composite CN eventually gives more runoff
  in large enough storms; the overestimate tends to `(1 + λ)·(weighted S − S of weighted CN)`
  (`composite_bias_tendsto`, `composite_CN_gt_large_storm`).
* If the largest CN in the watershed is `b < 100`, the guarantee extends to the larger storm
  bound `P²(P − 10(1 − λ)) ≤ λ²(P + (1 − λ)S(b))³` (`composite_CN_le_of_cond`).

Units: inches (the constants 1000 and 10 of `S = 1000/CN − 10` enter the bound).
-/
import StormwaterLean.NRCS.Lambda
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace NRCS

open Set Filter Topology

/-! ## Runoff as a rational function of the curve number -/

/-- Rescaled runoff denominator: `cnD = CN·(Pₑ + S)`, written as a linear function of CN,
`(P + 10λ − 10)·CN + 1000(1 − λ)`. -/
def cnD (P lam u : ℝ) : ℝ := (P + 10 * lam - 10) * u + 1000 * (1 - lam)

/-- Once runoff has begun, TR-55 runoff written directly in terms of the curve number `u`:
`Q = ((P + 10λ)·CN − 1000λ)² / (CN · cnD)`. -/
noncomputable def rCN (P lam u : ℝ) : ℝ := ((P + 10 * lam) * u - 1000 * lam) ^ 2 / (u * cnD P lam u)

/-- The slope of `rCN` with respect to CN, in partial-fraction form:
`−(1000λ²/(1−λ))/CN² + 1000P²/((1−λ)·cnD²)`. -/
noncomputable def rCN' (P lam u : ℝ) : ℝ :=
  -(1000 * lam ^ 2 / (1 - lam)) / u ^ 2 + 1000 * P ^ 2 / ((1 - lam) * cnD P lam u ^ 2)

/-- The curvature (second derivative) of `rCN` with respect to CN. -/
noncomputable def rCN'' (P lam u : ℝ) : ℝ :=
  2 * (1000 * lam ^ 2 / (1 - lam)) / u ^ 3 -
    2000 * P ^ 2 * (P + 10 * lam - 10) / ((1 - lam) * cnD P lam u ^ 3)

/-- `cnD` is the curve number times `Pₑ + S = P + (1 − λ)S` (TR-55 Eq. 2-3 denominator). -/
theorem cnD_eq {P lam u : ℝ} (hu : u ≠ 0) : cnD P lam u = u * (P + (1 - lam) * S u) := by
  unfold cnD S
  field_simp
  ring

/-- For a valid curve number `0 < CN ≤ 100` and a storm `P > 0`, `cnD > 0`. -/
theorem cnD_pos {P lam u : ℝ} (hP : 0 < P) (hl1 : lam < 1) (hu : 0 < u) (hu100 : u ≤ 100) :
    0 < cnD P lam u := by
  rw [cnD_eq hu.ne']
  have := S_nonneg hu hu100
  have : 0 ≤ (1 - lam) * S u := mul_nonneg (by linarith) this
  positivity

/-- Initial abstraction in terms of CN: `Iₐ = 1000λ/CN − 10λ`. -/
theorem Ia_S_eq (lam u : ℝ) : Ia lam (S u) = 1000 * lam / u - 10 * lam := by
  unfold Ia S
  ring

/-- **Runoff threshold in CN form.** For `CN > 0`, there is no runoff (`P ≤ Iₐ`) exactly when
`(P + 10λ)·CN ≤ 1000λ`. -/
theorem le_Ia_iff_CN {P lam u : ℝ} (hu : 0 < u) :
    P ≤ Ia lam (S u) ↔ (P + 10 * lam) * u ≤ 1000 * lam := by
  rw [Ia_S_eq lam u, ← le_div_iff₀ hu]
  constructor <;> intro h <;> linarith

/-- **Closed form in CN.** Above the runoff threshold, `runoff P CN λ = rCN P λ CN`. -/
theorem runoff_eq_rCN {P lam u : ℝ} (hu : 0 < u) (hD : 0 < cnD P lam u)
    (h : 1000 * lam < (P + 10 * lam) * u) : runoff P u lam = rCN P lam u := by
  have hgt : Ia lam (S u) < P := not_le.mp fun h' => (not_le.mpr h) ((le_Ia_iff_CN hu).mp h')
  have e1 : Pe P lam (S u) = ((P + 10 * lam) * u - 1000 * lam) / u := by
    unfold Pe; rw [Ia_S_eq lam u]; field_simp; ring
  have e2 : Pe P lam (S u) + S u = cnD P lam u / u := by
    rw [cnD_eq hu.ne']; unfold Pe Ia; field_simp; ring
  unfold runoff rCN
  rw [Q_eq_of_gt hgt, e2, e1]
  field_simp

/-- Below the threshold (`(P + 10λ)·CN ≤ 1000λ`) there is no runoff. -/
theorem runoff_eq_zero_CN {P lam u : ℝ} (hu : 0 < u) (h : (P + 10 * lam) * u ≤ 1000 * lam) :
    runoff P u lam = 0 :=
  Q_eq_zero_of_le ((le_Ia_iff_CN hu).mpr h)

/-! ## Derivatives with respect to CN -/

/-- The slope `rCN'` written with the factor `(P + 10λ)·CN − 1000λ`, which vanishes at the
runoff threshold. -/
theorem rCN'_eq {P lam u : ℝ} (hl1 : lam < 1) (hu : u ≠ 0) (hD : cnD P lam u ≠ 0) :
    rCN' P lam u = ((P + 10 * lam) * u - 1000 * lam) *
      (2 * (P + 10 * lam) * (u * cnD P lam u) -
        ((P + 10 * lam) * u - 1000 * lam) * (cnD P lam u + (P + 10 * lam - 10) * u)) /
      (u * cnD P lam u) ^ 2 := by
  have h1 : 1 - lam ≠ 0 := by linarith
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hD2 : (1 - lam) * cnD P lam u ^ 2 ≠ 0 := mul_ne_zero h1 (pow_ne_zero 2 hD)
  unfold rCN'
  rw [div_add_div _ _ hu2 hD2, div_eq_div_iff (mul_ne_zero hu2 hD2) (pow_ne_zero 2 (mul_ne_zero hu hD))]
  have hB : 1000 * lam ^ 2 / (1 - lam) * ((1 - lam) * cnD P lam u ^ 2) =
      1000 * lam ^ 2 * cnD P lam u ^ 2 := by field_simp
  rw [neg_mul, hB]
  unfold cnD
  ring

/-- **Slope of runoff in CN.** `d rCN / d CN = rCN'` wherever `CN ≠ 0` and `cnD ≠ 0`. -/
theorem rCN_hasDerivAt {P lam u : ℝ} (hl1 : lam < 1) (hu : u ≠ 0) (hD : cnD P lam u ≠ 0) :
    HasDerivAt (fun x => rCN P lam x) (rCN' P lam u) u := by
  have hlin : HasDerivAt (fun x => (P + 10 * lam) * x - 1000 * lam) (P + 10 * lam) u :=
    (((hasDerivAt_id' u).const_mul (P + 10 * lam)).sub_const (1000 * lam)).congr_deriv (mul_one _)
  have hDd : HasDerivAt (fun x => cnD P lam x) (P + 10 * lam - 10) u :=
    (((hasDerivAt_id' u).const_mul (P + 10 * lam - 10)).add_const (1000 * (1 - lam))).congr_deriv
      (mul_one _)
  have hden := (hasDerivAt_id' u).fun_mul hDd
  have := (hlin.fun_pow 2).fun_div hden (mul_ne_zero hu hD)
  rw [rCN'_eq hl1 hu hD]
  show HasDerivAt (fun x => ((P + 10 * lam) * x - 1000 * lam) ^ 2 / (x * cnD P lam x)) _ u
  convert this using 1
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  push_cast
  ring

/-- **Curvature of runoff in CN.** `d rCN' / d CN = rCN''` wherever `CN ≠ 0` and `cnD ≠ 0`. -/
theorem rCN'_hasDerivAt {P lam u : ℝ} (hl1 : lam < 1) (hu : u ≠ 0) (hD : cnD P lam u ≠ 0) :
    HasDerivAt (fun x => rCN' P lam x) (rCN'' P lam u) u := by
  have h1 : 1 - lam ≠ 0 := by linarith
  have hDd : HasDerivAt (fun x => cnD P lam x) (P + 10 * lam - 10) u :=
    (((hasDerivAt_id' u).const_mul (P + 10 * lam - 10)).add_const (1000 * (1 - lam))).congr_deriv
      (mul_one _)
  have ha := (hasDerivAt_const u (-(1000 * lam ^ 2 / (1 - lam)))).fun_div
    ((hasDerivAt_id' u).fun_pow 2) (pow_ne_zero 2 hu)
  have hb := (hasDerivAt_const u (1000 * P ^ 2)).fun_div ((hDd.fun_pow 2).const_mul (1 - lam))
    (mul_ne_zero h1 (pow_ne_zero 2 hD))
  have := ha.fun_add hb
  show HasDerivAt (fun x => -(1000 * lam ^ 2 / (1 - lam)) / x ^ 2 +
    1000 * P ^ 2 / ((1 - lam) * cnD P lam x ^ 2)) _ u
  convert this using 1
  unfold rCN''
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  push_cast
  field_simp
  ring

/-- The curvature `rCN''` has the sign of `λ²·cnD³ − P²·(P − 10(1 − λ))·CN³`. -/
theorem rCN''_eq {P lam u : ℝ} (hl1 : lam < 1) (hu : u ≠ 0) (hD : cnD P lam u ≠ 0) :
    rCN'' P lam u = 2000 / (1 - lam) *
      ((lam ^ 2 * cnD P lam u ^ 3 - P ^ 2 * (P + 10 * lam - 10) * u ^ 3) /
        (u ^ 3 * cnD P lam u ^ 3)) := by
  have h1 : 1 - lam ≠ 0 := by linarith
  unfold rCN''
  field_simp
  ring

/-- **Convexity criterion.** At a curve number `CN ∈ (0, 100]` the runoff curve bends upward
(`rCN'' ≥ 0`) when `P²(P − 10(1 − λ)) ≤ λ²(P + (1 − λ)S)³`, with `S = S(CN)`. -/
theorem rCN''_nonneg {P lam u : ℝ} (hP : 0 < P) (hl1 : lam < 1) (hu : 0 < u) (hu100 : u ≤ 100)
    (hc : P ^ 2 * (P - 10 * (1 - lam)) ≤ lam ^ 2 * (P + (1 - lam) * S u) ^ 3) :
    0 ≤ rCN'' P lam u := by
  have hD := cnD_pos (lam := lam) hP hl1 hu hu100
  rw [rCN''_eq hl1 hu.ne' hD.ne']
  have h1 : 0 < 1 - lam := by linarith
  apply mul_nonneg (by positivity)
  apply div_nonneg _ (by positivity)
  have key : lam ^ 2 * cnD P lam u ^ 3 - P ^ 2 * (P + 10 * lam - 10) * u ^ 3 =
      u ^ 3 * (lam ^ 2 * (P + (1 - lam) * S u) ^ 3 - P ^ 2 * (P - 10 * (1 - lam))) := by
    rw [cnD_eq hu.ne']; ring
  rw [key]
  exact mul_nonneg (by positivity) (by linarith)

/-- **Concavity criterion.** At a curve number `CN ∈ (0, 100]` the runoff curve bends downward
(`rCN'' < 0`) when `λ²(P + (1 − λ)S)³ < P²(P − 10(1 − λ))`. -/
theorem rCN''_neg {P lam u : ℝ} (hP : 0 < P) (hl1 : lam < 1) (hu : 0 < u) (hu100 : u ≤ 100)
    (hc : lam ^ 2 * (P + (1 - lam) * S u) ^ 3 < P ^ 2 * (P - 10 * (1 - lam))) :
    rCN'' P lam u < 0 := by
  have hD := cnD_pos (lam := lam) hP hl1 hu hu100
  rw [rCN''_eq hl1 hu.ne' hD.ne']
  have h1 : 0 < 1 - lam := by linarith
  apply mul_neg_of_pos_of_neg (by positivity)
  apply div_neg_of_neg_of_pos _ (by positivity)
  have key : lam ^ 2 * cnD P lam u ^ 3 - P ^ 2 * (P + 10 * lam - 10) * u ^ 3 =
      u ^ 3 * (lam ^ 2 * (P + (1 - lam) * S u) ^ 3 - P ^ 2 * (P - 10 * (1 - lam))) := by
    rw [cnD_eq hu.ne']; ring
  rw [key]
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

/-- **The criterion only gets easier at lower CN.** `P + (1 − λ)S` grows as CN falls, so if the
convexity criterion holds at a curve number `b`, it holds at every smaller valid CN. -/
theorem cond_mono {P lam u b : ℝ} (hP : 0 < P) (hl1 : lam < 1) (hu : 0 < u) (hub : u ≤ b)
    (hb : b ≤ 100)
    (hc : P ^ 2 * (P - 10 * (1 - lam)) ≤ lam ^ 2 * (P + (1 - lam) * S b) ^ 3) :
    P ^ 2 * (P - 10 * (1 - lam)) ≤ lam ^ 2 * (P + (1 - lam) * S u) ^ 3 := by
  have hSb : 0 ≤ S b := S_nonneg (lt_of_lt_of_le hu hub) hb
  have hSub : S b ≤ S u := S_anti hu hub
  have h0 : 0 ≤ P + (1 - lam) * S b := by nlinarith
  have hle : P + (1 - lam) * S b ≤ P + (1 - lam) * S u := by nlinarith
  have : (P + (1 - lam) * S b) ^ 3 ≤ (P + (1 - lam) * S u) ^ 3 := pow_le_pow_left₀ h0 hle 3
  nlinarith [sq_nonneg lam]

/-- **The concavity criterion spreads upward.** If the concavity criterion holds at `c`, it holds
at every larger valid CN. -/
theorem cond_neg_mono {P lam c u : ℝ} (hP : 0 < P) (hl1 : lam < 1) (hc0 : 0 < c) (hcu : c ≤ u)
    (hu : u ≤ 100)
    (hc : lam ^ 2 * (P + (1 - lam) * S c) ^ 3 < P ^ 2 * (P - 10 * (1 - lam))) :
    lam ^ 2 * (P + (1 - lam) * S u) ^ 3 < P ^ 2 * (P - 10 * (1 - lam)) := by
  have hSu : 0 ≤ S u := S_nonneg (lt_of_lt_of_le hc0 hcu) hu
  have hSuc : S u ≤ S c := S_anti hc0 hcu
  have h0 : 0 ≤ P + (1 - lam) * S u := by nlinarith
  have hle : P + (1 - lam) * S u ≤ P + (1 - lam) * S c := by nlinarith
  have : (P + (1 - lam) * S u) ^ 3 ≤ (P + (1 - lam) * S c) ^ 3 := pow_le_pow_left₀ h0 hle 3
  nlinarith [sq_nonneg lam]

/-- **The sharp storm bound.** For `CN ≤ 100` the criterion at `CN = 100` (where `S = 0`) reads
`P²(P − 10(1 − λ)) ≤ λ²P³`, which is exactly `P(1 + λ) ≤ 10`, i.e. `P ≤ 10/(1 + λ)` inches. -/
theorem cond_at_100_iff {P lam : ℝ} (hP : 0 < P) (hl1 : lam < 1) :
    P ^ 2 * (P - 10 * (1 - lam)) ≤ lam ^ 2 * (P + (1 - lam) * S 100) ^ 3 ↔ P * (1 + lam) ≤ 10 := by
  have hS : S 100 = 0 := by unfold S; norm_num
  rw [hS, mul_zero, add_zero]
  have key : lam ^ 2 * P ^ 3 - P ^ 2 * (P - 10 * (1 - lam)) = P ^ 2 * (1 - lam) * (10 - P * (1 + lam)) := by
    ring
  have hpos : 0 < P ^ 2 * (1 - lam) := by have : 0 < 1 - lam := by linarith
                                          positivity
  constructor
  · intro h
    by_contra! hc
    have : P ^ 2 * (1 - lam) * (10 - P * (1 + lam)) < 0 := mul_neg_of_pos_of_neg hpos (by linarith)
    linarith
  · intro h
    have : 0 ≤ P ^ 2 * (1 - lam) * (10 - P * (1 + lam)) := mul_nonneg hpos.le (by linarith)
    linarith

/-- The concavity criterion at `CN = 100` holds exactly when `P(1 + λ) > 10`. -/
theorem cond_neg_at_100_iff {P lam : ℝ} (hP : 0 < P) (hl1 : lam < 1) :
    lam ^ 2 * (P + (1 - lam) * S 100) ^ 3 < P ^ 2 * (P - 10 * (1 - lam)) ↔ 10 < P * (1 + lam) := by
  rw [← not_le, ← not_le, cond_at_100_iff hP hl1]

/-! ## The slope of runoff in CN, across the threshold -/

/-- The slope of runoff with respect to CN: 0 below the runoff threshold, `rCN'` above it. -/
noncomputable def dRunoffCN (P lam u : ℝ) : ℝ :=
  if (P + 10 * lam) * u ≤ 1000 * lam then 0 else rCN' P lam u

/-- At the runoff threshold the closed form `rCN` is 0. -/
theorem rCN_eq_zero_of_eq {P lam u : ℝ} (h : (P + 10 * lam) * u = 1000 * lam) :
    rCN P lam u = 0 := by
  unfold rCN; rw [h, sub_self]; simp

/-- **No kink at the threshold.** The slope `rCN'` is 0 at the CN where runoff starts. -/
theorem rCN'_eq_zero_of_eq {P lam u : ℝ} (hl1 : lam < 1) (hu : u ≠ 0) (hD : cnD P lam u ≠ 0)
    (h : (P + 10 * lam) * u = 1000 * lam) : rCN' P lam u = 0 := by
  rw [rCN'_eq hl1 hu hD, h, sub_self]; simp

/-- **Runoff is differentiable in CN.** For `P > 0`, `0 ≤ λ < 1` and any CN with `0 < CN` and
`cnD > 0`, runoff has slope `dRunoffCN` with respect to CN, including at the threshold. -/
theorem runoff_hasDerivAt_CN {P lam u : ℝ} (hP : 0 < P) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hu : 0 < u) (hD : 0 < cnD P lam u) :
    HasDerivAt (fun x => runoff P x lam) (dRunoffCN P lam u) u := by
  have hA : 0 < P + 10 * lam := by linarith
  have hDc : ContinuousAt (fun x => cnD P lam x) u := by unfold cnD; fun_prop
  have hDev : ∀ᶠ x in 𝓝 u, 0 < cnD P lam x := hDc.eventually (lt_mem_nhds hD)
  have hpos : ∀ᶠ x in 𝓝 u, 0 < x := eventually_gt_nhds hu
  rcases lt_trichotomy ((P + 10 * lam) * u) (1000 * lam) with hlt | heq | hgt
  · -- below the threshold: runoff is 0 nearby
    have hthr : ∀ᶠ x in 𝓝 u, (P + 10 * lam) * x < 1000 * lam := by
      have : ContinuousAt (fun x => (P + 10 * lam) * x) u := by fun_prop
      exact this.eventually (gt_mem_nhds hlt)
    have hd : dRunoffCN P lam u = 0 := by unfold dRunoffCN; rw [ite_eq_left hlt.le]
    rw [hd]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hthr, hpos] with x hx hx0 using runoff_eq_zero_CN hx0 hx.le
  · -- at the threshold: glue the two one-sided derivatives (both 0)
    have hd : dRunoffCN P lam u = 0 := by unfold dRunoffCN; rw [ite_eq_left heq.le]
    rw [hd]
    have hleft : HasDerivWithinAt (fun x => runoff P x lam) 0 (Iic u) u := by
      refine (hasDerivWithinAt_const u (Iic u) (0 : ℝ)).congr_of_eventuallyEq ?_
        (runoff_eq_zero_CN hu heq.le)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hpos] with x hx hx0
      have : (P + 10 * lam) * x ≤ (P + 10 * lam) * u :=
        mul_le_mul_of_nonneg_left (mem_Iic.mp hx) hA.le
      exact runoff_eq_zero_CN hx0 (by linarith)
    have hr := rCN_hasDerivAt (P := P) hl1 hu.ne' hD.ne'
    rw [rCN'_eq_zero_of_eq hl1 hu.ne' hD.ne' heq] at hr
    have hright : HasDerivWithinAt (fun x => runoff P x lam) 0 (Ici u) u := by
      refine hr.hasDerivWithinAt.congr_of_eventuallyEq ?_
        (by rw [runoff_eq_zero_CN hu heq.le, rCN_eq_zero_of_eq heq])
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hpos,
        mem_nhdsWithin_of_mem_nhds hDev] with x hx hx0 hxD
      rcases eq_or_lt_of_le (mem_Ici.mp hx) with hux | hux
      · subst hux; rw [runoff_eq_zero_CN hx0 heq.le, rCN_eq_zero_of_eq heq]
      · have : (P + 10 * lam) * u < (P + 10 * lam) * x := mul_lt_mul_of_pos_left hux hA
        exact runoff_eq_rCN hx0 hxD (by linarith)
    have hboth := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hboth
    exact hboth
  · -- above the threshold: runoff is rCN nearby
    have hthr : ∀ᶠ x in 𝓝 u, 1000 * lam < (P + 10 * lam) * x := by
      have : ContinuousAt (fun x => (P + 10 * lam) * x) u := by fun_prop
      exact this.eventually (lt_mem_nhds hgt)
    have hd : dRunoffCN P lam u = rCN' P lam u := by unfold dRunoffCN; rw [ite_eq_right (not_le.mpr hgt)]
    rw [hd]
    refine (rCN_hasDerivAt hl1 hu.ne' hD.ne').congr_of_eventuallyEq ?_
    filter_upwards [hthr, hpos, hDev] with x hx hx0 hxD using runoff_eq_rCN hx0 hxD hx

/-! ## Convexity of runoff in CN under the storm bound -/

/-- **The slope `rCN'` rises with CN** on `(0, b]` when the convexity criterion holds at `b`
(its derivative `rCN''` is non-negative there). -/
theorem rCN'_monotoneOn {P lam b : ℝ} (hP : 0 < P) (hl1 : lam < 1) (hb : b ≤ 100)
    (hc : P ^ 2 * (P - 10 * (1 - lam)) ≤ lam ^ 2 * (P + (1 - lam) * S b) ^ 3) :
    MonotoneOn (fun x => rCN' P lam x) (Ioc 0 b) := by
  have hder : ∀ x ∈ Ioc (0 : ℝ) b, HasDerivAt (fun x => rCN' P lam x) (rCN'' P lam x) x :=
    fun x hx => rCN'_hasDerivAt hl1 hx.1.ne' (cnD_pos hP hl1 hx.1 (hx.2.trans hb)).ne'
  apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 b)
  · exact fun x hx => (hder x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioc]
    exact fun x hx => (hder x (Ioo_subset_Ioc_self hx)).differentiableAt.differentiableWithinAt
  · rw [interior_Ioc]
    intro x hx
    rw [(hder x (Ioo_subset_Ioc_self hx)).deriv]
    exact rCN''_nonneg hP hl1 hx.1 (hx.2.le.trans hb) (cond_mono hP hl1 hx.1 hx.2.le hb hc)

/-- **The slope of runoff in CN never decreases** on `(0, b]` under the criterion at `b`:
it is 0 up to the threshold CN and then follows the rising `rCN'`, which starts at 0. -/
theorem dRunoffCN_monotoneOn {P lam b : ℝ} (hP : 0 < P) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hb : b ≤ 100)
    (hc : P ^ 2 * (P - 10 * (1 - lam)) ≤ lam ^ 2 * (P + (1 - lam) * S b) ^ 3) :
    MonotoneOn (fun x => dRunoffCN P lam x) (Ioc 0 b) := by
  have hmono := rCN'_monotoneOn hP hl1 hb hc
  have hA : 0 < P + 10 * lam := by linarith
  intro x hx y hy hxy
  simp only [dRunoffCN]
  by_cases hyt : (P + 10 * lam) * y ≤ 1000 * lam
  · have hxt : (P + 10 * lam) * x ≤ 1000 * lam :=
      le_trans (mul_le_mul_of_nonneg_left hxy hA.le) hyt
    rw [ite_eq_left hxt, ite_eq_left hyt]
  · rw [ite_eq_right hyt]
    by_cases hxt : (P + 10 * lam) * x ≤ 1000 * lam
    · rw [ite_eq_left hxt]
      set u0 := 1000 * lam / (P + 10 * lam) with hu0def
      have hu0 : (P + 10 * lam) * u0 = 1000 * lam := by rw [hu0def]; field_simp
      have hxu0 : x ≤ u0 := by rw [hu0def, le_div_iff₀ hA]; nlinarith
      have hu0y : u0 < y := by rw [hu0def, div_lt_iff₀ hA]; nlinarith [not_le.mp hyt]
      have hu0pos : 0 < u0 := lt_of_lt_of_le hx.1 hxu0
      have hu0mem : u0 ∈ Ioc 0 b := ⟨hu0pos, hu0y.le.trans hy.2⟩
      have h := hmono hu0mem hy hu0y.le
      have hD0 := cnD_pos (lam := lam) hP hl1 hu0pos (hu0mem.2.trans hb)
      simp only at h
      rwa [rCN'_eq_zero_of_eq hl1 hu0pos.ne' hD0.ne' hu0] at h
    · rw [ite_eq_right hxt]; exact hmono hx hy hxy

/-- **Runoff is convex in CN.** If the convexity criterion
`P²(P − 10(1 − λ)) ≤ λ²(P + (1 − λ)S(b))³` holds at the largest curve number `b ≤ 100`, then
CN ↦ runoff is convex on `(0, b]`. -/
theorem runoff_convexOn_CN {P lam b : ℝ} (hP : 0 < P) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hb : b ≤ 100)
    (hc : P ^ 2 * (P - 10 * (1 - lam)) ≤ lam ^ 2 * (P + (1 - lam) * S b) ^ 3) :
    ConvexOn ℝ (Ioc 0 b) (fun CN => runoff P CN lam) := by
  have hder : ∀ x ∈ Ioc (0 : ℝ) b,
      HasDerivAt (fun x => runoff P x lam) (dRunoffCN P lam x) x :=
    fun x hx => runoff_hasDerivAt_CN hP hl0 hl1 hx.1 (cnD_pos hP hl1 hx.1 (hx.2.trans hb))
  have hmono := dRunoffCN_monotoneOn hP hl0 hl1 hb hc
  apply MonotoneOn.convexOn_of_deriv (convex_Ioc 0 b)
  · exact fun x hx => (hder x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioc]
    exact fun x hx => (hder x (Ioo_subset_Ioc_self hx)).differentiableAt.differentiableWithinAt
  · rw [interior_Ioc]
    intro x hx y hy hxy
    rw [(hder x (Ioo_subset_Ioc_self hx)).deriv, (hder y (Ioo_subset_Ioc_self hy)).deriv]
    exact hmono (Ioo_subset_Ioc_self hx) (Ioo_subset_Ioc_self hy) hxy

/-- **Runoff is convex in CN for every storm up to `10/(1 + λ)` inches**, on all valid curve
numbers `(0, 100]`. -/
theorem runoff_convexOn_CN_of_le {P lam : ℝ} (hP : 0 < P) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hPb : P * (1 + lam) ≤ 10) : ConvexOn ℝ (Ioc 0 100) (fun CN => runoff P CN lam) :=
  runoff_convexOn_CN hP hl0 hl1 le_rfl ((cond_at_100_iff hP hl1).mpr hPb)

/-! ## Composite CN versus area-weighted runoff (Jensen's inequality) -/

/-- **Composite CN underestimates, general form.** For sub-areas with area fractions `wᵢ`
(non-negative, summing to 1) and curve numbers in `(0, b]`, if the convexity criterion holds at
`b`, runoff from the area-weighted CN is at most the area-weighted runoff. -/
theorem composite_CN_le_of_cond {ι : Type*} (t : Finset ι) (w CN : ι → ℝ) {P lam b : ℝ}
    (hP : 0 < P) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hb : b ≤ 100)
    (hc : P ^ 2 * (P - 10 * (1 - lam)) ≤ lam ^ 2 * (P + (1 - lam) * S b) ^ 3)
    (hw0 : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1) (hCN : ∀ i ∈ t, CN i ∈ Ioc 0 b) :
    runoff P (∑ i ∈ t, w i * CN i) lam ≤ ∑ i ∈ t, w i * runoff P (CN i) lam := by
  have := (runoff_convexOn_CN hP hl0 hl1 hb hc).map_sum_le hw0 hw1 hCN
  simpa only [smul_eq_mul] using this

/-- **Headline (Step 7b).** For every storm `P ≤ 10/(1 + λ)` inches (8.33 in at λ = 0.20),
the composite (area-weighted) CN never gives more runoff than computing runoff for each
sub-area and area-weighting it, whatever the number of sub-areas, their area fractions and
their curve numbers in `(0, 100]`. -/
theorem composite_CN_le {ι : Type*} (t : Finset ι) (w CN : ι → ℝ) {P lam : ℝ}
    (hP : 0 < P) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hPb : P * (1 + lam) ≤ 10)
    (hw0 : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1) (hCN : ∀ i ∈ t, CN i ∈ Ioc 0 100) :
    runoff P (∑ i ∈ t, w i * CN i) lam ≤ ∑ i ∈ t, w i * runoff P (CN i) lam :=
  composite_CN_le_of_cond t w CN hP hl0 hl1 le_rfl ((cond_at_100_iff hP hl1).mpr hPb) hw0 hw1 hCN

/-- Two sub-areas with area fractions `w` and `1 − w`: for `P ≤ 10/(1 + λ)` inches the
composite CN gives at most the area-weighted runoff. -/
theorem composite_CN_le_two {P lam w CN₁ CN₂ : ℝ} (hP : 0 < P) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hPb : P * (1 + lam) ≤ 10) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (h1 : CN₁ ∈ Ioc 0 100)
    (h2 : CN₂ ∈ Ioc 0 100) :
    runoff P (w * CN₁ + (1 - w) * CN₂) lam ≤ w * runoff P CN₁ lam + (1 - w) * runoff P CN₂ lam := by
  have := (runoff_convexOn_CN_of_le hP hl0 hl1 hPb).2 h1 h2 hw0 (by linarith : (0 : ℝ) ≤ 1 - w)
    (by ring)
  simpa only [smul_eq_mul] using this

/-! ## Above the bound the composite CN can overestimate -/

/-- **Runoff is strictly concave in CN near CN = 100 in big storms.** If at a curve number `c`
runoff has begun and the concavity criterion `λ²(P + (1 − λ)S(c))³ < P²(P − 10(1 − λ))` holds,
then runoff is strictly concave in CN on `[c, 100]`. -/
theorem runoff_strictConcaveOn_CN {P lam c : ℝ} (hP : 0 < P) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hc0 : 0 < c) (hthr : 1000 * lam < (P + 10 * lam) * c)
    (hc : lam ^ 2 * (P + (1 - lam) * S c) ^ 3 < P ^ 2 * (P - 10 * (1 - lam))) :
    StrictConcaveOn ℝ (Icc c 100) (fun CN => runoff P CN lam) := by
  have hA : 0 < P + 10 * lam := by linarith
  have hmem : ∀ x ∈ Icc c 100, 0 < x ∧ 0 < cnD P lam x ∧ 1000 * lam < (P + 10 * lam) * x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hc0 hx.1
    refine ⟨hx0, cnD_pos hP hl1 hx0 hx.2, ?_⟩
    have : (P + 10 * lam) * c ≤ (P + 10 * lam) * x := mul_le_mul_of_nonneg_left hx.1 hA.le
    linarith
  have hder : ∀ x ∈ Icc c 100, HasDerivAt (fun x => runoff P x lam) (rCN' P lam x) x := by
    intro x hx
    obtain ⟨hx0, hxD, hxt⟩ := hmem x hx
    have h := runoff_hasDerivAt_CN hP hl0 hl1 hx0 hxD
    rwa [dRunoffCN, ite_eq_right (not_le.mpr hxt)] at h
  have hder2 : ∀ x ∈ Icc c 100, HasDerivAt (fun x => rCN' P lam x) (rCN'' P lam x) x :=
    fun x hx => rCN'_hasDerivAt hl1 (hmem x hx).1.ne' (hmem x hx).2.1.ne'
  have hanti : StrictAntiOn (fun x => rCN' P lam x) (Icc c 100) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc c 100)
    · exact fun x hx => (hder2 x hx).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hder2 x (Ioo_subset_Icc_self hx)).deriv]
      exact rCN''_neg hP hl1 (lt_trans hc0 hx.1) hx.2.le
        (cond_neg_mono hP hl1 hc0 hx.1.le hx.2.le hc)
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc c 100)
  · exact fun x hx => (hder x hx).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hder x (Ioo_subset_Icc_self hx)).deriv, (hder y (Ioo_subset_Icc_self hy)).deriv]
    exact hanti (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy

/-- **The storm bound is sharp.** For every storm `P > 10/(1 + λ)` inches there are two curve
numbers `CN₁ < CN₂ ≤ 100` for which, with equal areas, the composite CN gives strictly more
runoff than averaging the two runoff depths. -/
theorem composite_CN_gt_exists {P lam : ℝ} (hP : 0 < P) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hPb : 10 < P * (1 + lam)) :
    ∃ CN₁ CN₂ : ℝ, 0 < CN₁ ∧ CN₁ < CN₂ ∧ CN₂ ≤ 100 ∧
      (runoff P CN₁ lam + runoff P CN₂ lam) / 2 < runoff P ((CN₁ + CN₂) / 2) lam := by
  have h100 := (cond_neg_at_100_iff hP hl1).mpr hPb
  have hcont : ContinuousAt (fun c => lam ^ 2 * (P + (1 - lam) * S c) ^ 3) 100 := by
    unfold S
    have : ContinuousAt (fun c : ℝ => 1000 / c) 100 :=
      continuousAt_const.div continuousAt_id (by norm_num)
    fun_prop
  have ev1 : ∀ᶠ c in 𝓝 (100 : ℝ),
      lam ^ 2 * (P + (1 - lam) * S c) ^ 3 < P ^ 2 * (P - 10 * (1 - lam)) :=
    hcont.eventually (gt_mem_nhds h100)
  have ev2 : ∀ᶠ c in 𝓝 (100 : ℝ), 1000 * lam < (P + 10 * lam) * c := by
    have : ContinuousAt (fun c : ℝ => (P + 10 * lam) * c) 100 := by fun_prop
    exact this.eventually (lt_mem_nhds (by linarith))
  have ev3 : ∀ᶠ c in 𝓝 (100 : ℝ), 0 < c := eventually_gt_nhds (by norm_num)
  obtain ⟨c, ⟨⟨h1, h2⟩, h3⟩, hc⟩ :=
    ((((ev1.and ev2).and ev3).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Iio (100 : ℝ) ∈ 𝓝[<] 100)).exists
  have hc' : c < 100 := hc
  refine ⟨c, 100, h3, hc', le_rfl, ?_⟩
  have hsc := runoff_strictConcaveOn_CN hP hl0 hl1 h3 h2 h1
  have := hsc.2 (left_mem_Icc.mpr hc'.le) (right_mem_Icc.mpr hc'.le) hc'.ne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at this
  have e : 1 / 2 * c + 1 / 2 * 100 = (c + 100) / 2 := by ring
  rw [e] at this
  linarith

/-! ## Large storms: the composite CN always overestimates eventually -/

/-- In very large storms, runoff from curve number `CN` approaches `P − (1 + λ)·S(CN)`. -/
theorem runoff_asymptote_CN {lam CN : ℝ} (h0 : 0 < CN) (h100 : CN ≤ 100) :
    Tendsto (fun P => runoff P CN lam - (P - (1 + lam) * S CN)) atTop (𝓝 0) := by
  refine (Q_asymptote (lam := lam) (S_nonneg h0 h100)).congr fun P => ?_
  unfold runoff Ia
  ring

/-- **Large-storm limit of the composite-CN error.** For any sub-areas with fractions `wᵢ` and
curve numbers in `(0, 100]`, (composite-CN runoff) − (area-weighted runoff) tends to
`(1 + λ)·(Σ wᵢ S(CNᵢ) − S(Σ wᵢ CNᵢ))` as `P → ∞`. -/
theorem composite_bias_tendsto {ι : Type*} (t : Finset ι) (w CN : ι → ℝ) (lam : ℝ)
    (hw0 : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1) (hCN : ∀ i ∈ t, CN i ∈ Ioc 0 100) :
    Tendsto (fun P => runoff P (∑ i ∈ t, w i * CN i) lam - ∑ i ∈ t, w i * runoff P (CN i) lam)
      atTop (𝓝 ((1 + lam) * (∑ i ∈ t, w i * S (CN i) - S (∑ i ∈ t, w i * CN i)))) := by
  have hc : ∑ i ∈ t, w i * CN i ∈ Ioc (0 : ℝ) 100 := by
    have := (convex_Ioc (0 : ℝ) 100).sum_mem hw0 hw1 hCN
    simpa only [smul_eq_mul] using this
  have h0 := runoff_asymptote_CN (lam := lam) hc.1 hc.2
  have hs : Tendsto (fun P => ∑ i ∈ t, w i * (runoff P (CN i) lam - (P - (1 + lam) * S (CN i))))
      atTop (𝓝 (∑ i ∈ t, w i * 0)) :=
    tendsto_finsetSum t fun i hi => (runoff_asymptote_CN (hCN i hi).1 (hCN i hi).2).const_mul (w i)
  simp only [mul_zero, Finset.sum_const_zero] at hs
  have := (h0.sub hs).add_const ((1 + lam) * (∑ i ∈ t, w i * S (CN i) - S (∑ i ∈ t, w i * CN i)))
  simp only [sub_zero, zero_add] at this
  refine this.congr fun P => ?_
  have e : ∑ i ∈ t, w i * (runoff P (CN i) lam - (P - (1 + lam) * S (CN i))) =
      ∑ i ∈ t, w i * runoff P (CN i) lam - P * ∑ i ∈ t, w i +
        (1 + lam) * ∑ i ∈ t, w i * S (CN i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, hw1]
  ring

/-- **`S` is strictly convex in CN.** Averaging two different curve numbers gives a smaller
retention than averaging their retentions: `S(w·a + (1−w)·b) < w·S(a) + (1−w)·S(b)`. -/
theorem S_lt_weighted {a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hw0 : 0 < w)
    (hw1 : w < 1) : S (w * a + (1 - w) * b) < w * S a + (1 - w) * S b := by
  have h1w : 0 < 1 - w := by linarith
  have hm : 0 < w * a + (1 - w) * b := by positivity
  have key : w * S a + (1 - w) * S b - S (w * a + (1 - w) * b) =
      1000 * w * (1 - w) * (a - b) ^ 2 / (a * b * (w * a + (1 - w) * b)) := by
    unfold S
    field_simp
    ring
  have hsq : 0 < (a - b) ^ 2 := by
    have : a - b ≠ 0 := sub_ne_zero.mpr hab
    positivity
  have : 0 < 1000 * w * (1 - w) * (a - b) ^ 2 / (a * b * (w * a + (1 - w) * b)) := by positivity
  linarith

/-- **Every non-uniform watershed flips in a large enough storm.** For two sub-areas with
different curve numbers in `(0, 100]` and area fractions `w`, `1 − w` (`0 < w < 1`), there is a
storm depth beyond which the composite CN gives strictly more runoff than area-weighting the
runoff. -/
theorem composite_CN_gt_large_storm {lam w a b : ℝ} (hl0 : 0 ≤ lam) (ha : a ∈ Ioc 0 100)
    (hb : b ∈ Ioc 0 100) (hab : a ≠ b) (hw0 : 0 < w) (hw1 : w < 1) :
    ∃ P₀, ∀ P ≥ P₀,
      w * runoff P a lam + (1 - w) * runoff P b lam < runoff P (w * a + (1 - w) * b) lam := by
  have h1w : 0 < 1 - w := by linarith
  have hm : w * a + (1 - w) * b ∈ Ioc (0 : ℝ) 100 :=
    ⟨by have := ha.1; have := hb.1; positivity, by nlinarith [ha.2, hb.2]⟩
  have L := ((runoff_asymptote_CN (lam := lam) hm.1 hm.2).sub
      (((runoff_asymptote_CN (lam := lam) ha.1 ha.2).const_mul w).add
        ((runoff_asymptote_CN (lam := lam) hb.1 hb.2).const_mul (1 - w)))).add_const
      ((1 + lam) * (w * S a + (1 - w) * S b - S (w * a + (1 - w) * b)))
  simp only [mul_zero, add_zero, sub_zero, zero_add] at L
  have hpos : 0 < (1 + lam) * (w * S a + (1 - w) * S b - S (w * a + (1 - w) * b)) := by
    have := S_lt_weighted ha.1 hb.1 hab hw0 hw1
    have : 0 < 1 + lam := by linarith
    apply mul_pos this
    linarith
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp (L.eventually (lt_mem_nhds hpos))
  refine ⟨P₀, fun P hP => ?_⟩
  have := hP₀ P hP
  linarith

/-! ## Worked examples (λ = 0.20) -/

/-- 20-inch storm, CN 70: runoff `4489/287 ≈ 15.64` in. -/
theorem runoff_20_70 : runoff 20 70 0.2 = 4489 / 287 := by
  unfold runoff
  rw [Q_eq_of_gt (by unfold Ia S; norm_num)]
  unfold Pe Ia S
  norm_num

/-- 20-inch storm, CN 40: runoff `289/32 ≈ 9.03` in. -/
theorem runoff_20_40 : runoff 20 40 0.2 = 289 / 32 := by
  unfold runoff
  rw [Q_eq_of_gt (by unfold Ia S; norm_num)]
  unfold Pe Ia S
  norm_num

/-- 20-inch storm, CN 100 (impervious): all 20 in runs off. -/
theorem runoff_20_100 : runoff 20 100 0.2 = 20 := by
  unfold runoff
  rw [Q_eq_of_gt (by unfold Ia S; norm_num)]
  unfold Pe Ia S
  norm_num

/-- **Counterexample.** Half CN 40, half CN 100, 20-inch storm: the composite CN 70 gives
15.64 in of runoff, the area-weighted runoff is only 14.52 in. -/
theorem composite_CN_counterexample :
    (runoff 20 40 0.2 + runoff 20 100 0.2) / 2 < runoff 20 ((40 + 100) / 2) 0.2 := by
  rw [show ((40 : ℝ) + 100) / 2 = 70 by norm_num, runoff_20_40, runoff_20_100, runoff_20_70]
  norm_num

/-- 12-inch storm, CN 60 (lawn): runoff `256/39 ≈ 6.56` in. -/
theorem runoff_12_60 : runoff 12 60 0.2 = 256 / 39 := by
  unfold runoff
  rw [Q_eq_of_gt (by unfold Ia S; norm_num)]
  unfold Pe Ia S
  norm_num

/-- 12-inch storm, CN 98 (pavement): runoff `85849/7301 ≈ 11.76` in. -/
theorem runoff_12_98 : runoff 12 98 0.2 = 85849 / 7301 := by
  unfold runoff
  rw [Q_eq_of_gt (by unfold Ia S; norm_num)]
  unfold Pe Ia S
  norm_num

/-- 12-inch storm, CN 79: runoff `22801/2449 ≈ 9.31` in. -/
theorem runoff_12_79 : runoff 12 79 0.2 = 22801 / 2449 := by
  unfold runoff
  rw [Q_eq_of_gt (by unfold Ia S; norm_num)]
  unfold Pe Ia S
  norm_num

/-- **A design-size counterexample.** Half lawn (CN 60), half pavement (CN 98), 12-inch storm:
the composite CN 79 gives 9.31 in of runoff, the area-weighted runoff is 9.16 in. -/
theorem composite_CN_counterexample_12 :
    (runoff 12 60 0.2 + runoff 12 98 0.2) / 2 < runoff 12 ((60 + 98) / 2) 0.2 := by
  rw [show ((60 : ℝ) + 98) / 2 = 79 by norm_num, runoff_12_60, runoff_12_98, runoff_12_79]
  norm_num

end NRCS
