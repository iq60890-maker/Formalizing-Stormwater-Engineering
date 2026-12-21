/-
Weirs and orifices — Step 5: the riser rating used by routing (Stage A, gap 4): no flow below the
crest, a bound on how fast the rating can change, dimensional consistency, and the barrel cap.

Sources:
* USDA-NRCS, NEH Part 650, Engineering Field Handbook, Chapter 3, Hydraulics (210-650-H,
  2nd Ed., July 2022): weir eq. 3-25 and orifice eq. 3-33 (Steps 1 and 2); pipe flow
  eq. 3-12, p. 650-3.20, `Q = a √(2 g H / (1 + K_m + K_p L))`, with the drop-inlet spillway
  example of §650.0304 H(5), pp. 650-3.20 to 3.21 (24-in concrete barrel, `K_m = 1.0`,
  `K_p = 0.0124`, `L = 100` ft, `H = 20` ft, "= 63 ft³/s").
* USDA-NRCS, NEH Part 630, Chapter 17 (Amend. 69, April 2014), Table 17-10: the conduit
  ("orifice #2") caps the total of a two-stage riser (Step 4, `twoStage`).

Step 4 proved the riser rule `min(weir, orifice)` with both heads measured from the crest. This
step turns it into the rating a solver can use.

1. **Below the crest there is no flow.** The head is `H = max(h − crest, 0)`. Mathlib happens to
   give 0 for `√` of a negative number and for a negative number to the power 3/2, so the formulas
   of Steps 1 and 2 already read 0 there over `ℝ`. A computer does not: `Float.sqrt (-1)` is NaN.
   The clamp makes the rule explicit, and the theorems are about the clamped formula.
2. **The riser rating never changes faster than `(3/2) C_w L √h*`.** An orifice alone has an
   infinite slope at zero head (`√h`), so a small error in level can give a large error in flow.
   Under the min rule the weir governs near the crest, and at the change of control `h*` the weir
   slope is `(3/2) C_w L √h*` while the orifice slope is only a third of that. This is the
   constant the solver's error bound uses (gap 2).
3. **Dimensional consistency** without a units library: scaling every length by `λ` and time by
   `τ` scales each discharge formula by `λ³/τ`, the units of discharge, provided the coefficients
   carry their units: `C_d` and `K_m` none, `K_p` per unit length, `C_w` length^½ per time. So
   `C_w = 3.33` is a US-unit number, about 1.84 in SI.
4. **The barrel cap** (EFH eq. 3-12): at high levels the outlet pipe flowing full can pass less
   than the riser inlet; the rating is then the smaller of the two, as in NEH Table 17-10.

The executable form (`riserRate`, `pipeRate`) is written once for any number type with a square
root, and is proved equal to the real-number formulas. No theorem here applies to Float.

Engineering assumptions that stay assumptions (not proved, and not provable here): the change
from weir to orifice control is sharp (in reality there is a transition band where the flow is
below both formulas, so the min rule overestimates there); the outfall is free (no tailwater);
`C_w`, `C_d`, `K_m`, `K_p` are constants; the orifice head is measured from the crest, which fits
a horizontal opening at the riser top (a vertical side orifice needs the head to its centroid).

Units: any consistent units.
-/
import StormwaterLean.Outlets.Stages

namespace Outlets

open Real Set

/-! ## No flow below the crest -/

/-- **Head above the crest**, never negative: `H = max(h − crest, 0)`. -/
def headAbove (crest h : ℝ) : ℝ := max (h - crest) 0

/-- The head above the crest is never negative. -/
theorem headAbove_nonneg (crest h : ℝ) : 0 ≤ headAbove crest h := le_max_right _ _

/-- At or below the crest the head is zero. -/
theorem headAbove_of_le {crest h : ℝ} (hh : h ≤ crest) : headAbove crest h = 0 :=
  max_eq_right (by linarith)

/-- Above the crest the head is the height above it. -/
theorem headAbove_of_ge {crest h : ℝ} (hh : crest ≤ h) : headAbove crest h = h - crest :=
  max_eq_left (by linarith)

/-- The head rises with the water level. -/
theorem headAbove_monotone (crest : ℝ) : Monotone (headAbove crest) :=
  fun _ _ hxy => max_le_max (by linarith) le_rfl

/-- The head is continuous in the water level. -/
theorem headAbove_continuous (crest : ℝ) : Continuous (headAbove crest) := by
  unfold headAbove; fun_prop

/-- A change in water level changes the head by at most as much. -/
theorem abs_headAbove_sub_le (crest h h' : ℝ) :
    |headAbove crest h - headAbove crest h'| ≤ |h - h'| := by
  unfold headAbove
  have := abs_max_sub_max_le_max (h - crest) 0 (h' - crest) 0
  simp only [sub_self, abs_zero] at this
  rw [show h - crest - (h' - crest) = h - h' by ring] at this
  exact this.trans (max_le le_rfl (abs_nonneg _))

/-- **Riser rating at water level `h`**: the smaller of the weir and orifice capacities, both
under the head above the crest. -/
noncomputable def riserQ (Cw L Cd a g crest h : ℝ) : ℝ :=
  control (weirQ Cw L) (orificeQ Cd a g) (headAbove crest h)

/-- **No flow at or below the crest.** -/
theorem riserQ_of_le {Cw L Cd a g crest h : ℝ} (hh : h ≤ crest) :
    riserQ Cw L Cd a g crest h = 0 := by
  simp [riserQ, headAbove_of_le hh, control, weirQ_zero, orificeQ_zero]

/-- The riser never passes negative flow. -/
theorem riserQ_nonneg {Cw L Cd a g : ℝ} (hC : 0 ≤ Cw) (hL : 0 ≤ L) (hCd : 0 ≤ Cd) (ha : 0 ≤ a)
    (crest h : ℝ) : 0 ≤ riserQ Cw L Cd a g crest h :=
  control_nonneg (weirQ_nonneg hC hL (headAbove_nonneg _ _)) (orificeQ_nonneg hCd ha _ _)

/-- **The rating rises with the water level**, at every level, below the crest included. -/
theorem riserQ_monotone {Cw L Cd a g : ℝ} (hC : 0 < Cw) (hL : 0 < L) (hCd : 0 < Cd)
    (ha : 0 < a) (hg : 0 < g) (crest : ℝ) : Monotone (riserQ Cw L Cd a g crest) :=
  fun _ _ hxy => (control_riser_strictMonoOn hC hL hCd ha hg).monotoneOn
    (headAbove_nonneg _ _) (headAbove_nonneg _ _) (headAbove_monotone crest hxy)

/-- **The rating has no jumps**, at every level, the crest included. -/
theorem riserQ_continuous (Cw L Cd a g crest : ℝ) : Continuous (riserQ Cw L Cd a g crest) := by
  rw [← continuousOn_univ]
  exact (control_riser_continuousOn Cw L Cd a g).comp (headAbove_continuous crest).continuousOn
    fun h _ => headAbove_nonneg crest h

/-! ## How fast the riser rating can change -/

/-- The transition head of a riser with positive coefficients is positive. -/
theorem transitionHead_pos {Cw L Cd a g : ℝ} (hC : 0 < Cw) (hL : 0 < L) (hCd : 0 < Cd)
    (ha : 0 < a) (hg : 0 < g) : 0 < transitionHead Cw L Cd a g := by
  unfold transitionHead
  have : 0 < √(2 * g) := Real.sqrt_pos.2 (by positivity)
  positivity

/-- At the transition head `h*` the orifice constant equals `C_w L h*`:
`C_d a √(2g) = C_w L h*`. -/
theorem orifice_const_eq {Cw L Cd a g : ℝ} (hC : 0 < Cw) (hL : 0 < L) :
    Cd * a * √(2 * g) = Cw * L * transitionHead Cw L Cd a g := by
  unfold transitionHead; field_simp

/-- Weir flow written with a square root: `C_w L H^{3/2} = C_w L H √H` for `H ≥ 0`. -/
theorem weirQ_eq_sqrt {Cw L H : ℝ} (hH : 0 ≤ H) : weirQ Cw L H = Cw * L * (H * √H) := by
  rw [weirQ, rpow_three_halves hH]

/-- Orifice flow with the constant split off: `C_d a √(2gh) = C_d a √(2g) √h` (`g ≥ 0`). -/
theorem orificeQ_eq_sqrt {Cd a g h : ℝ} (hg : 0 ≤ g) : orificeQ Cd a g h = Cd * a * √(2 * g) * √h := by
  rw [orificeQ, Real.sqrt_mul (by positivity)]; ring

/-- Below the transition head the weir governs, including at zero head. -/
theorem control_eq_weir {Cw L Cd a g h : ℝ} (hC : 0 < Cw) (hL : 0 < L) (hg : 0 < g) (h0 : 0 ≤ h) (hh : h ≤ transitionHead Cw L Cd a g) :
    control (weirQ Cw L) (orificeQ Cd a g) h = weirQ Cw L h := by
  rcases h0.lt_or_eq with hpos | rfl
  · exact (control_riser hC hL hg.le hpos).1 hh
  · simp [control, weirQ_zero, orificeQ_zero]

/-- On `[0, h*]` the weir rises by at most `(3/2) C_w L √h*` per unit of head. -/
theorem weirQ_sub_le {Cw L x y m : ℝ} (hCL : 0 < Cw * L) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hym : √y ≤ m) : weirQ Cw L y - weirQ Cw L x ≤ 3 / 2 * Cw * L * m * (y - x) := by
  rw [weirQ_eq_sqrt (hx.trans hxy), weirQ_eq_sqrt hx]
  set s := √x with hs
  set t := √y with ht
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hst : s ≤ t := Real.sqrt_le_sqrt hxy
  have hx' : x = s ^ 2 := (Real.sq_sqrt hx).symm
  have hy' : y = t ^ 2 := (Real.sq_sqrt (hx.trans hxy)).symm
  rw [hx', hy']
  have key : t ^ 2 * t - s ^ 2 * s ≤ 3 / 2 * m * (t ^ 2 - s ^ 2) := by
    have h1 : 0 ≤ (t - s) * ((m - t) * (t + s)) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    have h2 : 0 ≤ (t - s) * ((t - s) * (t + 2 * s)) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    nlinarith
  have := mul_le_mul_of_nonneg_left key hCL.le
  nlinarith

/-- Above `h*` the orifice rises by at most `(1/2) C_w L √h*` per unit of head. -/
theorem orificeQ_sub_le {Cw L Cd a g x y : ℝ} (hC : 0 < Cw) (hL : 0 < L) (hCd : 0 < Cd)
    (ha : 0 < a) (hg : 0 < g) (hx : transitionHead Cw L Cd a g ≤ x) (hxy : x ≤ y) :
    orificeQ Cd a g y - orificeQ Cd a g x ≤
      1 / 2 * Cw * L * √(transitionHead Cw L Cd a g) * (y - x) := by
  have hT := transitionHead_pos hC hL hCd ha hg
  set T := transitionHead Cw L Cd a g with hTdef
  rw [orificeQ_eq_sqrt hg.le, orificeQ_eq_sqrt hg.le, orifice_const_eq hC hL, ← hTdef]
  set m := √T
  set s := √x
  set t := √y
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hms : m ≤ s := Real.sqrt_le_sqrt hx
  have hst : s ≤ t := Real.sqrt_le_sqrt hxy
  have hT' : T = m ^ 2 := (Real.sq_sqrt hT.le).symm
  have hx' : x = s ^ 2 := (Real.sq_sqrt (hT.le.trans hx)).symm
  have hy' : y = t ^ 2 := (Real.sq_sqrt (hT.le.trans (hx.trans hxy))).symm
  rw [hT', hx', hy']
  have key : m ^ 2 * (t - s) ≤ 1 / 2 * m * (t ^ 2 - s ^ 2) := by
    have : 0 ≤ (t - s) * (m * ((t + s) - 2 * m)) :=
      mul_nonneg (by linarith) (mul_nonneg hm0 (by linarith))
    nlinarith
  have hCL : 0 < Cw * L := mul_pos hC hL
  have := mul_le_mul_of_nonneg_left key hCL.le
  nlinarith

/-- **Steepness bound for the riser** (heads `0 ≤ x ≤ y`): the governing flow rises by at most
`(3/2) C_w L √h*` per unit of head. -/
theorem control_riser_sub_le {Cw L Cd a g x y : ℝ} (hC : 0 < Cw) (hL : 0 < L) (hCd : 0 < Cd)
    (ha : 0 < a) (hg : 0 < g) (hx : 0 ≤ x) (hxy : x ≤ y) :
    control (weirQ Cw L) (orificeQ Cd a g) y - control (weirQ Cw L) (orificeQ Cd a g) x ≤
      3 / 2 * Cw * L * √(transitionHead Cw L Cd a g) * (y - x) := by
  have hT := transitionHead_pos hC hL hCd ha hg
  set T := transitionHead Cw L Cd a g with hTdef
  have hCL : 0 < Cw * L := mul_pos hC hL
  have hK : 0 ≤ Cw * L * √T := mul_nonneg hCL.le (Real.sqrt_nonneg _)
  -- weir part on [0, T], orifice part on [T, ∞)
  have hw : ∀ u v, 0 ≤ u → u ≤ v → v ≤ T →
      control (weirQ Cw L) (orificeQ Cd a g) v - control (weirQ Cw L) (orificeQ Cd a g) u ≤
        3 / 2 * Cw * L * √T * (v - u) := by
    intro u v hu huv hvT
    rw [control_eq_weir hC hL hg (hu.trans huv) hvT,
      control_eq_weir hC hL hg hu (huv.trans hvT)]
    exact weirQ_sub_le hCL hu huv (Real.sqrt_le_sqrt hvT)
  have ho : ∀ u v, T ≤ u → u ≤ v →
      control (weirQ Cw L) (orificeQ Cd a g) v - control (weirQ Cw L) (orificeQ Cd a g) u ≤
        3 / 2 * Cw * L * √T * (v - u) := by
    intro u v hu huv
    rw [(control_riser hC hL hg.le (hT.trans_le (hu.trans huv))).2 (hu.trans huv),
      (control_riser hC hL hg.le (hT.trans_le hu)).2 hu]
    have := orificeQ_sub_le hC hL hCd ha hg hu huv
    nlinarith [mul_nonneg hK (sub_nonneg.2 huv)]
  rcases le_total y T with hyT | hTy
  · exact hw x y hx hxy hyT
  · rcases le_total x T with hxT | hTx
    · have h1 := hw x T hx hxT le_rfl
      have h2 := ho T y le_rfl hTy
      linarith
    · exact ho x y hTx hxy

/-- **Lipschitz bound for the riser rating**, at every water level: readings at `h` and `h'`
differ by at most `(3/2) C_w L √h* · |h − h'|`. A level error of `δ` therefore gives a flow error
of at most `(3/2) C_w L √h* δ`, with no square-root blow-up at the crest. -/
theorem riserQ_lipschitz {Cw L Cd a g : ℝ} (hC : 0 < Cw) (hL : 0 < L) (hCd : 0 < Cd)
    (ha : 0 < a) (hg : 0 < g) (crest h h' : ℝ) :
    |riserQ Cw L Cd a g crest h - riserQ Cw L Cd a g crest h'| ≤
      3 / 2 * Cw * L * √(transitionHead Cw L Cd a g) * |h - h'| := by
  have hK : 0 ≤ 3 / 2 * Cw * L * √(transitionHead Cw L Cd a g) := by
    have := Real.sqrt_nonneg (transitionHead Cw L Cd a g); positivity
  have hmono := control_riser_strictMonoOn hC hL hCd ha hg
  set u := headAbove crest h
  set v := headAbove crest h'
  have hu : 0 ≤ u := headAbove_nonneg _ _
  have hv : 0 ≤ v := headAbove_nonneg _ _
  have huv : |u - v| ≤ |h - h'| := abs_headAbove_sub_le crest h h'
  unfold riserQ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left huv hK)
  rcases le_total u v with hle | hle
  · have h1 := control_riser_sub_le hC hL hCd ha hg hu hle
    have h2 := hmono.monotoneOn hu hv hle
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have h1 := control_riser_sub_le hC hL hCd ha hg hv hle
    have h2 := hmono.monotoneOn hv hu hle
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

/-! ## Dimensional consistency -/

/-- **Orifice equation is dimensionally consistent**: with lengths scaled by `λ` and time by `τ`
(area by `λ²`, `g` by `λ/τ²`, head by `λ`; `C_d` unitless), discharge scales by `λ³/τ`. -/
theorem orificeQ_units {lam tau : ℝ} (hl : 0 < lam) (ht : 0 < tau) (Cd a g h : ℝ) :
    orificeQ Cd (lam ^ 2 * a) (lam / tau ^ 2 * g) (lam * h) = lam ^ 3 / tau * orificeQ Cd a g h := by
  unfold orificeQ
  have : 2 * (lam / tau ^ 2 * g) * (lam * h) = (lam / tau) ^ 2 * (2 * g * h) := by
    field_simp
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  field_simp

/-- **Weir equation is dimensionally consistent** when `C_w` carries units of length^½ per
time: with `C_w` scaled by `√λ/τ`, crest length and head by `λ`, discharge scales by `λ³/τ`. -/
theorem weirQ_units {lam tau : ℝ} (hl : 0 < lam) (ht : 0 < tau) (Cw L : ℝ) {H : ℝ}
    (hH : 0 ≤ H) :
    weirQ (√lam / tau * Cw) (lam * L) (lam * H) = lam ^ 3 / tau * weirQ Cw L H := by
  rw [weirQ_eq_sqrt (by positivity), weirQ_eq_sqrt hH, Real.sqrt_mul hl.le]
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 ≤ r ∧ lam = r ^ 2 := ⟨√lam, Real.sqrt_nonneg _, (Real.sq_sqrt hl.le).symm⟩
  rw [Real.sqrt_sq hr]
  field_simp

/-- **Why `C_w` has units**: the weir coefficient `(2/3) C_d √(2g)` scales by `√λ/τ` when `g`
scales by `λ/τ²`, so a value such as 3.33 depends on the unit system. -/
theorem weirCoeff_units {lam tau : ℝ} (hl : 0 < lam) (ht : 0 < tau) (Cd g : ℝ) : weirCoeff Cd (lam / tau ^ 2 * g) = √lam / tau * weirCoeff Cd g := by
  unfold weirCoeff
  have : 2 * (lam / tau ^ 2 * g) = (√lam / tau) ^ 2 * (2 * g) := by
    rw [div_pow, Real.sq_sqrt hl.le]; ring
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring

/-- **US to SI**: a weir coefficient of 3.33 ft^½/s is between 1.838 and 1.839 m^½/s
(1 ft = 0.3048 m, so multiply by `√0.3048`). -/
theorem weirCoeff_333_SI : 1.838 < 3.33 * √(0.3048 : ℝ) ∧ 3.33 * √(0.3048 : ℝ) < 1.839 := by
  have h1 : (0.55208 : ℝ) < √0.3048 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √(0.3048 : ℝ) < 0.55209 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> nlinarith

/-! ## The barrel cap: full pipe flow -/

/-- **Full pipe flow** (EFH eq. 3-12): `Q = a √(2 g H / (1 + K_m + K_p L))` for barrel area `a`,
head `H` (pool to outlet), minor-loss coefficient `K_m`, friction coefficient `K_p` and length
`L`. -/
noncomputable def pipeQ (a g Km Kp L H : ℝ) : ℝ := a * √(2 * g * H / (1 + Km + Kp * L))

/-- No head, no pipe flow. -/
theorem pipeQ_zero (a g Km Kp L : ℝ) : pipeQ a g Km Kp L 0 = 0 := by simp [pipeQ]

/-- Pipe flow is never negative. -/
theorem pipeQ_nonneg {a : ℝ} (ha : 0 ≤ a) (g Km Kp L H : ℝ) : 0 ≤ pipeQ a g Km Kp L H := by
  unfold pipeQ; positivity

/-- **More head, more pipe flow** (losses `1 + K_m + K_p L > 0`). -/
theorem pipeQ_monotone {a g Km Kp L : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (hK : 0 < 1 + Km + Kp * L) :
    Monotone (pipeQ a g Km Kp L) := by
  intro x y hxy
  unfold pipeQ
  apply mul_le_mul_of_nonneg_left _ ha
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ hK.le
  nlinarith

/-- Pipe flow is continuous in head. -/
theorem pipeQ_continuous (a g Km Kp L : ℝ) :
    Continuous (pipeQ a g Km Kp L) := by
  unfold pipeQ
  exact continuous_const.mul ((continuous_const.mul continuous_id).div_const _).sqrt

/-- **Pipe flow is dimensionally consistent** (`K_m` unitless, `K_p` per unit length). -/
theorem pipeQ_units {lam tau : ℝ} (hl : 0 < lam) (ht : 0 < tau) (a Km Kp L g H : ℝ)
    (hK : 0 < 1 + Km + Kp * L) :
    pipeQ (lam ^ 2 * a) (lam / tau ^ 2 * g) Km (Kp / lam) (lam * L) (lam * H) =
      lam ^ 3 / tau * pipeQ a g Km Kp L H := by
  unfold pipeQ
  have hK' : 1 + Km + Kp / lam * (lam * L) = 1 + Km + Kp * L := by field_simp
  rw [hK']
  have : 2 * (lam / tau ^ 2 * g) * (lam * H) / (1 + Km + Kp * L) =
      (lam / tau) ^ 2 * (2 * g * H / (1 + Km + Kp * L)) := by field_simp
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  field_simp

/-- **EFH drop-inlet spillway example** (pp. 650-3.20 to 3.21): `a = 3.14` ft², `g = 32.2`,
`K_m = 1.0`, `K_p = 0.0124`, `L = 100` ft, `H = 20` ft give between 62.5 and 62.7 ft³/s, which
the handbook prints as 63. -/
theorem efh_drop_inlet : 62.5 < pipeQ 3.14 32.2 1 0.0124 100 20 ∧
    pipeQ 3.14 32.2 1 0.0124 100 20 < 62.7 := by
  unfold pipeQ
  have he : 2 * (32.2 : ℝ) * 20 / (1 + 1 + 0.0124 * 100) = 1288 / 3.24 := by norm_num
  rw [he]
  have h1 : (19.937 : ℝ) < √(1288 / 3.24) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √(1288 / 3.24 : ℝ) < 19.94 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> nlinarith

/-- **Riser with barrel**: the smaller of the riser rating and full pipe flow under the head
from the pool to the barrel outlet (`outlet`). -/
noncomputable def riserBarrelQ (Cw L Cd a g crest ab Km Kp Lb outlet h : ℝ) : ℝ :=
  min (riserQ Cw L Cd a g crest h) (pipeQ ab g Km Kp Lb (headAbove outlet h))

/-- With a barrel, still no flow at or below the crest. -/
theorem riserBarrelQ_of_le {Cw L Cd a g crest ab Km Kp Lb outlet h : ℝ} (hab : 0 ≤ ab)
    (hh : h ≤ crest) : riserBarrelQ Cw L Cd a g crest ab Km Kp Lb outlet h = 0 := by
  unfold riserBarrelQ
  rw [riserQ_of_le hh]
  exact min_eq_left (pipeQ_nonneg hab _ _ _ _ _)

/-- With a barrel, the flow is never negative. -/
theorem riserBarrelQ_nonneg {Cw L Cd a g ab : ℝ} (hC : 0 ≤ Cw) (hL : 0 ≤ L) (hCd : 0 ≤ Cd)
    (ha : 0 ≤ a) (hab : 0 ≤ ab) (crest Km Kp Lb outlet h : ℝ) :
    0 ≤ riserBarrelQ Cw L Cd a g crest ab Km Kp Lb outlet h :=
  le_min (riserQ_nonneg hC hL hCd ha _ _) (pipeQ_nonneg hab _ _ _ _ _)

/-- With a barrel, the flow is never more than the barrel or the riser can pass. -/
theorem riserBarrelQ_le (Cw L Cd a g crest ab Km Kp Lb outlet h : ℝ) :
    riserBarrelQ Cw L Cd a g crest ab Km Kp Lb outlet h ≤ riserQ Cw L Cd a g crest h ∧
      riserBarrelQ Cw L Cd a g crest ab Km Kp Lb outlet h ≤
        pipeQ ab g Km Kp Lb (headAbove outlet h) :=
  ⟨min_le_left _ _, min_le_right _ _⟩

/-- **With a barrel, the rating still rises with the water level.** -/
theorem riserBarrelQ_monotone {Cw L Cd a g ab Km Kp Lb : ℝ} (hC : 0 < Cw) (hL : 0 < L)
    (hCd : 0 < Cd) (ha : 0 < a) (hg : 0 < g) (hab : 0 ≤ ab) (hK : 0 < 1 + Km + Kp * Lb)
    (crest outlet : ℝ) :
    Monotone (riserBarrelQ Cw L Cd a g crest ab Km Kp Lb outlet) :=
  fun _ _ hxy => min_le_min (riserQ_monotone hC hL hCd ha hg crest hxy)
    (pipeQ_monotone hab hg.le hK (headAbove_monotone outlet hxy))

/-- **With a barrel, the rating still has no jumps.** -/
theorem riserBarrelQ_continuous (Cw L Cd a g ab Km Kp Lb crest outlet : ℝ) : Continuous (riserBarrelQ Cw L Cd a g crest ab Km Kp Lb outlet) :=
  (riserQ_continuous Cw L Cd a g crest).min
    ((pipeQ_continuous _ _ _ _ _).comp (headAbove_continuous outlet))

/-! ## The executable form (any number type with a square root) -/

/-- A square root on a number type: `Real.sqrt` for the theory, `Float.sqrt` for fast runs. -/
class SqrtOp (α : Type*) where
  /-- The square root. -/
  sqrt : α → α

/-- The real square root. -/
noncomputable instance : SqrtOp ℝ := ⟨Real.sqrt⟩

/-- The machine square root (IEEE-754; NaN for a negative number). -/
instance : SqrtOp Float := ⟨Float.sqrt⟩

variable {α : Type*}

/-- **Riser rating, executable**: head `H = max(h − crest, 0)`, then
`min(C_w L H √H, C_d a √(2gH))`. -/
def riserRate [Add α] [Sub α] [Mul α] [Max α] [Min α] [OfNat α 0] [OfNat α 2] [SqrtOp α]
    (Cw L Cd a g crest h : α) : α :=
  let H := max (h - crest) 0
  min (Cw * L * (H * SqrtOp.sqrt H)) (Cd * a * SqrtOp.sqrt (2 * g * H))

/-- **Full pipe flow, executable** (EFH eq. 3-12) under head `H = max(h − outlet, 0)`. -/
def pipeRate [Add α] [Sub α] [Mul α] [Div α] [Max α] [OfNat α 0] [OfNat α 1] [OfNat α 2]
    [SqrtOp α] (ab g Km Kp Lb outlet h : α) : α :=
  ab * SqrtOp.sqrt (2 * g * max (h - outlet) 0 / (1 + Km + Kp * Lb))

/-- **The executable riser rating is the proven one** over the real numbers. -/
theorem riserRate_eq (Cw L Cd a g crest h : ℝ) :
    riserRate Cw L Cd a g crest h = riserQ Cw L Cd a g crest h := by
  simp only [riserRate, riserQ, control, orificeQ, SqrtOp.sqrt]
  rw [weirQ_eq_sqrt (headAbove_nonneg crest h)]
  rfl

/-- **The executable pipe flow is the proven one** over the real numbers. -/
theorem pipeRate_eq (ab g Km Kp Lb outlet h : ℝ) :
    pipeRate ab g Km Kp Lb outlet h = pipeQ ab g Km Kp Lb (headAbove outlet h) := rfl

end Outlets
