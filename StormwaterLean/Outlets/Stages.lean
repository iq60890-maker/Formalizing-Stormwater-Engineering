/-
Weirs and orifices — Step 4: weir-to-orifice control and multi-stage outlets.

Sources:
* USDA-NRCS, National Engineering Handbook Part 630, Chapter 17, Flood Routing
  (210-VI-NEH, Amend. 69, April 2014), Example 17-2, Table 17-10 and text, pp. 17-19 to 17-20:
  a two-stage principal spillway with columns "Weir #1, Orifice #1, Weir #2, Orifice #2,
  Total PS discharge"; "At elevation 585, control shifts from weir to orifice for the first
  stage … at elevation 588.5, control shifts from weir to orifice for the second stage";
  "the totals in column 6 are not merely sums of all the values in a row".
* USDA-NRCS, NEH Part 650, Engineering Field Handbook, Chapter 3 (2022): weir eq. 3-25 and
  orifice eq. 3-33 (Steps 1 and 2).

The handbook does not write the control rule as a formula. This file states the rule used here
explicitly: an inlet passes the smaller of its weir capacity and its orifice capacity at the same
water level ("the smaller capacity governs"), and the second-stage orifice (the conduit that both
stages drain into) caps the sum of what the two stages deliver. The check file
(`Outlets/Example.lean`) tests this rule against every row of Table 17-10.

Main results: the governing discharge is at most either capacity, is non-negative, is
non-decreasing and continuous whenever both capacities are, so a rating built this way has no
jumps at the control change; for a riser whose weir and orifice heads are measured from the same
crest, the control changes exactly once, at `h* = C_d a √(2g) / (C_w L)`, with weir control below
and orifice control above; a sum of stages that are each non-decreasing is non-decreasing; the
two-stage rule inherits monotonicity and continuity.

Units: any consistent units.
-/
import StormwaterLean.Outlets.Submergence
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Order.Lattice

namespace Outlets

open Real Set

/-! ## Weir or orifice control -/

/-- **Inlet control**: at water level `h` an inlet passes the smaller of its weir capacity
`W h` and its orifice capacity `O h`. -/
noncomputable def control (W O : ℝ → ℝ) (h : ℝ) : ℝ := min (W h) (O h)

/-- The governing discharge never exceeds the weir capacity. -/
theorem control_le_weir (W O : ℝ → ℝ) (h : ℝ) : control W O h ≤ W h := min_le_left _ _

/-- The governing discharge never exceeds the orifice capacity. -/
theorem control_le_orifice (W O : ℝ → ℝ) (h : ℝ) : control W O h ≤ O h := min_le_right _ _

/-- The governing discharge is non-negative when both capacities are. -/
theorem control_nonneg {W O : ℝ → ℝ} {h : ℝ} (hW : 0 ≤ W h) (hO : 0 ≤ O h) :
    0 ≤ control W O h := le_min hW hO

/-- **Monotone rating**: if both capacities are non-decreasing in water level, so is the
governing discharge. -/
theorem control_monotoneOn {W O : ℝ → ℝ} {s : Set ℝ} (hW : MonotoneOn W s)
    (hO : MonotoneOn O s) : MonotoneOn (control W O) s :=
  fun _ hx _ hy hxy => min_le_min (hW hx hy hxy) (hO hx hy hxy)

/-- **Strictly monotone rating** if both capacities are strictly increasing. -/
theorem control_strictMonoOn {W O : ℝ → ℝ} {s : Set ℝ} (hW : StrictMonoOn W s)
    (hO : StrictMonoOn O s) : StrictMonoOn (control W O) s := by
  intro x hx y hy hxy
  unfold control
  rcases le_total (W y) (O y) with h | h
  · rw [min_eq_left h]; exact lt_of_le_of_lt (min_le_left _ _) (hW hx hy hxy)
  · rw [min_eq_right h]; exact lt_of_le_of_lt (min_le_right _ _) (hO hx hy hxy)

/-- **No jump at the control change**: if both capacities are continuous, so is the governing
discharge. -/
theorem control_continuousOn {W O : ℝ → ℝ} {s : Set ℝ} (hW : ContinuousOn W s)
    (hO : ContinuousOn O s) : ContinuousOn (control W O) s :=
  continuous_inf.comp_continuousOn (hW.prodMk hO)

/-! ## A riser: one control change -/

/-- **Transition head** of a riser whose weir crest length is `L` (coefficient `C_w`) and whose
orifice area is `a` (coefficient `C_d`), both heads measured from the crest:
`h* = C_d a √(2g) / (C_w L)`. -/
noncomputable def transitionHead (Cw L Cd a g : ℝ) : ℝ := Cd * a * √(2 * g) / (Cw * L)

/-- With both heads measured from the crest, weir capacity minus orifice capacity factors as
`√(2gh)`-free form: `W(h) − O(h) = √h (C_w L h − C_d a √(2g))` for `h ≥ 0`. -/
theorem weir_sub_orifice {Cw L Cd a g h : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) :
    weirQ Cw L h - orificeQ Cd a g h = √h * (Cw * L * h - Cd * a * √(2 * g)) := by
  unfold weirQ orificeQ
  rw [rpow_three_halves hh, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * g)]; ring

/-- **Weir control below the transition head**: for `0 ≤ h ≤ h*` the weir capacity is the
smaller one. -/
theorem weir_le_orifice_iff {Cw L Cd a g h : ℝ} (hC : 0 < Cw) (hL : 0 < L) (hg : 0 ≤ g)
    (hh : 0 < h) : weirQ Cw L h ≤ orificeQ Cd a g h ↔ h ≤ transitionHead Cw L Cd a g := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hCL : 0 < Cw * L := mul_pos hC hL
  rw [← sub_nonpos, weir_sub_orifice hg hh.le, transitionHead, le_div_iff₀ hCL]
  constructor
  · intro H; nlinarith [mul_nonpos_iff.1 H]
  · intro H; exact mul_nonpos_of_nonneg_of_nonpos hs.le (by linarith)

/-- **Riser rating**: below the transition head the weir governs, above it the orifice
governs. -/
theorem control_riser {Cw L Cd a g h : ℝ} (hC : 0 < Cw) (hL : 0 < L) (hg : 0 ≤ g)
    (hh : 0 < h) :
    (h ≤ transitionHead Cw L Cd a g →
        control (weirQ Cw L) (orificeQ Cd a g) h = weirQ Cw L h) ∧
      (transitionHead Cw L Cd a g ≤ h →
        control (weirQ Cw L) (orificeQ Cd a g) h = orificeQ Cd a g h) := by
  constructor
  · intro H; exact min_eq_left ((weir_le_orifice_iff hC hL hg hh).2 H)
  · intro H
    apply min_eq_right
    have hk : Cd * a * √(2 * g) ≤ Cw * L * h := by
      rw [transitionHead, div_le_iff₀ (mul_pos hC hL)] at H; linarith
    have hd := weir_sub_orifice (Cw := Cw) (L := L) (Cd := Cd) (a := a) hg hh.le
    have := mul_nonneg (Real.sqrt_nonneg h) (sub_nonneg.2 hk)
    linarith

/-- **The control changes exactly once**: for `h > 0`, weir and orifice capacities are equal
exactly at the transition head. -/
theorem weir_eq_orifice_iff {Cw L Cd a g h : ℝ} (hC : 0 < Cw) (hL : 0 < L) (hg : 0 ≤ g)
    (hh : 0 < h) : weirQ Cw L h = orificeQ Cd a g h ↔ h = transitionHead Cw L Cd a g := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hCL : 0 < Cw * L := mul_pos hC hL
  rw [← sub_eq_zero, weir_sub_orifice hg hh.le, mul_eq_zero, transitionHead,
    eq_div_iff hCL.ne']
  constructor
  · rintro (h0 | h0)
    · exact absurd h0 hs.ne'
    · linarith
  · intro H; right; linarith

/-- The riser rating is strictly increasing in head (`h ≥ 0`). -/
theorem control_riser_strictMonoOn {Cw L Cd a g : ℝ} (hC : 0 < Cw) (hL : 0 < L)
    (hCd : 0 < Cd) (ha : 0 < a) (hg : 0 < g) :
    StrictMonoOn (control (weirQ Cw L) (orificeQ Cd a g)) (Ici 0) :=
  control_strictMonoOn (weirQ_strictMonoOn hC hL) (orificeQ_strictMonoOn hCd ha hg)

/-- The riser rating is continuous in head (`h ≥ 0`): no jump where control changes. -/
theorem control_riser_continuousOn (Cw L Cd a g : ℝ) :
    ContinuousOn (control (weirQ Cw L) (orificeQ Cd a g)) (Ici 0) :=
  control_continuousOn (weirQ_continuousOn Cw L) (orificeQ_continuous Cd a g).continuousOn

/-! ## Several stages -/

/-- **Stages add up monotonically**: if every stage's discharge is non-decreasing in water level,
so is their total. -/
theorem stages_sum_monotoneOn {ι : Type*} (S : Finset ι) {q : ι → ℝ → ℝ} {s : Set ℝ}
    (hq : ∀ i ∈ S, MonotoneOn (q i) s) : MonotoneOn (fun h => ∑ i ∈ S, q i h) s :=
  fun _ hx _ hy hxy => Finset.sum_le_sum fun i hi => hq i hi hx hy hxy

/-- **Two-stage outlet**: the first stage delivers `c₁ h` (its governing discharge), the
second-stage weir adds `W₂ h`, and the second-stage orifice (the conduit) caps the total:
`min (c₁ h + W₂ h) (O₂ h)`. -/
noncomputable def twoStage (c₁ W₂ O₂ : ℝ → ℝ) (h : ℝ) : ℝ := min (c₁ h + W₂ h) (O₂ h)

/-- The two-stage total never exceeds the conduit capacity. -/
theorem twoStage_le_conduit (c₁ W₂ O₂ : ℝ → ℝ) (h : ℝ) : twoStage c₁ W₂ O₂ h ≤ O₂ h :=
  min_le_right _ _

/-- The two-stage total never exceeds what the two inlets deliver. -/
theorem twoStage_le_inlets (c₁ W₂ O₂ : ℝ → ℝ) (h : ℝ) :
    twoStage c₁ W₂ O₂ h ≤ c₁ h + W₂ h :=
  min_le_left _ _

/-- The two-stage rating is non-decreasing when each part is. -/
theorem twoStage_monotoneOn {c₁ W₂ O₂ : ℝ → ℝ} {s : Set ℝ} (h1 : MonotoneOn c₁ s)
    (h2 : MonotoneOn W₂ s) (h3 : MonotoneOn O₂ s) : MonotoneOn (twoStage c₁ W₂ O₂) s :=
  fun _ hx _ hy hxy => min_le_min (add_le_add (h1 hx hy hxy) (h2 hx hy hxy)) (h3 hx hy hxy)

/-- The two-stage rating is continuous when each part is. -/
theorem twoStage_continuousOn {c₁ W₂ O₂ : ℝ → ℝ} {s : Set ℝ} (h1 : ContinuousOn c₁ s)
    (h2 : ContinuousOn W₂ s) (h3 : ContinuousOn O₂ s) :
    ContinuousOn (twoStage c₁ W₂ O₂) s :=
  continuous_inf.comp_continuousOn ((h1.add h2).prodMk h3)

end Outlets
