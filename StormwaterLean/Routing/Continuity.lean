/-
Routing — Step 1: the continuity equation and the storage-indication step.

Source: USDA-NRCS, National Engineering Handbook Part 630, Chapter 17, Flood Routing
        (210-VI-NEH, Amend. 69, April 2014), §630.1702(e)–(f), pp. 17-9 to 17-11:

  eq. 17-1   Δt (Ī − Ō) = ΔS
  eq. 17-2   Δt/2 (I₁ + I₂) − Δt/2 (O₁ + O₂) = S₂ − S₁
  eq. 17-3   (I₁ + I₂)/2 + (S₁/Δt − O₁/2) = S₂/Δt + O₂/2
  p. 17-10/11 "Trial routings show that negative outflows will occur on the recession side of
             the outflow hydrograph whenever Δt is greater than 2 S₂/O₂ (or whenever O₂/2 is
             greater than S₂/Δt) … if any part of the working curve falls to the left of the
             line of equal values, the entire curve should be discarded and a new curve
             computed using a smaller value of Δt."

The storage–outflow relation `S(O)` (storage as a function of outflow) is what Modules 4 and 5
supply: a stage–storage curve and an outlet rating curve, both increasing in stage.

Main results: eq. 17-1 and eq. 17-2 are the same statement; summing eq. 17-2 over a storm
telescopes to exact mass balance (inflow volume − outflow volume = change in storage); eq. 17-3
is eq. 17-2 rearranged; when storage does not decrease with outflow the storage-indication
function `S/Δt + O/2` is strictly increasing, so each routing step has at most one outflow, and
exactly one when the working curve is continuous and the right-hand side is in its range; on the
recession with no inflow a non-negative outflow exists exactly when `O₁/2 ≤ S₁/Δt`, i.e.
`Δt ≤ 2 S₁/O₁`, which is the handbook's empirical rule, here proved, and the same condition as the
working curve lying on or to the right of the line of equal values.

Units: any consistent units (NEH Table 17-2), e.g. ft³/s, ft³/s-h and h.
-/
import StormwaterLean.Outlets.Stages
import Mathlib.Algebra.BigOperators.Intervals

namespace Routing

open Finset Set

/-! ## Continuity -/

/-- **Continuity over one routing interval** (NEH 630 eq. 17-2):
`Δt/2 (I₁ + I₂) − Δt/2 (O₁ + O₂) = S₂ − S₁`. -/
def Continuity (Δt I₁ I₂ O₁ O₂ S₁ S₂ : ℝ) : Prop :=
  Δt / 2 * (I₁ + I₂) - Δt / 2 * (O₁ + O₂) = S₂ - S₁

/-- Eq. 17-1 with average rates `Ī = (I₁ + I₂)/2`, `Ō = (O₁ + O₂)/2` is exactly eq. 17-2. -/
theorem continuity_iff_average (Δt I₁ I₂ O₁ O₂ S₁ S₂ : ℝ) :
    Δt * ((I₁ + I₂) / 2 - (O₁ + O₂) / 2) = S₂ - S₁ ↔ Continuity Δt I₁ I₂ O₁ O₂ S₁ S₂ := by
  unfold Continuity; constructor <;> intro h <;> linarith

/-- **Mass balance over a whole storm**: if every routing interval satisfies eq. 17-2, the
trapezoidal inflow volume minus the trapezoidal outflow volume over `N` intervals equals the
change in storage `S_N − S_0`. Nothing is lost or created by the routing. -/
theorem mass_balance (Δt : ℝ) (I O S : ℕ → ℝ)
    (h : ∀ n, Continuity Δt (I n) (I (n + 1)) (O n) (O (n + 1)) (S n) (S (n + 1))) (N : ℕ) :
    ∑ n ∈ range N, Δt / 2 * (I n + I (n + 1)) - ∑ n ∈ range N, Δt / 2 * (O n + O (n + 1)) =
      S N - S 0 := by
  rw [← sum_sub_distrib]
  rw [sum_congr rfl fun n _ => (h n : _ = _)]
  exact sum_range_sub S N

/-- **Volume in = volume out** once the reservoir or reach returns to its starting storage. -/
theorem volume_in_eq_out (Δt : ℝ) (I O S : ℕ → ℝ)
    (h : ∀ n, Continuity Δt (I n) (I (n + 1)) (O n) (O (n + 1)) (S n) (S (n + 1))) (N : ℕ)
    (hS : S N = S 0) :
    ∑ n ∈ range N, Δt / 2 * (I n + I (n + 1)) = ∑ n ∈ range N, Δt / 2 * (O n + O (n + 1)) := by
  have := mass_balance Δt I O S h N
  linarith

/-! ## Level pool: storage as a function of outflow -/

/-- **Storage rises with outflow** for a level-pool reservoir: if storage `V(h)` and outflow
`Q(h)` both increase with stage `h` (Modules 4 and 5), then a larger outflow always comes with at
least as much storage, so `S(O)` is a well-defined, non-decreasing relation. -/
theorem storage_le_of_outflow_le {V Q : ℝ → ℝ} {s : Set ℝ} (hV : MonotoneOn V s)
    (hQ : StrictMonoOn Q s) {h₁ h₂ : ℝ} (h₁s : h₁ ∈ s) (h₂s : h₂ ∈ s) (hle : Q h₁ ≤ Q h₂) :
    V h₁ ≤ V h₂ :=
  hV h₁s h₂s ((hQ.le_iff_le h₁s h₂s).1 hle)

/-! ## The storage-indication step -/

/-- **Storage-indication function** `ψ(O) = S(O)/Δt + O/2`: the right-hand side of eq. 17-3 and
the horizontal axis of the working curve (NEH Fig. 17-5). -/
noncomputable def indication (S : ℝ → ℝ) (Δt O : ℝ) : ℝ := S O / Δt + O / 2

/-- The known term carried from the start of the interval: `φ(O) = S(O)/Δt − O/2`. -/
noncomputable def carry (S : ℝ → ℝ) (Δt O : ℝ) : ℝ := S O / Δt - O / 2

/-- `ψ(O) = φ(O) + O`. -/
theorem indication_eq_carry_add (S : ℝ → ℝ) (Δt O : ℝ) :
    indication S Δt O = carry S Δt O + O := by
  unfold indication carry; ring

/-- **Eq. 17-3 is eq. 17-2 rearranged**: for `Δt > 0`, continuity with `S₁ = S(O₁)` and
`S₂ = S(O₂)` holds exactly when `ψ(O₂) = (I₁ + I₂)/2 + φ(O₁)`. -/
theorem continuity_iff_indication {S : ℝ → ℝ} {Δt : ℝ} (hΔt : 0 < Δt) (I₁ I₂ O₁ O₂ : ℝ) :
    Continuity Δt I₁ I₂ O₁ O₂ (S O₁) (S O₂) ↔
      indication S Δt O₂ = (I₁ + I₂) / 2 + carry S Δt O₁ := by
  unfold Continuity indication carry
  constructor
  · intro h; field_simp; linarith
  · intro h; field_simp at h; linarith

/-- If storage does not decrease with outflow, the storage-indication function is strictly
increasing (for `Δt > 0`): the working curve always rises. -/
theorem indication_strictMonoOn {S : ℝ → ℝ} {s : Set ℝ} {Δt : ℝ} (hΔt : 0 < Δt)
    (hS : MonotoneOn S s) : StrictMonoOn (indication S Δt) s := by
  intro x hx y hy hxy
  unfold indication
  have : S x / Δt ≤ S y / Δt := div_le_div_of_nonneg_right (hS hx hy hxy.le) hΔt.le
  linarith

/-- **At most one outflow per step**: two non-negative outflows with the same storage-indication
value are equal. -/
theorem step_unique {S : ℝ → ℝ} {Δt : ℝ} (hΔt : 0 < Δt) (hS : MonotoneOn S (Ici 0))
    {O O' : ℝ} (hO : 0 ≤ O) (hO' : 0 ≤ O') (h : indication S Δt O = indication S Δt O') :
    O = O' :=
  (indication_strictMonoOn hΔt hS).injOn hO hO' h

/-- **Exactly one outflow per step**: if storage is continuous and non-decreasing in outflow on
`[0, O_max]`, every right-hand side `r` between `ψ(0)` and `ψ(O_max)` is reached by exactly one
outflow in `[0, O_max]`. -/
theorem step_existsUnique {S : ℝ → ℝ} {Δt Omax r : ℝ} (hΔt : 0 < Δt) (hmax : 0 ≤ Omax)
    (hS : MonotoneOn S (Ici 0)) (hc : ContinuousOn S (Icc 0 Omax))
    (hr : r ∈ Icc (indication S Δt 0) (indication S Δt Omax)) :
    ∃! O, O ∈ Icc 0 Omax ∧ indication S Δt O = r := by
  have hci : ContinuousOn (indication S Δt) (Icc 0 Omax) := by
    unfold indication
    exact (hc.div_const Δt).add (continuousOn_id.div_const 2)
  obtain ⟨O, hO, hOr⟩ := intermediate_value_Icc hmax hci hr
  refine ⟨O, ⟨hO, hOr⟩, fun O' ⟨hO', hO'r⟩ => ?_⟩
  exact step_unique hΔt hS hO'.1 hO.1 (by rw [hO'r, hOr])

/-! ## Negative outflows on the recession -/

/-- **The handbook's two forms of the condition agree**: for `O > 0` and `Δt > 0`,
`O/2 ≤ S/Δt` exactly when `Δt ≤ 2S/O`. -/
theorem half_le_iff_dt_le {S O Δt : ℝ} (hO : 0 < O) (hΔt : 0 < Δt) :
    O / 2 ≤ S / Δt ↔ Δt ≤ 2 * S / O := by
  rw [div_le_div_iff₀ (by norm_num) hΔt, le_div_iff₀ hO]
  constructor <;> intro h <;> linarith

/-- **The line of equal values** (NEH Fig. 17-5): the working curve point `(ψ(O), O)` lies on
or to the right of the line `O = ψ` exactly when `O/2 ≤ S(O)/Δt`. -/
theorem le_indication_iff {S : ℝ → ℝ} {Δt O : ℝ} :
    O ≤ indication S Δt O ↔ O / 2 ≤ S O / Δt := by
  unfold indication; constructor <;> intro h <;> linarith

/-- **Negative outflows on the recession, proved** (NEH pp. 17-10/11): with no inflow during the
interval, storage non-negative, continuous and non-decreasing in outflow and zero at zero outflow,
a non-negative outflow `O₂` solving eq. 17-3 exists exactly when `O₁/2 ≤ S(O₁)/Δt`. Otherwise
the only way to satisfy eq. 17-3 is with a negative outflow. -/
theorem recession_nonneg_iff {S : ℝ → ℝ} {Δt O₁ : ℝ} (hΔt : 0 < Δt) (hO₁ : 0 ≤ O₁)
    (hS : MonotoneOn S (Ici 0)) (hc : ContinuousOn S (Icc 0 O₁)) (hS0 : S 0 = 0) :
    (∃ O₂, 0 ≤ O₂ ∧ indication S Δt O₂ = (0 + 0) / 2 + carry S Δt O₁) ↔
      O₁ / 2 ≤ S O₁ / Δt := by
  have h0 : indication S Δt 0 = 0 := by simp [indication, hS0]
  constructor
  · rintro ⟨O₂, hO₂, h⟩
    have hle : indication S Δt 0 ≤ indication S Δt O₂ :=
      (indication_strictMonoOn hΔt hS).monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hO₂) hO₂
    rw [h0, h, carry] at hle
    linarith
  · intro hc'
    have hr : (0 + 0) / 2 + carry S Δt O₁ ∈
        Icc (indication S Δt 0) (indication S Δt O₁) := by
      rw [h0, indication_eq_carry_add, carry]
      constructor <;> linarith
    obtain ⟨O, ⟨hO, hOr⟩, -⟩ := step_existsUnique hΔt hO₁ hS hc hr
    exact ⟨O, hO.1, hOr⟩

/-- **No negative outflow while inflow continues**: if the working curve, extended below zero
outflow, stays below zero there, the carried term is non-negative (`O₁/2 ≤ S(O₁)/Δt`) and the
average inflow is non-negative, then the outflow solving eq. 17-3 is non-negative. -/
theorem outflow_nonneg {S : ℝ → ℝ} {Δt I₁ I₂ O₁ O₂ : ℝ}
    (hneg : ∀ O < 0, indication S Δt O < 0)
    (hI : 0 ≤ (I₁ + I₂) / 2) (hcarry : O₁ / 2 ≤ S O₁ / Δt)
    (h : indication S Δt O₂ = (I₁ + I₂) / 2 + carry S Δt O₁) : 0 ≤ O₂ := by
  by_contra hlt
  have := hneg O₂ (not_le.1 hlt)
  rw [h, carry] at this
  linarith

end Routing
