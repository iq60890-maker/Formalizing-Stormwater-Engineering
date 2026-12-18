/-
Routing — Step 2: level-pool (storage-indication, Modified Puls) routing, peak attenuation and
timing of the outflow peak.

Source: USDA-NRCS, National Engineering Handbook Part 630, Chapter 17, Flood Routing
        (210-VI-NEH, Amend. 69, April 2014), §630.1702(e)–(f), pp. 17-9 to 17-11: eq. 17-2,
        eq. 17-3 and the working curve; "the principal assumption is that the water in the
        reservoir is level (level pool routing)"; Figure 17-2, storage effects reduce the peak.

The routed sequence `O₀, O₁, …` satisfies eq. 17-3 at every interval. The level-pool assumption
is that storage is a function of outflow alone, `S = S(O)` (Step 1).

The handbook does not state the peak results below; they are derived here from its equations.
They need one hypothesis beyond Step 1: the carried term `φ(O) = S(O)/Δt − O/2` does not decrease
with outflow, i.e. one more unit of outflow adds at least `Δt/2` of storage (`dS/dO ≥ Δt/2` for a
smooth curve). For a linear reservoir `S = K O` this is `Δt ≤ 2K`, the handbook's condition. In
general it is stronger than the handbook's `Δt ≤ 2S/O` of Step 1, which only rules out negative
outflow.

Main results: over one interval the outflow rises exactly when the average inflow exceeds the
average outflow; with the hypothesis above the new outflow never exceeds the larger of the old
outflow and the average inflow, so the routed outflow never exceeds the inflow peak (attenuation);
on a rising inflow limb the outflow rises and stays below the inflow, so the outflow peak cannot
come before the inflow peak; in continuous time the outflow peaks exactly where the outflow
hydrograph meets the inflow hydrograph.

Units: any consistent units (NEH Table 17-2).
-/
import StormwaterLean.Routing.Continuity
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp

namespace Routing

open Set

/-! ## One interval -/

/-- **Outflow rises exactly when average inflow exceeds average outflow**: if storage is strictly
increasing in outflow and eq. 17-2 holds over an interval (`Δt > 0`), then `O₂ > O₁` exactly when
`(I₁ + I₂)/2 > (O₁ + O₂)/2`. -/
theorem outflow_rises_iff {S : ℝ → ℝ} {s : Set ℝ} {Δt I₁ I₂ O₁ O₂ : ℝ} (hΔt : 0 < Δt)
    (hS : StrictMonoOn S s) (h₁ : O₁ ∈ s) (h₂ : O₂ ∈ s)
    (hc : Continuity Δt I₁ I₂ O₁ O₂ (S O₁) (S O₂)) :
    O₁ < O₂ ↔ (O₁ + O₂) / 2 < (I₁ + I₂) / 2 := by
  rw [← (continuity_iff_average _ _ _ _ _ _ _)] at hc
  rw [← hS.lt_iff_lt h₁ h₂, ← sub_pos, ← hc]
  constructor
  · intro h; have := (mul_pos_iff_of_pos_left hΔt).1 h; linarith
  · intro h; exact mul_pos hΔt (by linarith)

/-- **One step never overshoots**: if `φ` does not decrease with outflow, the old outflow and
the average inflow are at most `M`, and `O₂ ≥ 0` solves eq. 17-3, then `O₂ ≤ M`. -/
theorem step_le_of_le {S : ℝ → ℝ} {Δt I₁ I₂ O₁ O₂ M : ℝ} (hΔt : 0 < Δt)
    (hS : MonotoneOn S (Ici 0)) (hφ : MonotoneOn (carry S Δt) (Ici 0))
    (hO₁ : 0 ≤ O₁) (hO₂ : 0 ≤ O₂) (hO₁M : O₁ ≤ M) (hIM : (I₁ + I₂) / 2 ≤ M)
    (h : indication S Δt O₂ = (I₁ + I₂) / 2 + carry S Δt O₁) : O₂ ≤ M := by
  by_contra hlt
  have hlt := not_le.1 hlt
  have hM : 0 ≤ M := hO₁.trans hO₁M
  have h1 : indication S Δt M < indication S Δt O₂ :=
    indication_strictMonoOn hΔt hS (mem_Ici.2 hM) (mem_Ici.2 hO₂) hlt
  have h2 : carry S Δt O₁ ≤ carry S Δt M := hφ (mem_Ici.2 hO₁) (mem_Ici.2 hM) hO₁M
  rw [h, indication_eq_carry_add] at h1
  linarith

/-! ## A whole routing -/

/-- A routed outflow sequence: every interval satisfies eq. 17-3 (equivalently eq. 17-2) with
non-negative outflows. -/
def IsRouting (S : ℝ → ℝ) (Δt : ℝ) (I O : ℕ → ℝ) : Prop :=
  ∀ n, 0 ≤ O n ∧ indication S Δt (O (n + 1)) = (I n + I (n + 1)) / 2 + carry S Δt (O n)

/-- A routing satisfies eq. 17-2 at every interval, so Step 1's mass balance applies to it. -/
theorem IsRouting.continuity {S : ℝ → ℝ} {Δt : ℝ} {I O : ℕ → ℝ} (hΔt : 0 < Δt)
    (hR : IsRouting S Δt I O) (n : ℕ) :
    Continuity Δt (I n) (I (n + 1)) (O n) (O (n + 1)) (S (O n)) (S (O (n + 1))) :=
  (continuity_iff_indication hΔt _ _ _ _).2 (hR n).2

/-- **Peak attenuation**: if the inflow never exceeds `M` and the routing starts at or below `M`,
the outflow never exceeds `M`. Level-pool storage cannot raise the peak. -/
theorem outflow_le_inflow_peak {S : ℝ → ℝ} {Δt M : ℝ} {I O : ℕ → ℝ} (hΔt : 0 < Δt)
    (hS : MonotoneOn S (Ici 0)) (hφ : MonotoneOn (carry S Δt) (Ici 0))
    (hR : IsRouting S Δt I O) (hI : ∀ n, I n ≤ M) (h0 : O 0 ≤ M) : ∀ n, O n ≤ M := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    exact step_le_of_le hΔt hS hφ (hR n).1 (hR (n + 1)).1 ih
      (by linarith [hI n, hI (n + 1)]) (hR n).2

/-- **Rising limb, one step**: if the old outflow is at most the old inflow and the inflow is
rising, the outflow rises and stays at or below the new inflow. -/
theorem step_rising {S : ℝ → ℝ} {Δt I₁ I₂ O₁ O₂ : ℝ} (hΔt : 0 < Δt)
    (hS : MonotoneOn S (Ici 0)) (hφ : MonotoneOn (carry S Δt) (Ici 0))
    (hO₁ : 0 ≤ O₁) (hO₂ : 0 ≤ O₂) (hOI : O₁ ≤ I₁) (hI : I₁ ≤ I₂)
    (h : indication S Δt O₂ = (I₁ + I₂) / 2 + carry S Δt O₁) : O₁ ≤ O₂ ∧ O₂ ≤ I₂ := by
  constructor
  · rw [← (indication_strictMonoOn hΔt hS).le_iff_le (mem_Ici.2 hO₁) (mem_Ici.2 hO₂), h,
      indication_eq_carry_add]
    linarith
  · exact step_le_of_le hΔt hS hφ hO₁ hO₂ (hOI.trans hI) (by linarith) h

/-- **The outflow peak cannot come before the inflow peak**: if the inflow rises up to interval
`p` and the routing starts at or below the inflow, then up to `p` the outflow rises and stays at
or below the inflow. -/
theorem rising_limb {S : ℝ → ℝ} {Δt : ℝ} {I O : ℕ → ℝ} {p : ℕ} (hΔt : 0 < Δt)
    (hS : MonotoneOn S (Ici 0)) (hφ : MonotoneOn (carry S Δt) (Ici 0))
    (hR : IsRouting S Δt I O) (hI : ∀ n < p, I n ≤ I (n + 1)) (h0 : O 0 ≤ I 0) :
    ∀ n ≤ p, O n ≤ I n ∧ ∀ m ≤ n, O m ≤ O n := by
  intro n
  induction n with
  | zero => intro _; exact ⟨h0, fun m hm => by rw [Nat.le_zero.1 hm]⟩
  | succ n ih =>
    intro hn
    obtain ⟨ihOI, ihmono⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨hup, hle⟩ := step_rising hΔt hS hφ (hR n).1 (hR (n + 1)).1 ihOI
      (hI n (Nat.lt_of_succ_le hn)) (hR n).2
    refine ⟨hle, fun m hm => ?_⟩
    rcases Nat.lt_or_eq_of_le hm with hlt | heq
    · exact (ihmono m (Nat.lt_succ_iff.1 hlt)).trans hup
    · rw [heq]

/-! ## Continuous time: the peak lies on the inflow hydrograph -/

/-- **The outflow peaks where it meets the inflow**: in continuous level-pool routing,
`dS/dt = I − O` with `S = f(O)`. If the outflow has a local maximum at `t` and both `O` and `f`
are differentiable there, then `I(t) = O(t)`. -/
theorem peak_on_inflow {f I O : ℝ → ℝ} {t f' O' : ℝ} (hf : HasDerivAt f f' (O t))
    (hO : HasDerivAt O O' t) (hS : HasDerivAt (fun τ => f (O τ)) (I t - O t) t)
    (hmax : IsLocalMax O t) : I t = O t := by
  have h0 : O' = 0 := hmax.hasDerivAt_eq_zero hO
  have hchain : HasDerivAt (fun τ => f (O τ)) (f' * O') t := hf.comp t hO
  have := hS.unique hchain
  rw [h0, mul_zero] at this
  linarith

/-- **Continuous-time attenuation**: at a local outflow maximum the outflow equals the inflow, so
it is at most the inflow peak `M`. -/
theorem peak_le_inflow_max {f I O : ℝ → ℝ} {t f' O' M : ℝ} (hf : HasDerivAt f f' (O t))
    (hO : HasDerivAt O O' t) (hS : HasDerivAt (fun τ => f (O τ)) (I t - O t) t)
    (hmax : IsLocalMax O t) (hI : ∀ τ, I τ ≤ M) : O t ≤ M := by
  rw [← peak_on_inflow hf hO hS hmax]; exact hI t

end Routing
