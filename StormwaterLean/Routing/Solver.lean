/-
Routing — Step 8: the pond routing solver, and what its numbers can be trusted for
(Stage A, gap 2).

Each step checks the bracket (`Pond.checkBracket`), then runs `n` bisection passes on
`ψ(h₂) = r` and reports the level, the final bracket, and the residual bound
`ρ = ψ(b′) − ψ(a′)`. The route runs the steps one after another and stops at the first step that
cannot be solved, returning the step number and the reason; it never returns a made-up number.

Main results (any ordered field, so exact fractions and real numbers):

* every reported level is in the bracket and misses its step equation by at most the reported
  `ρ`; each `ρ` is at most the tolerance `ε` or comes from a bracket of width `(hi − lo)/2ⁿ`;
* **approximate mass balance**: inflow volume − outflow volume − change in storage is at most
  `Δt Σ ρ` in size, so the solver's mass error is bounded by numbers it reports;
* **errors do not grow faster than they are made**: when storage and outflow never fall with
  level, a difference in `ψ` carried into the next step is never enlarged
  (`|φ(x) − φ(y)| ≤ |ψ(x) − ψ(y)|`), so after `N` steps the difference between two routings is at
  most the starting difference plus the sum of the step residuals and inflow differences. The
  scheme is stable in this sense for every `Δt > 0`;
* outflow, storage and level errors follow: `|ΔQ| ≤ 2|Δψ|`, `|ΔV| ≤ Δt|Δψ|`, and
  `|Δh| ≤ (Δt/A)|Δψ|` when the water surface area is at least `A`.

No theorem here applies to Float.

Units: any consistent units (NEH Table 17-2).
-/
import StormwaterLean.Routing.Pond
import StormwaterLean.Routing.Bisection

namespace Routing

namespace Solver

open Pond Bisection

variable {α : Type*}

/-! ## Definitions (any number type) -/

/-- What one solved step reports: the level, the final bracket, and the residual bound
`ρ = ψ(hi′) − ψ(lo′)`. -/
structure StepResult (α : Type*) where
  /-- The computed level at the end of the step (midpoint of the final bracket). -/
  level : α
  /-- Bottom of the final bracket. -/
  lo : α
  /-- Top of the final bracket. -/
  hi : α
  /-- Residual bound `ψ(hi′) − ψ(lo′)`, in flow units. -/
  resid : α
  deriving Repr

/-- **One step**: check the bracket, then run `n` bisection passes with flow tolerance `ε`. -/
def solveStep [Add α] [Sub α] [Div α] [OfNat α 0] [OfNat α 2] [LE α] [DecidableLE α] [LT α]
    [DecidableLT α] (ψ : α → α) (Δt lo hi r ε : α) (n : ℕ) : Except (StepError α) (StepResult α) :=
  match checkBracket ψ Δt lo hi r with
  | .error e => .error e
  | .ok () =>
    let p := bisect ψ r ε n lo hi
    .ok ⟨mid p, p.1, p.2, ψ p.2 - ψ p.1⟩

/-- **The route**: `N` steps starting at step number `k` from level `h`, with inflow `I j` at time
`j Δt`. Returns all step results, or the first failing step number and its reason. -/
def routeFrom [Add α] [Sub α] [Div α] [OfNat α 0] [OfNat α 2] [LE α] [DecidableLE α] [LT α]
    [DecidableLT α] (V Q : α → α) (Δt lo hi ε : α) (n : ℕ) (I : ℕ → α) :
    ℕ → α → ℕ → Except (ℕ × StepError α) (List (StepResult α))
  | _, _, 0 => .ok []
  | k, h, N + 1 =>
    match solveStep (psi V Q Δt) Δt lo hi (rhs V Q Δt (I k) (I (k + 1)) h) ε n with
    | .error e => .error (k, e)
    | .ok s =>
      match routeFrom V Q Δt lo hi ε n I (k + 1) s.level N with
      | .error e => .error e
      | .ok ss => .ok (s :: ss)

/-- The route from step 0. -/
def route [Add α] [Sub α] [Div α] [OfNat α 0] [OfNat α 2] [LE α] [DecidableLE α] [LT α]
    [DecidableLT α] (V Q : α → α) (Δt lo hi ε : α) (n : ℕ) (I : ℕ → α) (h₀ : α) (N : ℕ) :
    Except (ℕ × StepError α) (List (StepResult α)) :=
  routeFrom V Q Δt lo hi ε n I 0 h₀ N

/-- The level sequence of a route: `h₀`, then the reported levels (0 past the end). -/
def levels [OfNat α 0] (h₀ : α) (ss : List (StepResult α)) (j : ℕ) : α :=
  (h₀ :: ss.map StepResult.level).getD j 0

/-- The residual bounds of a route (0 past the end). -/
def resids [OfNat α 0] (ss : List (StepResult α)) (j : ℕ) : α :=
  (ss.map StepResult.resid).getD j 0

theorem levels_cons_succ [OfNat α 0] (h₀ : α) (s : StepResult α) (ss : List (StepResult α))
    (j : ℕ) : levels h₀ (s :: ss) (j + 1) = levels s.level ss j := by
  simp [levels]

theorem resids_cons_succ [OfNat α 0] (s : StepResult α) (ss : List (StepResult α)) (j : ℕ) :
    resids (s :: ss) (j + 1) = resids ss j := by
  simp [resids]

/-! ## One step -/

section Field

variable [Field α] [LinearOrder α] [IsStrictOrderedRing α]

/-- **What a solved step guarantees**: if `ψ` never falls on `[lo, hi]` and the step returns a
result `s`, then `lo ≤ lo′ ≤ level ≤ hi′ ≤ hi`, the level misses the step equation by at most
`s.resid`, and `s.resid ≤ ε` or the final bracket has width at most `(hi − lo)/2ⁿ`. -/
theorem solveStep_ok {ψ : α → α} {Δt lo hi r ε : α} {n : ℕ} {s : StepResult α}
    (hψ : MonotoneOn ψ (Set.Icc lo hi)) (h : solveStep ψ Δt lo hi r ε n = .ok s) :
    lo ≤ s.lo ∧ s.lo ≤ s.level ∧ s.level ≤ s.hi ∧ s.hi ≤ hi ∧ |ψ s.level - r| ≤ s.resid ∧
      (s.resid ≤ ε ∨ s.hi - s.lo ≤ (hi - lo) / 2 ^ n) := by
  unfold solveStep at h
  split at h
  · cases h
  · rename_i hc
    cases h
    obtain ⟨-, hlt, hlo, hhi⟩ := (checkBracket_eq_ok_iff ψ Δt lo hi r).1 hc
    have hab := hlt.le
    obtain ⟨h1, h2, h3, -, -⟩ := bisect_invariant (ε := ε) n hψ hab hlo hhi
    obtain ⟨m1, m2⟩ := mid_mem_Icc h2
    exact ⟨h1, m1, m2, h3, resid_bisect n hψ hab hlo hhi, bisect_width ψ r ε n hab⟩

omit [IsStrictOrderedRing α] in
/-- **A failed step reports a true reason**: each error from `solveStep` is the bracket check's
error, so `belowBottom` and `aboveTop` mean no level in `[lo, hi]` solves the step
(`Pond.no_root_of_belowBottom`, `Pond.no_root_of_aboveTop`). -/
theorem solveStep_error {ψ : α → α} {Δt lo hi r ε : α} {n : ℕ} {e : StepError α}
    (h : solveStep ψ Δt lo hi r ε n = .error e) : checkBracket ψ Δt lo hi r = .error e := by
  unfold solveStep at h
  split at h
  · rename_i e' he; cases h; exact he
  · cases h

/-- **Level error of a step**: if `ψ` rises strictly on `[lo, hi]` and `x` there solves the step
exactly, the reported level is within half the final bracket of `x`. -/
theorem solveStep_level_error {ψ : α → α} {Δt lo hi r ε x : α} {n : ℕ} {s : StepResult α}
    (hψ : StrictMonoOn ψ (Set.Icc lo hi)) (hx : x ∈ Set.Icc lo hi) (hfx : ψ x = r)
    (h : solveStep ψ Δt lo hi r ε n = .ok s) : |s.level - x| ≤ (s.hi - s.lo) / 2 := by
  unfold solveStep at h
  split at h
  · cases h
  · cases h
    exact mid_bisect_error n hψ (hx.1.trans hx.2) hx hfx

/-! ## The route -/

/-- **What a successful route guarantees**: if `ψ` never falls on `[lo, hi]` and the route of `N`
steps returns `ss`, then `ss` has `N` results, and for every step `j < N` the new level is in
`[lo, hi]` and misses the level form of eq. 17-3 by at most the reported `ρ_j`, and `ρ_j ≤ ε` or
step `j`'s final bracket has width at most `(hi − lo)/2ⁿ`. -/
theorem routeFrom_ok {V Q : α → α} {Δt lo hi ε : α} {n : ℕ} {I : ℕ → α}
    (hψ : MonotoneOn (psi V Q Δt) (Set.Icc lo hi)) :
    ∀ (N k : ℕ) (h : α) (ss : List (StepResult α)),
      routeFrom V Q Δt lo hi ε n I k h N = .ok ss →
      ss.length = N ∧ ∀ j < N,
        levels h ss (j + 1) ∈ Set.Icc lo hi ∧
        |psi V Q Δt (levels h ss (j + 1)) -
            rhs V Q Δt (I (k + j)) (I (k + j + 1)) (levels h ss j)| ≤ resids ss j ∧
        (resids ss j ≤ ε ∨ ∃ s ∈ ss, s.hi - s.lo ≤ (hi - lo) / 2 ^ n) := by
  intro N
  induction N with
  | zero =>
    intro k h ss hr
    simp only [routeFrom, Except.ok.injEq] at hr
    subst hr; simp
  | succ N ih =>
    intro k h ss hr
    simp only [routeFrom] at hr
    split at hr
    · cases hr
    · rename_i s hs
      split at hr
      · cases hr
      · rename_i ss' hss'
        cases hr
        obtain ⟨hlen, hrest⟩ := ih (k + 1) s.level ss' hss'
        obtain ⟨b1, b2, b3, b4, b5, b6⟩ := solveStep_ok hψ hs
        refine ⟨by simp [hlen], ?_⟩
        intro j hj
        cases j with
        | zero =>
          simp only [levels, List.map_cons, List.getD_cons_succ, List.getD_cons_zero, resids,
            Nat.add_zero]
          refine ⟨⟨b1.trans b2, b3.trans b4⟩, b5, ?_⟩
          rcases b6 with h6 | h6
          · exact Or.inl h6
          · exact Or.inr ⟨s, List.mem_cons_self .., h6⟩
        | succ j =>
          obtain ⟨c1, c2, c3⟩ := hrest j (by omega)
          rw [levels_cons_succ, levels_cons_succ, resids_cons_succ]
          refine ⟨c1, ?_, ?_⟩
          · have e1 : k + (j + 1) = k + 1 + j := by omega
            rw [e1]; exact c2
          · rcases c3 with h6 | ⟨t, ht, h6⟩
            · exact Or.inl h6
            · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, h6⟩

/-- `routeFrom_ok` for the route from step 0. -/
theorem route_ok {V Q : α → α} {Δt lo hi ε : α} {n : ℕ} {I : ℕ → α} {h₀ : α} {N : ℕ}
    {ss : List (StepResult α)} (hψ : MonotoneOn (psi V Q Δt) (Set.Icc lo hi))
    (hr : route V Q Δt lo hi ε n I h₀ N = .ok ss) :
    ss.length = N ∧ ∀ j < N,
      levels h₀ ss (j + 1) ∈ Set.Icc lo hi ∧
      |psi V Q Δt (levels h₀ ss (j + 1)) - rhs V Q Δt (I j) (I (j + 1)) (levels h₀ ss j)| ≤
        resids ss j := by
  obtain ⟨hl, h⟩ := routeFrom_ok hψ N 0 h₀ ss hr
  refine ⟨hl, fun j hj => ?_⟩
  obtain ⟨a, b, -⟩ := h j hj
  simp only [Nat.zero_add] at b
  exact ⟨a, b⟩

/-! ## Approximate mass balance -/

/-- One step's residual, times `Δt`, is that step's mass error:
`Δt (ψ(h₂) − r) = V(h₂) − V(h₁) + Δt (Q(h₁) + Q(h₂))/2 − Δt (I₁ + I₂)/2`. -/
theorem step_mass_error {V Q : α → α} {Δt : α} (hΔt : 0 < Δt) (I₁ I₂ h₁ h₂ : α) :
    Δt * (psi V Q Δt h₂ - rhs V Q Δt I₁ I₂ h₁) =
      V h₂ - V h₁ + Δt / 2 * (Q h₁ + Q h₂) - Δt / 2 * (I₁ + I₂) := by
  unfold psi rhs phi
  field_simp
  ring

/-- **Approximate mass balance**: if every step `j < N` misses the level form of eq. 17-3 by at
most `ρ_j`, then (inflow volume) − (outflow volume) − (change in storage) is at most
`Δt Σ ρ_j` in size. With `ρ = 0` this is `IsRoutingH.mass_balance`. -/
theorem approx_mass_balance {V Q : α → α} {Δt : α} (hΔt : 0 < Δt) (I h ρ : ℕ → α) (N : ℕ)
    (hstep : ∀ j < N, |psi V Q Δt (h (j + 1)) - rhs V Q Δt (I j) (I (j + 1)) (h j)| ≤ ρ j) :
    |∑ j ∈ Finset.range N, Δt / 2 * (I j + I (j + 1)) -
        ∑ j ∈ Finset.range N, Δt / 2 * (Q (h j) + Q (h (j + 1))) - (V (h N) - V (h 0))| ≤
      Δt * ∑ j ∈ Finset.range N, ρ j := by
  set e : ℕ → α := fun j => psi V Q Δt (h (j + 1)) - rhs V Q Δt (I j) (I (j + 1)) (h j)
  have key : ∀ M, ∑ j ∈ Finset.range M, Δt / 2 * (I j + I (j + 1)) -
      ∑ j ∈ Finset.range M, Δt / 2 * (Q (h j) + Q (h (j + 1))) - (V (h M) - V (h 0)) =
      -(Δt * ∑ j ∈ Finset.range M, e j) := by
    intro M
    induction M with
    | zero => simp
    | succ M ihM =>
      have hM : Δt * e M = _ := step_mass_error hΔt (I M) (I (M + 1)) (h M) (h (M + 1))
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
      linarith
  rw [key, abs_neg, abs_mul, abs_of_pos hΔt]
  refine mul_le_mul_of_nonneg_left ?_ hΔt.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  exact hstep j (Finset.mem_range.1 hj)

/-! ## Errors do not grow faster than they are made -/

/-- Two changes of the same sign: their difference is no larger than their sum. -/
theorem abs_sub_le_of_sameSign {a b : α} (h : (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)) :
    |a - b| ≤ |a + b| ∧ |a| ≤ |a + b| ∧ |b| ≤ |a + b| := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [abs_of_nonneg (add_nonneg ha hb), abs_of_nonneg ha, abs_of_nonneg hb, abs_le]
    refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rw [abs_of_nonpos (add_nonpos ha hb), abs_of_nonpos ha, abs_of_nonpos hb, abs_le]
    refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Over a set where storage and outflow never fall, the storage half and the outflow half of a
change in `ψ` have the same sign. -/
theorem sameSign_of_monotone {V Q : α → α} {s : Set α} {Δt : α} (hΔt : 0 < Δt)
    (hV : MonotoneOn V s) (hQ : MonotoneOn Q s) {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
    (0 ≤ (V x - V y) / Δt ∧ 0 ≤ (Q x - Q y) / 2) ∨ ((V x - V y) / Δt ≤ 0 ∧ (Q x - Q y) / 2 ≤ 0) := by
  rcases le_total x y with hxy | hxy
  · right
    exact ⟨div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hV hx hy hxy)) hΔt.le,
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hQ hx hy hxy)) zero_le_two⟩
  · left
    exact ⟨div_nonneg (sub_nonneg.2 (hV hy hx hxy)) hΔt.le,
      div_nonneg (sub_nonneg.2 (hQ hy hx hxy)) zero_le_two⟩

omit [LinearOrder α] [IsStrictOrderedRing α] in
theorem psi_sub (V Q : α → α) (Δt x y : α) :
    psi V Q Δt x - psi V Q Δt y = (V x - V y) / Δt + (Q x - Q y) / 2 := by
  unfold psi; ring

omit [LinearOrder α] [IsStrictOrderedRing α] in
theorem phi_sub (V Q : α → α) (Δt x y : α) :
    phi V Q Δt x - phi V Q Δt y = (V x - V y) / Δt - (Q x - Q y) / 2 := by
  unfold phi; ring

/-- **The carried term never enlarges a difference**: if storage and outflow never fall on `s`
and `Δt > 0`, then `|φ(x) − φ(y)| ≤ |ψ(x) − ψ(y)|` for levels `x, y` in `s`. (`ψ` and `φ` differ
only in the sign of the outflow half, and the two halves change in the same direction.) -/
theorem phi_sub_le {V Q : α → α} {s : Set α} {Δt : α} (hΔt : 0 < Δt) (hV : MonotoneOn V s)
    (hQ : MonotoneOn Q s) {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
    |phi V Q Δt x - phi V Q Δt y| ≤ |psi V Q Δt x - psi V Q Δt y| := by
  rw [phi_sub, psi_sub]
  exact (abs_sub_le_of_sameSign (sameSign_of_monotone hΔt hV hQ hx hy)).1

/-- **Outflow from ψ**: `|Q(x) − Q(y)| ≤ 2 |ψ(x) − ψ(y)|`. -/
theorem Q_sub_le {V Q : α → α} {s : Set α} {Δt : α} (hΔt : 0 < Δt) (hV : MonotoneOn V s)
    (hQ : MonotoneOn Q s) {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
    |Q x - Q y| ≤ 2 * |psi V Q Δt x - psi V Q Δt y| := by
  rw [psi_sub]
  have h := (abs_sub_le_of_sameSign (sameSign_of_monotone hΔt hV hQ hx hy)).2.2
  rw [abs_div, abs_two] at h
  linarith

/-- **Storage from ψ**: `|V(x) − V(y)| ≤ Δt |ψ(x) − ψ(y)|`. -/
theorem V_sub_le {V Q : α → α} {s : Set α} {Δt : α} (hΔt : 0 < Δt) (hV : MonotoneOn V s)
    (hQ : MonotoneOn Q s) {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
    |V x - V y| ≤ Δt * |psi V Q Δt x - psi V Q Δt y| := by
  rw [psi_sub]
  have h := (abs_sub_le_of_sameSign (sameSign_of_monotone hΔt hV hQ hx hy)).2.1
  rw [abs_div, abs_of_pos hΔt, div_le_iff₀ hΔt] at h
  linarith [mul_comm Δt |(V x - V y) / Δt + (Q x - Q y) / 2|]

/-- **Level from ψ**: if storage grows at least `A > 0` per unit rise on `s` (the water surface is
never smaller than `A`), then `|x − y| ≤ (Δt / A) |ψ(x) − ψ(y)|`. -/
theorem level_sub_le {V Q : α → α} {s : Set α} {Δt A : α} (hΔt : 0 < Δt) (hA : 0 < A)
    (hV : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → A * (y - x) ≤ V y - V x) (hQ : MonotoneOn Q s) {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) : |x - y| ≤ Δt / A * |psi V Q Δt x - psi V Q Δt y| := by
  have hVm : MonotoneOn V s := fun a ha b hb hab => by
    have := hV a ha b hb hab; nlinarith [mul_nonneg hA.le (sub_nonneg.2 hab)]
  have hVd := V_sub_le hΔt hVm hQ hx hy
  have hAx : A * |x - y| ≤ |V x - V y| := by
    rcases le_total x y with hxy | hxy
    · have := hV x hx y hy hxy
      rw [abs_of_nonpos (sub_nonpos.2 hxy), abs_of_nonpos (sub_nonpos.2 (hVm hx hy hxy))]
      linarith
    · have := hV y hy x hx hxy
      rw [abs_of_nonneg (sub_nonneg.2 hxy), abs_of_nonneg (sub_nonneg.2 (hVm hy hx hxy))]
      linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hA]
  linarith [mul_comm A |x - y|]

/-- **Errors do not grow faster than they are made**: take two routings `h` (inflow `I`, step
residuals at most `ρ`) and `g` (inflow `J`, residuals at most `σ`), with all levels in a set where
storage and outflow never fall. Then after `N` steps
`|ψ(h_N) − ψ(g_N)| ≤ |ψ(h₀) − ψ(g₀)| + Σ_{j<N} (|(I_j + I_{j+1}) − (J_j + J_{j+1})|/2 + ρ_j + σ_j)`.
A difference is carried forward without being enlarged, for every `Δt > 0`. -/
theorem psi_diff_le {V Q : α → α} {s : Set α} {Δt : α} (hΔt : 0 < Δt) (hV : MonotoneOn V s)
    (hQ : MonotoneOn Q s) (I J h g ρ σ : ℕ → α) (N : ℕ)
    (hs : ∀ j ≤ N, h j ∈ s ∧ g j ∈ s)
    (hh : ∀ j < N, |psi V Q Δt (h (j + 1)) - rhs V Q Δt (I j) (I (j + 1)) (h j)| ≤ ρ j)
    (hg : ∀ j < N, |psi V Q Δt (g (j + 1)) - rhs V Q Δt (J j) (J (j + 1)) (g j)| ≤ σ j) :
    |psi V Q Δt (h N) - psi V Q Δt (g N)| ≤ |psi V Q Δt (h 0) - psi V Q Δt (g 0)| +
      ∑ j ∈ Finset.range N, (|(I j + I (j + 1)) - (J j + J (j + 1))| / 2 + ρ j + σ j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have ih' := ih (fun j hj => hs j (by omega)) (fun j hj => hh j (by omega))
      (fun j hj => hg j (by omega))
    have h1 := hh N (by omega)
    have h2 := hg N (by omega)
    have hp := phi_sub_le hΔt hV hQ (hs N (by omega)).1 (hs N (by omega)).2
    have hr : |rhs V Q Δt (I N) (I (N + 1)) (h N) - rhs V Q Δt (J N) (J (N + 1)) (g N)| ≤
        |(I N + I (N + 1)) - (J N + J (N + 1))| / 2 +
          |phi V Q Δt (h N) - phi V Q Δt (g N)| := by
      unfold rhs
      have : (I N + I (N + 1)) / 2 + phi V Q Δt (h N) - ((J N + J (N + 1)) / 2 +
          phi V Q Δt (g N)) = ((I N + I (N + 1)) - (J N + J (N + 1))) / 2 +
          (phi V Q Δt (h N) - phi V Q Δt (g N)) := by ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_two]
    rw [Finset.sum_range_succ]
    have tri : |psi V Q Δt (h (N + 1)) - psi V Q Δt (g (N + 1))| ≤
        |psi V Q Δt (h (N + 1)) - rhs V Q Δt (I N) (I (N + 1)) (h N)| +
        |rhs V Q Δt (I N) (I (N + 1)) (h N) - rhs V Q Δt (J N) (J (N + 1)) (g N)| +
        |psi V Q Δt (g (N + 1)) - rhs V Q Δt (J N) (J (N + 1)) (g N)| := by
      have := abs_sub_le (psi V Q Δt (h (N + 1))) (rhs V Q Δt (I N) (I (N + 1)) (h N))
        (psi V Q Δt (g (N + 1)))
      have := abs_sub_le (rhs V Q Δt (I N) (I (N + 1)) (h N))
        (rhs V Q Δt (J N) (J (N + 1)) (g N)) (psi V Q Δt (g (N + 1)))
      rw [abs_sub_comm (rhs V Q Δt (J N) (J (N + 1)) (g N))] at this
      linarith
    linarith

/-- **The solver's error against the exact routing**: if the route returns `ss`, the exact
routing `x` (same inflow, same start `h₀`) stays in `[lo, hi]`, and storage and outflow never fall
there, then after `N` steps the computed `ψ` is within `Σ ρ_j` of the exact one, and the computed
outflow within `2 Σ ρ_j`. -/
theorem route_error {V Q : α → α} {Δt lo hi ε : α} {n : ℕ} {I : ℕ → α} {h₀ : α} {N : ℕ}
    {ss : List (StepResult α)} {x : ℕ → α} (hΔt : 0 < Δt) (hV : MonotoneOn V (Set.Icc lo hi))
    (hQ : MonotoneOn Q (Set.Icc lo hi)) (h₀mem : h₀ ∈ Set.Icc lo hi)
    (hr : route V Q Δt lo hi ε n I h₀ N = .ok ss) (hx0 : x 0 = h₀)
    (hxs : ∀ j ≤ N, x j ∈ Set.Icc lo hi)
    (hx : ∀ j < N, psi V Q Δt (x (j + 1)) = rhs V Q Δt (I j) (I (j + 1)) (x j)) :
    |psi V Q Δt (levels h₀ ss N) - psi V Q Δt (x N)| ≤ ∑ j ∈ Finset.range N, resids ss j ∧
      |Q (levels h₀ ss N) - Q (x N)| ≤ 2 * ∑ j ∈ Finset.range N, resids ss j := by
  have hψ : MonotoneOn (psi V Q Δt) (Set.Icc lo hi) := fun a ha b hb hab => by
    unfold psi
    have := div_le_div_of_nonneg_right (hV ha hb hab) hΔt.le
    have := div_le_div_of_nonneg_right (hQ ha hb hab) (zero_le_two (α := α))
    linarith
  obtain ⟨-, hstep⟩ := route_ok hψ hr
  have hmem : ∀ j ≤ N, levels h₀ ss j ∈ Set.Icc lo hi ∧ x j ∈ Set.Icc lo hi := by
    intro j hj
    refine ⟨?_, hxs j hj⟩
    cases j with
    | zero => simpa [levels] using h₀mem
    | succ j => exact (hstep j (by omega)).1
  have hd := psi_diff_le hΔt hV hQ I I (levels h₀ ss) x (resids ss) (fun _ => 0) N hmem
    (fun j hj => (hstep j hj).2) (fun j hj => by simp [hx j hj])
  have h0 : levels h₀ ss 0 = h₀ := by simp [levels]
  simp only [h0, hx0, sub_self, abs_zero, zero_div, add_zero, zero_add] at hd
  refine ⟨hd, ?_⟩
  exact (Q_sub_le hΔt hV hQ (hmem N le_rfl).1 (hmem N le_rfl).2).trans
    (mul_le_mul_of_nonneg_left hd zero_le_two)

end Field

/-! ## Checks on NEH Example 17-2 (exact arithmetic) -/

/-- Example 17-2 inflow (Table 17-12, column 2), row `j`; rows 0–9 are 0.0–4.5 days at
`Δt = 0.5` day. -/
def ex172In (j : ℕ) : ℚ := ex172I.getD j 0

/-- The solver on Example 17-2 from 0 to 4.5 days (`Δt = 0.5` day, bracket 580–595 ft, 30
bisection passes, start at the 580-ft bottom), computed from the inflow alone. -/
def ex172Run : Except (ℕ × StepError ℚ) (List (StepResult ℚ)) :=
  route ex172V ex172Q (1 / 2) 580 595 0 30 ex172In 580 9

/-- Every step's residual bound is at most `ρ`, and every computed outflow is within `δ` of the
printed outflow (Table 17-12, column 5, rows 1–9). -/
def ex172RunCheck (ρ δ : ℚ) : Bool :=
  match ex172Run with
  | .ok ss => ss.length == 9 &&
      ((List.range 9).zip ss).all fun p =>
        decide (p.2.resid ≤ ρ) && decide (|ex172Q p.2.level - ex172Out.getD (p.1 + 1) 0| ≤ δ)
  | .error _ => false

/-- **The solver reproduces Example 17-2 to 4.5 days**: computed from the inflow alone, every
step's residual bound is below 0.001 ft³/s and every outflow is within 1 ft³/s of the printed
value (the handbook rounds to whole ft³/s and carries its rounded outflows forward). -/
theorem ex172_run : ex172RunCheck (1 / 1000) 1 = true := by
  decide +kernel

/-- **Failures are named, with the step number**: twenty times the Example 17-2 inflow overtops
the 595-ft table in step 2 (1.0 to 1.5 days), where the top of the table has ψ = 2,549.5 ft³/s;
a 5-day step from 590 ft with no inflow asks for negative outflow in step 0
(`r = −51.28 ft³/s` against 0 at the bottom); `Δt = 0` is invalid input in step 0. -/
theorem ex172_run_errors :
    (match route ex172V ex172Q (1 / 2) 580 595 0 30 (fun j => 20 * ex172In j) 580 9 with
      | .error (2, .aboveTop _ t) => decide (t = 2549.5) | _ => false) = true ∧
    (match route ex172V ex172Q 5 580 595 0 30 (fun _ => 0) 590 3 with
      | .error (0, .belowBottom r b) => decide (r = -1282 / 25 ∧ b = 0) | _ => false) = true ∧
    (match route ex172V ex172Q 0 580 595 0 30 ex172In 580 3 with
      | .error (0, .invalidInput) => true | _ => false) = true := by
  decide +kernel

end Solver

end Routing
