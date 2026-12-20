/-
Routing — Step 7: bisection for one routing step, with termination, an invariant, and error
bounds (Stage A, gap 2).

Bisection finds the level `x` with `f(x) = r` for a function `f` that never falls, starting from a
bracket `[a, b]` with `f(a) ≤ r ≤ f(b)` (checked by `Pond.checkBracket`). Each pass halves the
bracket and keeps the half that still brackets `r`.

The number of passes `n` is part of the definition, so the loop ends by construction; there is no
open-ended "repeat until the bracket is small" loop. That matters on a computer: Float numbers
near 590 ft are about 1.1 × 10⁻¹³ ft apart, so a 1-ft bracket stops shrinking after about 43
halvings and a tolerance below that spacing would never be reached. The loop also stops early
when `f(b) − f(a) ≤ ε` (a tolerance in flow units), or when the midpoint does not land strictly
inside the bracket (which happens on a computer only, once the bracket is a few Float spacings
wide).

Main results: the bracket always contains `r` between its end values and stays inside the
starting bracket, for any ordered number type and whatever the arithmetic computes (so rounding
cannot break it). Over any ordered field (exact fractions, real numbers): it either meets the
tolerance or has width at most `(b − a)/2ⁿ`; the exact root lies in it, and the returned midpoint is within
half its width of the root; the residual `|f(mid) − r|` is at most `f(b′) − f(a′)`, which the
solver reports; `n ≥ log₂((b − a)/δ)` passes give width at most `δ`.

No theorem here applies to Float directly; `bisect_invariant` applies to any linearly ordered
number type, whatever its arithmetic, and `FloatModel.lean` uses it for rounded arithmetic.

Units: those of the level and of `f`.
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Routing

namespace Bisection

variable {α : Type*}

/-- **Bisection with `n` passes** for `f(x) = r` on `[a, b]`: stop when `f(b) − f(a) ≤ ε` or when
the midpoint `a + (b − a)/2` is not strictly inside; otherwise keep `[mid, b]` if `f(mid) ≤ r`,
else `[a, mid]`. Returns the final bracket. -/
def bisect [Add α] [Sub α] [Div α] [OfNat α 2] [LE α] [DecidableLE α] [LT α] [DecidableLT α]
    (f : α → α) (r ε : α) : ℕ → α → α → α × α
  | 0, a, b => (a, b)
  | n + 1, a, b =>
    if f b - f a ≤ ε then (a, b)
    else
      let m := a + (b - a) / 2
      if ¬ (a < m ∧ m < b) then (a, b)
      else if f m ≤ r then bisect f r ε n m b else bisect f r ε n a m

/-- The midpoint of a bracket, `a + (b − a)/2`. -/
def mid [Add α] [Sub α] [Div α] [OfNat α 2] (p : α × α) : α := p.1 + (p.2 - p.1) / 2

/-! ## The invariant needs only the order -/

section Order

variable [Add α] [Sub α] [Div α] [OfNat α 2] [LinearOrder α]

/-- **The bracket invariant**: if `f(a) ≤ r ≤ f(b)`, the final bracket `[a′, b′]` lies inside
`[a, b]` and still has `f(a′) ≤ r ≤ f(b′)`.

Where the arithmetic is wrong, the loop is still right. This uses only the order of the numbers and the loop's own checks; it holds **whatever `+`, `−` and `/` compute** and
for **any function `f`**, monotone or not. So rounding in the midpoint `a + (b − a)/2` or in the
evaluation of `f` cannot make the final bracket lose `r`: the bracket is always one whose computed
end values straddle `r`. (On a computer this needs only that comparisons of non-NaN numbers are
exact, which IEEE-754 requires; Lean cannot prove that about its opaque `Float`.) -/
theorem bisect_invariant {f : α → α} {r ε : α} (n : ℕ) {a b : α}
    (hab : a ≤ b) (ha : f a ≤ r) (hb : r ≤ f b) :
    a ≤ (bisect f r ε n a b).1 ∧ (bisect f r ε n a b).1 ≤ (bisect f r ε n a b).2 ∧
      (bisect f r ε n a b).2 ≤ b ∧ f (bisect f r ε n a b).1 ≤ r ∧
      r ≤ f (bisect f r ε n a b).2 := by
  induction n generalizing a b with
  | zero => exact ⟨le_rfl, hab, le_rfl, ha, hb⟩
  | succ n ih =>
    simp only [bisect]
    split_ifs with h1 h2 h3
    · exact ⟨le_rfl, hab, le_rfl, ha, hb⟩
    · obtain ⟨hm1, hm2⟩ := h2
      have := ih hm2.le h3 hb
      exact ⟨hm1.le.trans this.1, this.2.1, this.2.2.1, this.2.2.2⟩
    · push Not at h3
      obtain ⟨hm1, hm2⟩ := h2
      have := ih hm1.le ha h3.le
      exact ⟨this.1, this.2.1, this.2.2.1.trans hm2.le, this.2.2.2⟩
    · exact ⟨le_rfl, hab, le_rfl, ha, hb⟩

end Order

section Field

variable [Field α] [LinearOrder α] [IsStrictOrderedRing α]

/-- The midpoint lies strictly inside a non-empty bracket. -/
theorem mid_mem {a b : α} (h : a < b) : a < a + (b - a) / 2 ∧ a + (b - a) / 2 < b := by
  constructor <;> linarith [half_pos (sub_pos.2 h)]

/-- The midpoint lies inside the bracket. -/
theorem mid_mem_Icc {p : α × α} (h : p.1 ≤ p.2) : p.1 ≤ mid p ∧ mid p ≤ p.2 := by
  unfold mid
  constructor <;> linarith [div_nonneg (sub_nonneg.2 h) (zero_le_two (α := α))]

/-- **Width**: the final bracket either meets the flow tolerance, `f(b′) − f(a′) ≤ ε`, or has
width at most `(b − a)/2ⁿ` (each pass halves it). -/
theorem bisect_width (f : α → α) (r ε : α) (n : ℕ) {a b : α} (hab : a ≤ b) :
    f (bisect f r ε n a b).2 - f (bisect f r ε n a b).1 ≤ ε ∨
      (bisect f r ε n a b).2 - (bisect f r ε n a b).1 ≤ (b - a) / 2 ^ n := by
  induction n generalizing a b with
  | zero => right; simp [bisect]
  | succ n ih =>
    simp only [bisect]
    split_ifs with h1 h2 h3
    · exact Or.inl h1
    · rcases ih h2.2.le with h | h
      · exact Or.inl h
      · right
        convert h using 1
        rw [pow_succ]; field_simp; ring
    · rcases ih h2.1.le with h | h
      · exact Or.inl h
      · right
        convert h using 1
        rw [pow_succ]; field_simp; ring
    · right
      have hba : a = b := by
        by_contra hne
        exact h2 (mid_mem (lt_of_le_of_ne hab hne))
      subst hba; simp

/-- **The root is in the final bracket**: if `f` rises strictly on `[a, b]` and `x` in `[a, b]`
solves `f(x) = r`, then `a′ ≤ x ≤ b′`. -/
theorem root_mem_bisect {f : α → α} {r ε x : α} (n : ℕ) {a b : α}
    (hf : StrictMonoOn f (Set.Icc a b)) (hab : a ≤ b) (hx : x ∈ Set.Icc a b) (hfx : f x = r) :
    (bisect f r ε n a b).1 ≤ x ∧ x ≤ (bisect f r ε n a b).2 := by
  have ha : f a ≤ r := hfx ▸ hf.monotoneOn ⟨le_rfl, hab⟩ hx hx.1
  have hb : r ≤ f b := hfx ▸ hf.monotoneOn hx ⟨hab, le_rfl⟩ hx.2
  obtain ⟨h1, h2, h3, h4, h5⟩ := bisect_invariant (ε := ε) n hab ha hb
  constructor
  · by_contra hlt
    push Not at hlt
    have := hf hx ⟨h1, h2.trans h3⟩ hlt
    linarith
  · by_contra hlt
    push Not at hlt
    have := hf ⟨h1.trans h2, h3⟩ hx hlt
    linarith

/-- **Level error**: the returned midpoint is within half the final width of the exact root. -/
theorem mid_bisect_error {f : α → α} {r ε x : α} (n : ℕ) {a b : α}
    (hf : StrictMonoOn f (Set.Icc a b)) (hab : a ≤ b) (hx : x ∈ Set.Icc a b) (hfx : f x = r) :
    |mid (bisect f r ε n a b) - x| ≤
      ((bisect f r ε n a b).2 - (bisect f r ε n a b).1) / 2 := by
  obtain ⟨h1, h2⟩ := root_mem_bisect (ε := ε) n hf hab hx hfx
  unfold mid
  rw [abs_le]; constructor <;> linarith

/-- **Residual bound**: the returned midpoint misses the target `r` by at most the spread of `f`
over the final bracket, `|f(mid) − r| ≤ f(b′) − f(a′)`. The solver computes and reports this
number. -/
theorem resid_bisect {f : α → α} {r ε : α} (n : ℕ) {a b : α}
    (hf : MonotoneOn f (Set.Icc a b)) (hab : a ≤ b) (ha : f a ≤ r) (hb : r ≤ f b) :
    |f (mid (bisect f r ε n a b)) - r| ≤
      f (bisect f r ε n a b).2 - f (bisect f r ε n a b).1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := bisect_invariant (ε := ε) n hab ha hb
  obtain ⟨m1, m2⟩ := mid_mem_Icc h2
  have hm1 := hf ⟨h1, h2.trans h3⟩ ⟨h1.trans m1, m2.trans h3⟩ m1
  have hm2 := hf ⟨h1.trans m1, m2.trans h3⟩ ⟨h1.trans h2, h3⟩ m2
  rw [abs_le]; constructor <;> linarith

/-- **Residual with a slope bound**: if `f` changes by at most `K` per unit level on `[a, b]`
(for the riser, `K` from `riserQ_lipschitz`), then after `n` passes the residual is at most
`max ε (K (b − a)/2ⁿ)`. -/
theorem resid_bisect_of_slope {f : α → α} {r ε K : α} (n : ℕ) {a b : α}
    (hf : MonotoneOn f (Set.Icc a b)) (hK : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y →
      f y - f x ≤ K * (y - x)) (hK0 : 0 ≤ K) (hab : a ≤ b) (ha : f a ≤ r) (hb : r ≤ f b) :
    |f (mid (bisect f r ε n a b)) - r| ≤ max ε (K * ((b - a) / 2 ^ n)) := by
  obtain ⟨h1, h2, h3, -, -⟩ := bisect_invariant (ε := ε) n hab ha hb
  refine (resid_bisect n hf hab ha hb).trans ?_
  rcases bisect_width f r ε n hab with h | h
  · exact le_max_of_le_left h
  · refine le_max_of_le_right ?_
    exact (hK _ ⟨h1, h2.trans h3⟩ _ ⟨h1.trans h2, h3⟩ h2).trans
      (mul_le_mul_of_nonneg_left h hK0)

/-- **How many passes**: if `2ⁿ ≥ (b − a)/δ` with `δ > 0`, then `(b − a)/2ⁿ ≤ δ`. A 10-ft bracket
needs `n = 34` passes for `δ = 10⁻⁹` ft. -/
theorem width_le_of_pow {a b δ : α} (n : ℕ) (hδ : 0 < δ) (hn : (b - a) / δ ≤ 2 ^ n) :
    (b - a) / 2 ^ n ≤ δ := by
  rw [div_le_iff₀ hδ] at hn
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_comm δ ((2 : α) ^ n)]

end Field

end Bisection

end Routing
