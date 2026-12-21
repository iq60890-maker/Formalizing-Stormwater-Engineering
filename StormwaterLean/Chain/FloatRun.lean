/-
Chain (Stage B) — Step 5: what Float needs to run the chain.

Author: Eswar Chandra Pudur Vrushailapathi.

The chain (`runChain`) is written once for any number type. To run it on the computer's own
arithmetic (IEEE-754 double precision, Lean's `Float`) Float needs two operations that Lean does
not provide:

* `NatCast Float`: turning the step counter `k` into the time `k · Δt` of a unit hydrograph
  ordinate (`uhOrdinates`). It uses `Nat.toFloat`, which is exact for every `k < 2⁵³`.
* `HPow Float ℕ Float`: the square in the runoff equation `(P − λS)²`. It is repeated
  multiplication starting from `x` itself, so `x² = x · x` costs exactly one rounded
  multiplication, which is what the rounding model in `Chain/FloatModel.lean` assumes.

Both are `scoped`: they are active only where `open Chain.FloatRun` is written, so they cannot
change the meaning of any other file. Nothing here is a theorem; Lean cannot prove anything about
`Float`.
-/
import StormwaterLean.Chain.Route
import StormwaterLean.Routing.FloatRun

namespace Chain

namespace FloatRun

/-- `x ^ n` on Float by repeated multiplication: `x ^ 0 = 1`, `x ^ 1 = x`,
`x ^ (n + 2) = x ^ (n + 1) * x` (so `x ^ 2 = x * x`, one rounding). -/
def npowF : ℕ → Float → Float
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => npowF (n + 1) x * x

/-- Natural-number powers of a Float (used for the square in the runoff equation). -/
scoped instance : HPow Float ℕ Float := ⟨fun x n => npowF n x⟩

/-- A natural number as a Float (exact below `2⁵³`); used for the times `k · Δt`. -/
scoped instance : NatCast Float := ⟨Nat.toFloat⟩

end FloatRun

end Chain
