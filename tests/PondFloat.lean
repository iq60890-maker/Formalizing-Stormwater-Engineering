/-
Float tests for `Routing/Pond.lean` (Stage A, gap 3).

Author: Eswar Chandra Pudur Vrushailapathi.

Measurements, not proofs. The same `psi` and `checkBracket` that the theorems are about run here
on Float with NEH Example 17-2 (Table 17-11, `Δt = 0.5` day, bracket 580–595 ft).
Run: `lake env lean tests/PondFloat.lean`.
-/
import StormwaterLean.Routing.Pond

namespace Routing.Pond.FloatTest

open Routing.Table

def toF (q : ℚ) : Float := Float.ofInt q.num / Float.ofNat q.den
def tabF (xs ys : List ℚ) : List (Float × Float) := (xs.zip ys).map fun p => (toF p.1, toF p.2)

def V (h : Float) : Float := (seg (tabF ex172E ex172St) h).getD 0.0
def Q (h : Float) : Float := (seg (tabF ex172E ex172O) h).getD 0.0
def ψ : Float → Float := psi V Q 0.5

/-- Is the check result the given kind of outcome? -/
def kind : Except (StepError Float) Unit → String
  | .ok _ => "ok"
  | .error .invalidInput => "invalidInput"
  | .error (.belowBottom _ _) => "belowBottom"
  | .error (.aboveTop _ _) => "aboveTop"

#eval (ψ 580.0, ψ 595.0)

-- Ends of the bracket: ψ(580) = 0 and ψ(595) = 2549.5, as in exact arithmetic.
#guard ψ 580.0 == 0.0 && ψ 595.0 == 2549.5
-- The printed step at 4.5 days passes; the ends pass; overtopping and too-long Δt are named.
#guard kind (checkBracket ψ 0.5 580.0 595.0 603.0) == "ok"
#guard kind (checkBracket ψ 0.5 580.0 595.0 0.0) == "ok"
#guard kind (checkBracket ψ 0.5 580.0 595.0 2549.5) == "ok"
#guard kind (checkBracket ψ 0.5 580.0 595.0 2600.0) == "aboveTop"
#guard kind (checkBracket ψ 0.5 580.0 595.0 (-1.0)) == "belowBottom"
-- Invalid input: Δt = 0, Δt = NaN, empty bracket, NaN right-hand side (e.g. a NaN inflow),
-- and +∞ (an overflowing inflow) is reported as above the top.
#guard kind (checkBracket (psi V Q 0.0) 0.0 580.0 595.0 603.0) == "invalidInput"
#guard kind (checkBracket (psi V Q (0.0 / 0.0)) (0.0 / 0.0) 580.0 595.0 603.0) == "invalidInput"
#guard kind (checkBracket ψ 0.5 595.0 580.0 603.0) == "invalidInput"
#guard kind (checkBracket ψ 0.5 580.0 595.0 (rhs V Q 0.5 (0.0 / 0.0) 0.0 580.0)) == "invalidInput"
#guard kind (checkBracket ψ 0.5 580.0 595.0 (1.0 / 0.0)) == "aboveTop"
-- ψ never falls at 15,001 levels from 580 to 595 ft (Float).
#guard let hs := (List.range 15001).map fun i => 580.0 + i.toFloat / 1000.0;
  let ps := hs.map ψ; (ps.zip ps.tail).all fun p => p.1 < p.2

end Routing.Pond.FloatTest
