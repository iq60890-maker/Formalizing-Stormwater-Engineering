/-
Float tests for `Routing/Table.lean` (Stage A, gap 5).

Author: Eswar Chandra Pudur Vrushailapathi.

These are measurements, not proofs. Lean cannot prove anything about `Float` (its operations
are opaque calls into C), so each check below runs the same `lookup` and `validate` code on
`Float` and compares it with the exact `ℚ` run, or checks a property at many sample points.
`#guard` fails the file if a check is false. Run: `lake env lean tests/TableFloat.lean`.
-/
import StormwaterLean.Routing.Table

namespace Routing.Table.FloatTest

/-- A fraction as a Float. -/
def toF (q : ℚ) : Float := Float.ofInt q.num / Float.ofNat q.den

/-- Pair two `ℚ` columns as a Float table. -/
def tabF (xs ys : List ℚ) : List (Float × Float) := (xs.zip ys).map fun p => (toF p.1, toF p.2)

/-- The Float reading, or NaN when the lookup fails. -/
def readF (t : List (Float × Float)) (x : Float) : Float :=
  match lookup t x with | .ok y => y | .error _ => 0.0 / 0.0

/-- Example 17-2: elevation (ft) → storage (ft³/s-days), Float and exact. -/
def stF : List (Float × Float) := tabF ex172E ex172St
/-- Storage → elevation (swapped table). -/
def stInvF : List (Float × Float) := tabF ex172St ex172E

/-- Sample levels: `n + 1` evenly spaced points from 580 to 595 ft, as exact fractions. -/
def samples (n : ℕ) : List ℚ := (List.range (n + 1)).map fun i => 580 + 15 * (i : ℚ) / n

/-- Largest difference between the Float and exact readings at the sample levels. -/
def maxDiff (n : ℕ) : Float :=
  (samples n).foldl (fun m x =>
    match lookup (ex172E.zip ex172St) x with
    | .ok y => max m (Float.abs (readF stF (toF x) - toF y))
    | .error _ => 1.0e300) 0.0

/-- Does the Float curve ever fall between consecutive sample levels? -/
def monotoneF (n : ℕ) : Bool :=
  let xs := (List.range (n + 1)).map fun i => 580.0 + 15.0 * i.toFloat / n.toFloat
  let ys := xs.map (readF stF)
  (ys.zip ys.tail).all fun p => p.1 ≤ p.2

/-- Largest round-trip error |elevation(storage(h)) − h| over the sample levels (a failed
lookup counts as an error of 1e300, so it cannot hide). -/
def roundTrip (n : ℕ) : Float :=
  (List.range (n + 1)).foldl (fun m i =>
    let h := 580.0 + 15.0 * i.toFloat / n.toFloat
    let d := Float.abs (readF stInvF (readF stF h) - h)
    if d.isNaN then 1.0e300 else max m d) 0.0

#eval maxDiff 3000 * 1.0e15      -- measured Float error against exact ℚ, in 1e-15 ft³/s-days
#eval roundTrip 100000 * 1.0e15  -- measured round-trip error, in 1e-15 ft

-- Float agrees with the exact reading to within 1e-10 ft³/s-days at 3,001 levels.
#guard maxDiff 3000 < 1.0e-10
-- The Float curve never falls at 100,001 levels from 580 to 595 ft.
#guard monotoneF 100000
-- Storage → elevation undoes elevation → storage to within 1e-10 ft at 100,001 levels.
#guard roundTrip 100000 < 1.0e-10

-- Failures are reported, not turned into numbers: below, above, NaN, +∞.
#guard lookup stF 579.0 == .error .belowTable
#guard lookup stF 595.5 == .error .aboveTable
#guard lookup stF (0.0 / 0.0) == .error .notANumber
#guard lookup stF (1.0 / 0.0) == .error .aboveTable
-- The overtopping case on the Δt = 0.5-day working curve.
#guard lookup (tabF ex172P5 ex172O) 2600.0 == .error .aboveTable

-- Bad Float tables are rejected, including a NaN in either column.
#guard (validate [0.0, 1.0, 1.0] [0.0, 1.0, 2.0]).isOk == false
#guard (validate [0.0, 0.0 / 0.0, 2.0] [0.0, 1.0, 2.0]).isOk == false
#guard (validate [0.0, 1.0, 2.0] [0.0, 0.0 / 0.0, 2.0]).isOk == false
#guard (validate [0.0, 1.0, 2.0] [0.0, 1.0, 2.0]).isOk

end Routing.Table.FloatTest
