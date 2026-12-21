/-
Routing — Float helpers for Stage A (gap 1): reading a Float's exact value, and a table check
that also rejects infinite entries.

Author: Eswar Chandra Pudur Vrushailapathi.

Nothing here is a theorem: Lean's `Float` is opaque. `toRat` decodes the 64 bits of an IEEE-754
double into the exact fraction it stands for, so tests can compare a Float result with the exact
answer for the very numbers the computer stored (not for the decimal numbers typed in, which
most doubles cannot hold exactly; 581.2 is stored as 581.200000000000045474735…).
-/
import StormwaterLean.Routing.Table

namespace Routing

namespace FloatRun

open Table

/-- **The exact value of a Float**, decoded from its IEEE-754 bits; `none` for NaN and ±∞. -/
def toRat (f : Float) : Option ℚ :=
  let b : ℕ := f.toBits.toNat
  let sgn : ℚ := if b / 2 ^ 63 % 2 = 1 then -1 else 1
  let e : ℕ := b / 2 ^ 52 % 2 ^ 11
  let m : ℕ := b % 2 ^ 52
  if e = 2047 then none
  else if e = 0 then some (sgn * (m : ℚ) / 2 ^ 1074)
  else if e ≥ 1075 then some (sgn * (((2 ^ 52 + m) * 2 ^ (e - 1075) : ℕ) : ℚ))
  else some (sgn * ((2 ^ 52 + m : ℕ) : ℚ) / 2 ^ (1075 - e))

/-- Unit roundoff of IEEE-754 double precision with round-to-nearest, `u = 2⁻⁵³`. -/
def unitRoundoff : ℚ := 1 / 2 ^ 53

/-- Why a Float table was rejected: an entry that is NaN or infinite (row `i`), or one of the
defects of `Table.validate`. -/
inductive FloatTableError
  /-- Row `i` has a NaN or infinite entry. -/
  | notFinite (i : ℕ)
  /-- A defect found by `Table.validate`. -/
  | table (e : TableError)
  deriving Repr, DecidableEq

/-- **Float table check**: rejects the first row with a NaN or infinite entry, then applies
`Table.validate` (lengths, rising levels, values that never fall). -/
def validateF (xs ys : List Float) : Except FloatTableError (List (Float × Float)) :=
  match ((xs.zip ys).zipIdx.find? fun p => !(p.1.1.isFinite && p.1.2.isFinite)) with
  | some (_, i) => .error (.notFinite i)
  | none =>
    match validate xs ys with
    | .ok t => .ok t
    | .error e => .error (.table e)

end FloatRun

end Routing
