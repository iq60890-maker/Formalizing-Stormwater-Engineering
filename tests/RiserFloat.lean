/-
Float tests for `Outlets/Riser.lean` (Stage A, gap 4).

Author: Eswar Chandra Pudur Vrushailapathi.

Measurements, not proofs: Lean cannot prove anything about `Float`. `riserRate` and `pipeRate`
are the same source code that `riserRate_eq` and `pipeRate_eq` prove equal to the real-number
formulas; here they run on Float. `#guard` fails the file if a check is false.
Run: `lake env lean tests/RiserFloat.lean`.
-/
import StormwaterLean.Outlets.Riser

namespace Outlets.RiserFloatTest

/-- A 48-inch riser: crest at 100 ft, `C_w = 3.1`, crest length `π·4` ft, `C_d = 0.6`,
opening area `π·2²` ft², `g = 32.2` ft/s². -/
def pi : Float := 3.141592653589793
def Cw : Float := 3.1
def Lc : Float := 4.0 * pi
def Cd : Float := 0.6
def ar : Float := pi * 4.0
def g : Float := 32.2
def crest : Float := 100.0

/-- The riser rating at level `h` (ft), Float. -/
def Q (h : Float) : Float := riserRate Cw Lc Cd ar g crest h

/-- Transition head `h* = C_d a √(2g) / (C_w L)` ≈ 1.553 ft. -/
def hstar : Float := Cd * ar * Float.sqrt (2.0 * g) / (Cw * Lc)

/-- Slope bound `(3/2) C_w L √h*` from `riserQ_lipschitz`. -/
def K : Float := 1.5 * Cw * Lc * Float.sqrt hstar

/-- Levels from 99 to 110 ft in `n` steps. -/
def levels (n : ℕ) : List Float :=
  (List.range (n + 1)).map fun i => 99.0 + 11.0 * i.toFloat / n.toFloat

#eval (hstar, K, Q 101.0, Q 105.0)

-- Below the crest the clamped rating is exactly 0, not NaN ...
#guard Q 99.0 == 0.0 && Q 99.999 == 0.0 && Q 100.0 == 0.0
-- ... while the unclamped orifice formula gives NaN there (why the clamp is needed).
#guard (Cd * ar * Float.sqrt (2.0 * g * (99.0 - crest))).isNaN
-- Never negative, never falls, at 110,001 levels from 99 to 110 ft.
#guard (levels 110000).all fun h => Q h ≥ 0.0
#guard let qs := (levels 110000).map Q; (qs.zip qs.tail).all fun p => p.1 ≤ p.2
-- At h*, weir and orifice capacities agree to 1e-12 (relative): the switch has no jump.
#guard let H := hstar; let w := Cw * Lc * (H * Float.sqrt H); let o := Cd * ar * Float.sqrt (2.0 * g * H);
  Float.abs (w - o) ≤ 1.0e-12 * o
-- The slope bound of `riserQ_lipschitz` holds between neighbouring levels (with 1e-9 slack).
#guard let hs := levels 110000;
  (hs.zip hs.tail).all fun p => Float.abs (Q p.2 - Q p.1) ≤ K * Float.abs (p.2 - p.1) * (1.0 + 1.0e-9)
-- EFH drop-inlet example: 62.5 < Q < 62.7 ft³/s (handbook: 63).
#guard let q := pipeRate 3.14 32.2 1.0 0.0124 100.0 0.0 20.0; 62.5 < q && q < 62.7
-- A NaN level propagates as NaN (it is not turned into a plausible flow); gap 3 rejects it.
#guard (Q (0.0 / 0.0)).isNaN

end Outlets.RiserFloatTest
