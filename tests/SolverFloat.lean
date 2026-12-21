/-
Float tests for `Routing/Bisection.lean` and `Routing/Solver.lean` (Stage A, gap 2).

Author: Eswar Chandra Pudur Vrushailapathi.

Measurements, not proofs: Lean cannot prove anything about `Float`. `route` here is the same
source code that `route_ok`, `approx_mass_balance` and `route_error` are about; it runs on Float
and is compared with the exact-fraction run of the same code. `#guard` fails the file if a check
is false. Run: `lake env lean tests/SolverFloat.lean`.
-/
import StormwaterLean.Routing.Solver

namespace Routing.Solver.FloatTest

open Routing.Table Routing.Pond Routing.Bisection

def toF (q : ℚ) : Float := Float.ofInt q.num / Float.ofNat q.den
def tabF (xs ys : List ℚ) : List (Float × Float) := (xs.zip ys).map fun p => (toF p.1, toF p.2)

/-! ## NEH Example 17-2, 0 to 4.5 days (Δt = 0.5 day, bracket 580–595 ft) -/

def V (h : Float) : Float := (seg (tabF ex172E ex172St) h).getD 0.0
def Q (h : Float) : Float := (seg (tabF ex172E ex172O) h).getD 0.0
def I (j : ℕ) : Float := toF (ex172I.getD j 0)

/-- Float run with `n` passes and no flow tolerance. -/
def runF (n : ℕ) : Except (ℕ × StepError Float) (List (StepResult Float)) :=
  route V Q 0.5 580.0 595.0 0.0 n I 580.0 9

/-- Exact run with 60 passes (the reference). -/
def runQ : Except (ℕ × StepError ℚ) (List (StepResult ℚ)) :=
  route ex172V ex172Q (1 / 2) 580 595 0 60 ex172In 580 9

def lvF (n : ℕ) : List Float := match runF n with | .ok ss => ss.map (·.level) | _ => []
def lvQ : List Float := match runQ with | .ok ss => ss.map (toF ·.level) | _ => []
def rhoF (n : ℕ) : List Float := match runF n with | .ok ss => ss.map (·.resid) | _ => []

/-- Largest absolute value (NaN counts as 1e300 so it cannot hide). -/
def maxAbs (xs : List Float) : Float :=
  xs.foldl (fun m x => if x.isNaN then 1e300 else max m x.abs) 0.0

def diffs (xs ys : List Float) : List Float := (xs.zip ys).map fun p => p.1 - p.2

#eval (lvF 60, maxAbs (diffs (lvF 60) lvQ), maxAbs (rhoF 60))

-- Both runs succeed with 9 steps.
#guard (lvF 60).length == 9 && lvQ.length == 9
-- Float and exact levels agree to 1e-9 ft (measured: 1.1e-13 ft, one Float spacing near 584 ft).
#guard maxAbs (diffs (lvF 60) lvQ) < 1e-9
-- Every Float residual bound ψ(hi′) − ψ(lo′) is below 1e-9 ft³/s (measured: 1.9e-11).
#guard maxAbs (rhoF 60) < 1e-9
-- Computed outflows are within 1 ft³/s of the printed Table 17-12 column 5 (rows 1–9).
#guard ((lvF 60).zip ((List.range 9).map fun j => toF (ex172Out.getD (j + 1) 0))).all
  fun p => (Q p.1 - p.2).abs ≤ 1.0
-- The Float loop stops by itself once the midpoint no longer lands strictly inside the bracket
-- (a few Float spacings, about 1e-13 ft near 590 ft): 200 passes give the same answer as 60.
#guard (diffs (lvF 200) (lvF 60)).all (· == 0.0)
-- Width check: with 10 passes the bracket is (595 − 580)/2¹⁰ ≈ 0.0146 ft wide.
#guard match runF 10 with
  | .ok ss => ss.all fun s => (s.hi - s.lo - 15.0 / 1024.0).abs < 1e-12
  | _ => false
-- Flow tolerance: ε = 0.01 ft³/s stops early, and the residual bound then is at most ε.
#guard match route V Q 0.5 580.0 595.0 0.01 60 I 580.0 9 with
  | .ok ss => ss.all fun s => s.resid ≤ 0.01
  | _ => false

/-! ## Named failures (Float) -/

def kind : Except (ℕ × StepError Float) (List (StepResult Float)) → String
  | .ok ss => s!"ok {ss.length}"
  | .error (k, .invalidInput) => s!"invalid {k}"
  | .error (k, .belowBottom _ _) => s!"below {k}"
  | .error (k, .aboveTop _ _) => s!"above {k}"

-- Twenty times the inflow overtops in step 2, as in exact arithmetic (`ex172_run_errors`).
#guard kind (route V Q 0.5 580.0 595.0 0.0 60 (fun j => 20.0 * I j) 580.0 9) == "above 2"
-- A 5-day step from 590 ft with no inflow asks for negative outflow.
#guard kind (route V Q 5.0 580.0 595.0 0.0 60 (fun _ => 0.0) 590.0 3) == "below 0"
-- A NaN inflow at row 4 stops the route in step 3 (the first step that uses it).
#guard kind (route V Q 0.5 580.0 595.0 0.0 60 (fun j => if j == 4 then 0.0 / 0.0 else I j)
  580.0 9) == "invalid 3"
-- An infinite inflow at row 4 is reported as overtopping in step 3.
#guard kind (route V Q 0.5 580.0 595.0 0.0 60 (fun j => if j == 4 then 1.0 / 0.0 else I j)
  580.0 9) == "above 3"

/-! ## A riser pond (Modules 4 and 5 feeding Module 6), Float

Five acres (217,800 ft²) of vertical-sided storage from 95 ft, a 48-inch riser with crest at
100 ft, and a triangular inflow rising from 0 to 400 ft³/s at 2 h and back to 0 at 6 h, routed
with Δt = 300 s for 12 h. Units: ft, s, ft³, ft³/s. -/

def pi : Float := 3.141592653589793
def Vr (h : Float) : Float := 217800.0 * max (h - 95.0) 0.0
def Qr (h : Float) : Float := Outlets.riserRate 3.1 (4.0 * pi) 0.6 (4.0 * pi) 32.2 100.0 h
def Ir (j : ℕ) : Float :=
  let t := j.toFloat * 300.0
  if t ≤ 7200.0 then 400.0 * t / 7200.0
  else if t ≤ 21600.0 then 400.0 * (21600.0 - t) / 14400.0 else 0.0

def riserRun : Except (ℕ × StepError Float) (List (StepResult Float)) :=
  route Vr Qr 300.0 95.0 115.0 0.0 60 Ir 95.0 144

def rl : List Float := match riserRun with | .ok ss => ss.map (·.level) | _ => []
def rr : List Float := match riserRun with | .ok ss => ss.map (·.resid) | _ => []
def lvs : List Float := 95.0 :: rl
def sumF (xs : List Float) : Float := xs.foldl (· + ·) 0.0

/-- Inflow volume − outflow volume − change in storage, trapezoid rule as in eq. 17-2. -/
def massErr : Float :=
  let inV := sumF ((List.range 144).map fun j => 150.0 * (Ir j + Ir (j + 1)))
  let outV := sumF ((lvs.zip lvs.tail).map fun p => 150.0 * (Qr p.1 + Qr p.2))
  inV - outV - (Vr (lvs.getD 144 0.0) - Vr 95.0)

def peakIn : Float := ((List.range 145).map Ir).foldl max 0.0
def peakOut : Float := (rl.map Qr).foldl max 0.0
def peakLevel : Float := rl.foldl max 0.0

#eval (peakIn, peakOut, peakLevel, massErr, 300.0 * sumF rr)

-- The route succeeds; every level is inside the 95–115 ft bracket.
#guard rl.length == 144 && rl.all fun h => 95.0 ≤ h && h ≤ 115.0
-- Outflow is never negative and never NaN.
#guard rl.all fun h => 0.0 ≤ Qr h
-- The pond attenuates: outflow peak below the 400 ft³/s inflow peak.
#guard peakOut < peakIn
-- Approximate mass balance: the volume error (out of about 4.3 million ft³ of inflow) is within
-- Δt Σρ plus 1e-6 ft³ of Float rounding in the sums (`approx_mass_balance` is the ℝ statement).
-- Measured: about 1.6e-8 ft³, against Δt Σρ ≈ 4.6e-7 ft³.
#guard massErr.abs ≤ 300.0 * sumF rr + 1e-6

end Routing.Solver.FloatTest
