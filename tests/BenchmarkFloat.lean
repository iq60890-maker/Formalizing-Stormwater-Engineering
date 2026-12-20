/-
Float tests for `Routing/Benchmark.lean` (Stage A benchmark).

Author: Eswar Chandra Pudur Vrushailapathi.

Measurements, not proofs. The same `oRun` and `route` code that the kernel checks in exact
fractions runs here on Float, from the inflow alone, and is compared with the exact run and with
the printed tables. Run: `lake env lean tests/BenchmarkFloat.lean`.
-/
import StormwaterLean.Routing.Benchmark

namespace Routing.Benchmark.FloatTest

open Routing.Table Routing.Pond Routing.Solver

def toF (q : ℚ) : Float := Float.ofInt q.num / Float.ofNat q.den
def L (xs : List ℚ) : List Float := xs.map toF
def maxAbs (xs : List Float) : Float :=
  xs.foldl (fun m x => if x.isNaN then 1e300 else max m x.abs) 0.0
def diffs (xs ys : List Float) : List Float :=
  if xs.length == ys.length then (xs.zip ys).map fun p => p.1 - p.2 else [1e300]
def okF {ε : Type} (r : Except ε (List Float)) : List Float := match r with | .ok x => x | _ => []
def okQ {ε : Type} (r : Except ε (List ℚ)) : List Float := match r with | .ok x => L x | _ => []

-- Example 17-1, outflow form.
def f171 : List Float :=
  okF (oRun (L ex171O) (fun _ => L ex171P) (fun j => toF (ex171I.getD j 0)) (fun _ => false) 18)
-- Example 17-2, outflow form with curve changes.
def f172O : List Float :=
  okF (oRun (L ex172O) (fun n => L (ex172P n)) (fun j => toF (ex172I.getD j 0))
    (fun n => n == 10 || n == 26) 34)
-- Example 17-2, level form, 60 passes.
def VF (h : Float) : Float := (seg ((L ex172E).zip (L ex172St)) h).getD 0.0
def QF (h : Float) : Float := (seg ((L ex172E).zip (L ex172O)) h).getD 0.0
def f172H : List Float :=
  let I := fun j => toF (ex172I.getD j 0)
  okF (do
    let s₁ ← route VF QF 0.5 580.0 595.0 0.0 60 I 580.0 9
    let h₉ := (s₁.getLast?.map (·.level)).getD 580.0
    let s₂ ← route VF QF 0.1 580.0 595.0 0.0 60 (fun j => I (10 + j)) h₉ 15
    let h₂₅ := (s₂.getLast?.map (·.level)).getD 580.0
    let s₃ ← route VF QF 0.5 580.0 595.0 0.0 60 (fun j => I (26 + j)) h₂₅ 8
    return [580.0] ++ s₁.map (·.level) ++ [h₉] ++ s₂.map (·.level) ++ [h₂₅] ++ s₃.map (·.level))

#eval (maxAbs (diffs f171 (okQ ex171Run)), maxAbs (diffs f172O (okQ ex172ORun)),
  maxAbs (diffs f172H (okQ ex172HRun)))
#eval (maxAbs (diffs f171 (L ex171Out)), maxAbs (diffs f172O (L ex172Out)),
  maxAbs (diffs (f172H.map QF) (L ex172Out)), f172H.foldl max 0.0, (f172H.map QF).foldl max 0.0)

-- Float agrees with the exact run: outflow form to 1e-9 ft³/s, level form to 1e-6 ft
-- (the exact run stops after 30 passes, about 1.4e-8 ft; Float goes to one Float spacing).
#guard maxAbs (diffs f171 (okQ ex171Run)) < 1e-9
#guard maxAbs (diffs f172O (okQ ex172ORun)) < 1e-9
#guard maxAbs (diffs f172H (okQ ex172HRun)) < 1e-6
-- Float against the printed tables: the same tolerances as the exact runs.
#guard maxAbs (diffs f171 (L ex171Out)) < 0.85
#guard maxAbs (diffs f172O (L ex172Out)) < 0.52
#guard maxAbs (diffs (f172H.map QF) (L ex172Out)) < 0.51

end Routing.Benchmark.FloatTest
