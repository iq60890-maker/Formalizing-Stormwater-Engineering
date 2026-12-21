/-
Data for the Stage B dashboard (docs/dashboard/index.html).

Author: Eswar Chandra Pudur Vrushailapathi.

Runs the chain (`Chain.runChain`: rain → CN runoff → unit hydrograph → pond) on the computer's own
arithmetic (Lean `Float`) for NEH 630 Example 16-1's storm and watershed into Example 17-2's
reservoir, the same end-to-end run that `Chain.e2e_check` checks in exact fractions and
`tests/ChainFloatCheck.lean` checks on Float. It writes every input and every output to one JSON
file. The dashboard page only draws this file: it does no hydrology of its own.

Every number is written with 17 significant digits, read from the exact binary value of the
Float (`Routing.FloatRun.toRat`), so the browser holds the same double that Lean computed.

Also written: the same run in exact fractions on the same stored input numbers, and the largest
difference from the Float run (a measurement, as in `tests/ChainFloatCheck.lean`).

Run from the repository root, after `lake build` (scripts/check.sh does this):

    lake env lean --run scripts/Dashboard.lean docs/dashboard/run.json
-/
import StormwaterLean.Chain.FloatRun

open Chain Chain.FloatRun Routing Routing.Table Routing.Pond Routing.Solver Routing.FloatRun

namespace Dashboard

/-! ## Numbers to text -/

/-- A fraction as the nearest Float (correctly rounded division of two exact integers). -/
def toF (q : ℚ) : Float := Float.ofInt q.num / Float.ofNat q.den

/-- The number the computer stores for `q`, as an exact fraction. -/
def st (q : ℚ) : ℚ := (toRat (toF q)).getD 0

/-- `q` in scientific notation with 17 significant digits (enough to give back the same double),
computed exactly from the fraction. -/
def sci17 (q : ℚ) : String := Id.run do
  if q = 0 then return "0"
  let sgn := if q < 0 then "-" else ""
  let a := |q|
  -- e with 10^e ≤ a < 10^(e+1)
  let mut e : ℤ := (Nat.log 10 a.num.natAbs : ℤ) - (Nat.log 10 a.den : ℤ)
  let p10 : ℤ → ℚ := fun k => if 0 ≤ k then (10 : ℚ) ^ k.toNat else 1 / (10 : ℚ) ^ (-k).toNat
  if a < p10 e then e := e - 1
  if p10 (e + 1) ≤ a then e := e + 1
  let mut m : ℤ := ⌊a / p10 (e - 16) + 1 / 2⌋
  if m = 10 ^ 17 then
    m := 10 ^ 16
    e := e + 1
  let ds := toString m
  return s!"{sgn}{ds.take 1}.{ds.drop 1}e{e}"

/-- A Float as JSON text (exact value, 17 significant digits). -/
def num (x : Float) : String :=
  match toRat x with
  | some q => sci17 q
  | none => "null"

def arr (xs : List Float) : String := "[" ++ ", ".intercalate (xs.map num) ++ "]"
def str (s : String) : String := "\"" ++ s ++ "\""
def obj (kv : List (String × String)) : String :=
  "{" ++ ",".intercalate (kv.map fun p => s!"\n  {str p.1}: {p.2.replace "\n" "\n  "}") ++ "\n}"

/-- Index of the largest value (the first one if several). -/
def argmax (xs : List Float) : ℕ :=
  ((List.range xs.length).foldl (fun (b : ℕ × Float) i =>
    let x := xs.getD i 0.0
    if x > b.2 then (i, x) else b) (0, xs.getD 0 0.0)).1

/-! ## The run's inputs (published tables, stored as Floats) -/

def dtF : Float := toF (3 / 10)
def N : ℕ := 46
def nUH : ℕ := 27
def passes : ℕ := 30
def wsF : Watershed Float :=
  ⟨ex161WS.areas.map fun a => (toF a.1, toF a.2), toF ex161WS.lam, toF ex161WS.area,
    toF ex161WS.Tc, toF ex161WS.prf⟩
def psF : List Float := ex161P.map toF
def duhF : List (Float × Float) := nehDUH.map fun z => (toF z.1, toF z.2)
def EF : List Float := ex172E.map toF
def VhF : List Float := ex172Vh.map toF
def OF : List Float := ex172O.map toF
def pondF : PondSpec Float := ⟨tab EF VhF, tab EF OF, 580.0, 595.0, 580.0⟩

/-- The same inputs as exact fractions of the stored Floats. -/
def wsQ : Watershed ℚ :=
  ⟨ex161WS.areas.map fun a => (st a.1, st a.2), st ex161WS.lam, st ex161WS.area,
    st ex161WS.Tc, st ex161WS.prf⟩
def pondQ : PondSpec ℚ :=
  ⟨tab (ex172E.map st) (ex172Vh.map st), tab (ex172E.map st) (ex172O.map st), 580, 595, 580⟩

def runF := runChain .composite wsF psF duhF nUH dtF pondF 0.0 passes N
def runQ := runChain .composite wsQ (ex161P.map st) (nehDUH.map fun z => (st z.1, st z.2)) nUH
  (st (3 / 10)) pondQ 0 passes N

/-! ## The JSON file -/

def report (r : ChainResult Float) (rq : Option (ChainResult ℚ)) : String :=
  let ts := (List.range (N + 1)).map fun j => j.toFloat * dtF
  let inflow := (List.range (N + 1)).map r.inflow
  let level := (List.range (N + 1)).map (r.level pondF.h0)
  let outflow := level.map pondF.Q
  let storage := level.map pondF.V
  let resid := (List.range N).map (resids r.steps)
  let trap (f : List Float) : Float :=
    (List.range N).foldl (fun s j => s + dtF / 2.0 * (f.getD j 0.0 + f.getD (j + 1) 0.0)) 0.0
  let inV := trap inflow
  let outV := trap outflow
  let dS := storage.getD N 0.0 - storage.getD 0 0.0
  let D := r.excess.foldl (· + ·) 0.0
  let uhVol := dtF * r.uh.foldl (· + ·) 0.0
  let cn := compositeCN wsF.areas
  let S := sOf cn
  let tp := tpOf dtF wsF.Tc
  let qp := qpOf wsF.prf wsF.area 1.0 tp
  let (gStatus, gP, gB) := match r.guard with
    | .ok P b => ("ok", P, b)
    | .exceeds P b => ("exceeds", P, b)
  let iIn := argmax inflow
  let iOut := argmax outflow
  let iLev := argmax level
  let (dOut, dLev) : Float × Float := match rq with
    | some q =>
      let lq := (List.range (N + 1)).map (q.level pondQ.h0)
      let oq := lq.map pondQ.Q
      let mx (a : List Float) (b : List ℚ) : Float :=
        (List.range (N + 1)).foldl (fun m j =>
          let d := |((toRat (a.getD j 0.0)).getD 0) - b.getD j 0|
          max m (toF d)) 0.0
      (mx outflow oq, mx level lq)
    | none => (-1.0, -1.0)
  obj [
    ("about", str "Lean Float run of Chain.runChain: NEH 630 Example 16-1 storm and watershed into Example 17-2 reservoir. Written by scripts/Dashboard.lean."),
    ("run", obj [("dt_h", num dtF), ("steps", toString N), ("uh_ordinates", toString nUH),
      ("bisection_passes", toString passes), ("method", str "composite CN")]),
    ("watershed", obj [
      ("areas_fraction", arr (wsF.areas.map (·.1))), ("areas_cn", arr (wsF.areas.map (·.2))),
      ("composite_cn", num cn), ("S_in", num S), ("lambda", num wsF.lam),
      ("area_mi2", num wsF.area), ("Tc_h", num wsF.Tc), ("PRF", num wsF.prf),
      ("Tp_h", num tp), ("qp_cfs_per_in", num qp)]),
    ("rain", obj [
      ("t_h", arr ((List.range psF.length).map fun i => i.toFloat * dtF)),
      ("P_in", arr psF), ("Q_cum_in", arr (cumComposite wsF.lam wsF.areas psF)),
      ("dQ_in", arr r.excess), ("runoff_depth_in", num D)]),
    ("guard", obj [("status", str gStatus), ("P_in", num gP), ("bound_in", num gB)]),
    ("uh", obj [("t_h", arr ((List.range r.uh.length).map fun k => k.toFloat * dtF)),
      ("q_cfs_per_in", arr r.uh), ("volume_cfs_h_per_in", num uhVol)]),
    ("pond", obj [("E_ft", arr EF), ("storage_cfs_h", arr VhF),
      ("storage_cfs_days", arr (ex172St.map toF)), ("outflow_cfs", arr OF),
      ("lo_ft", num pondF.lo), ("hi_ft", num pondF.hi), ("start_ft", num pondF.h0)]),
    ("series", obj [("t_h", arr ts), ("inflow_cfs", arr inflow), ("outflow_cfs", arr outflow),
      ("level_ft", arr level), ("storage_cfs_h", arr storage), ("residual_cfs", arr resid)]),
    ("peaks", obj [
      ("inflow_cfs", num (inflow.getD iIn 0.0)), ("inflow_t_h", num (ts.getD iIn 0.0)),
      ("outflow_cfs", num (outflow.getD iOut 0.0)), ("outflow_t_h", num (ts.getD iOut 0.0)),
      ("level_ft", num (level.getD iLev 0.0)), ("level_t_h", num (ts.getD iLev 0.0))]),
    ("mass_balance", obj [
      ("inflow_volume_cfs_h", num inV), ("outflow_volume_cfs_h", num outV),
      ("storage_change_cfs_h", num dS), ("residual_cfs_h", num (inV - outV - dS)),
      ("solver_bound_cfs_h", num (dtF * resid.foldl (· + ·) 0.0)),
      ("runoff_depth_times_uh_volume_cfs_h", num (D * uhVol))]),
    ("float_vs_exact", obj [
      ("max_outflow_diff_cfs", num dOut), ("max_level_diff_ft", num dLev)])]

end Dashboard

open Dashboard in
def main (args : List String) : IO UInt32 := do
  let path := args.headD "docs/dashboard/run.json"
  match runF with
  | .error _ =>
    IO.eprintln "the Float chain run failed"
    return 1
  | .ok r =>
    IO.FS.writeFile path (report r runQ.toOption ++ "\n")
    IO.println s!"wrote {path}"
    return 0
