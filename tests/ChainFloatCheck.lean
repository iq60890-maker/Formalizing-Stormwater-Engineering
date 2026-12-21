/-
Float check of the whole chain (Stage B, Step 5).

Author: Eswar Chandra Pudur Vrushailapathi.

Measurements, not proofs. The chain's code (`incComposite`, `uhOrdinates`, `convAt`, `route`,
`runChain`) runs here on Float. Every Float result is decoded into the exact fraction it stands
for (`Routing.FloatRun.toRat`), the same code runs in exact fractions on the same stored input
numbers, and each measured difference is compared with the bound that `Chain/FloatModel.lean` and
`Routing/FloatModel.lean` prove under the standard rounding model (`u = 2⁻⁵³`). A failed `#guard`
would mean that the hardware or Lean's Float does not follow the model, or that a bound is wrong.

"Stored numbers": most decimal inputs (0.3 h, 2.3 h, 581.2 ft) cannot be held exactly by a Float.
The comparison is between Float arithmetic and exact arithmetic on the numbers the computer
actually holds; the effect of storing the inputs is measured separately at the end.

Checks: NEH 630 Example 16-1 (runoff in each step, unit hydrograph, flood hydrograph), Example 17-1
through the chain's solver, Example 17-2 (first 9 steps, as in Stage A), and the end-to-end run
(Example 16-1's storm through Example 17-2's reservoir, 46 steps of 0.3 h).

Run: `lake env lean tests/ChainFloatCheck.lean`.
-/
import StormwaterLean.Chain.FloatModel
import StormwaterLean.Chain.FloatRun

namespace Chain.FloatCheck

open Chain Chain.FloatRun Routing Routing.Table Routing.Pond Routing.Solver Routing.FloatRun

/-! ## Stored numbers and helpers -/

def u : ℚ := unitRoundoff
/-- A fraction as the nearest Float (correctly rounded division of two exact integers). -/
def toF (q : ℚ) : Float := Float.ofInt q.num / Float.ofNat q.den
/-- The exact value of a Float. -/
def R (f : Float) : ℚ := (toRat f).getD 0
/-- The number the computer stores for `q`. -/
def st (q : ℚ) : ℚ := R (toF q)
def FL (l : List ℚ) : List Float := l.map toF
def SL (l : List ℚ) : List ℚ := l.map st
/-- A fraction as a Float for display, also when numerator and denominator are too large for a
Float (both are shifted right first). -/
def toD (q : ℚ) : Float :=
  let s := q.den.log2 - 60
  Float.ofInt (q.num / (2 ^ s : ℕ)) / Float.ofNat (q.den / 2 ^ s)

/-- Scientific notation for display, e.g. `3.4e-13`. -/
def sci (x : Float) : String :=
  if x == 0 then "0" else
  let e := (Float.log10 x.abs).floor
  let m := x / Float.pow 10 e
  let m' := (m * 100).round / 100
  s!"{m'.toString.take 4}e{e.toInt64}"

def sumR (l : List ℚ) : ℚ := l.foldl (· + ·) 0
def sumRange (n : ℕ) (f : ℕ → ℚ) : ℚ := ((List.range n).map f).foldl (· + ·) 0
def maxL (l : List ℚ) : ℚ := l.foldl max 0
/-- Largest ratio measured/bound in a list of (measured, bound) pairs (0 where the bound is 0). -/
def worst (l : List (ℚ × ℚ)) : Float :=
  l.foldl (fun m p => if p.2 = 0 then m else max m (toD (p.1 / p.2))) 0.0
def allIn (l : List (ℚ × ℚ)) : Bool := l.all fun p => p.1 ≤ p.2

/-! ## Rounding-model bounds, as proved -/

/-- `mul_eval_err`: rounded product of inexact numbers. -/
def eMul (a ea b eb : ℚ) : ℚ := (1 + u) * (ea * (|b| + eb) + |a| * eb) + u * |a * b|
/-- `sub_eval_err` / `add_eval_err`: rounded difference or sum of inexact numbers. -/
def eSub (ea eb exact : ℚ) : ℚ := (1 + u) * (ea + eb) + u * |exact|
/-- `div_inexact_err`: rounded division by an inexact positive number. -/
def eDiv (a ea b eb : ℚ) : ℚ := (1 + u) * ((ea + |a / b| * eb) / (b - eb)) + u * |a / b|
/-- `rsum_err`: rounded sum of `n` inexact terms, given Σ errors and Σ |exact terms|. -/
def eSum (n : ℕ) (sumE sumAbs : ℚ) : ℚ := (1 + u) ^ n * sumE + ((1 + u) ^ n - 1) * sumAbs

/-- The composite CN computed with rounding: `rsum_err` over the products `w·CN` (`mul_eval_err`
with exact factors). -/
def eCN (areas : List (ℚ × ℚ)) : ℚ :=
  eSum areas.length (sumR (areas.map fun a => u * |a.1 * a.2|)) (sumR (areas.map fun a => |a.1 * a.2|))

/-- `sOf_eval_err`. -/
def eS (C eC : ℚ) : ℚ :=
  (1 + u) * ((1 + u) * (|1000 / C| * eC / (C - eC)) + u * |1000 / C|) + u * |sOf C|

/-- `qOf_eval_err` at rainfall `P` (with `|P − t̃| ≤ |P − λS| + e_t`). -/
def eQ (lam S eS' P : ℚ) : ℚ :=
  let et := eMul lam 0 S eS'
  et + eS' + 8 * u * (|P - lam * S| + et)

/-- Bounds on the cumulative runoff of every row, composite CN. -/
def eCum (lam : ℚ) (areas : List (ℚ × ℚ)) (ps : List ℚ) : List ℚ :=
  let C := compositeCN areas
  let e := eS C (eCN areas)
  ps.map fun P => eQ lam (sOf C) e P

/-- Bounds on the step runoffs (`sub_eval_err` on neighbouring rows). -/
def eInc (lam : ℚ) (areas : List (ℚ × ℚ)) (ps : List ℚ) : List ℚ :=
  let ec := eCum lam areas ps
  let ex := incComposite lam areas ps
  (List.range ex.length).map fun i =>
    eSub (ec.getD (i + 1) 0) (ec.getD i 0) (ex.getD i 0)

/-- Bounds on the cumulative runoff of every row, separate subareas: each subarea's runoff
(`qOf_eval_err`), times its exact area fraction (`mul_eval_err`), summed (`rsum_err`). -/
def eCumSub (lam : ℚ) (areas : List (ℚ × ℚ)) (ps : List ℚ) : List ℚ :=
  ps.map fun P =>
    let terms := areas.map fun a =>
      let S := sOf a.2
      let q := qOf P lam S
      (eMul a.1 0 q (eQ lam S (eS a.2 0) P), |a.1 * q|)
    eSum areas.length (sumR (terms.map (·.1))) (sumR (terms.map (·.2)))

/-- Bounds on the step runoffs, separate subareas. -/
def eIncSub (lam : ℚ) (areas : List (ℚ × ℚ)) (ps : List ℚ) : List ℚ :=
  let ec := eCumSub lam areas ps
  let ex := incSubarea lam areas ps
  (List.range ex.length).map fun i =>
    eSub (ec.getD (i + 1) 0) (ec.getD i 0) (ex.getD i 0)

/-- `lerp_eval_err`'s bound on the worst segment of a table. -/
def segMax (t : List (ℚ × ℚ)) : ℚ :=
  maxL ((t.zip t.tail).map fun pq => 8 * u * (|pq.1.2| + |pq.2.2 - pq.1.2|))

/-- Bounds on the unit hydrograph ordinates (`tpOf_eval_err`, `mul_eval_err`, `div_inexact_err`,
`uh_eval_err` with `K` the table's steepest slope and `lerp_eval_err`). -/
def eUH (duh : List (ℚ × ℚ)) (dD Tc A prf : ℚ) (n : ℕ) : List ℚ :=
  let Tp := tpOf dD Tc
  let eT := 4 * u * Tp
  let e1 := eMul prf 0 A 0
  let e2 := eMul (prf * A) e1 1 0
  let qp := qpOf prf A 1 Tp
  let eq := eDiv (prf * A * 1) e2 Tp eT
  let K := maxSlope duh
  let er := segMax duh
  (List.range n).map fun k =>
    let t := (k : ℚ) * dD
    let et := eMul (k : ℚ) 0 dD 0
    let ex := eDiv t et Tp eT
    (1 + u) * (eq * (1 + K * ex + er) + |qp| * (K * ex + er)) + u * |qp|

/-- `conv_eval_err`'s bound on flood-hydrograph ordinate `n`. -/
def eConv (p U ep eu : List ℚ) (n : ℕ) : ℚ :=
  let P := fun k => p.getD k 0
  let W := fun j => U.getD j 0
  let EP := fun k => ep.getD k 0
  let EU := fun j => eu.getD j 0
  (1 + u) ^ (n + 1) * sumRange (n + 1) (fun k =>
      (1 + u) * (EP k * (|W (n - k)| + EU (n - k)) + |P k| * EU (n - k)) + u * |P k * W (n - k)|) +
    ((1 + u) ^ (n + 1) - 1) * sumRange (n + 1) (fun k => |P k * W (n - k)|)

/-! ## Route checks (`rounded_vs_exact_run`) -/

/-- A pond and inflow, as stored numbers, with the bound on the Float inflow's error. -/
structure RouteCase where
  E : List ℚ
  Vs : List ℚ
  Qs : List ℚ
  dt : ℚ
  lo : ℚ
  hi : ℚ
  h0 : ℚ
  I : ℕ → ℚ
  eI : ℕ → ℚ
  N : ℕ

def RouteCase.tV (c : RouteCase) : List (ℚ × ℚ) := c.E.zip c.Vs
def RouteCase.tQ (c : RouteCase) : List (ℚ × ℚ) := c.E.zip c.Qs
def RouteCase.Vmax (c : RouteCase) : ℚ := maxL (c.Vs.map abs)
def RouteCase.Qmax (c : RouteCase) : ℚ := maxL (c.Qs.map abs)
/-- `psi_eval_err` with `lerp_eval_err` (also the bound for `φ̃`). -/
def RouteCase.η (c : RouteCase) : ℚ :=
  (1 + u) ^ 2 * (segMax c.tV / c.dt + segMax c.tQ / 2) + 3 * u * (c.Vmax / c.dt + c.Qmax / 2)
/-- `rhs_eval_err_in` at step `j` (`|φ| ≤ Vmax/Δt + Qmax/2`). -/
def RouteCase.ηr (c : RouteCase) (j : ℕ) : ℚ :=
  let s := |c.I j + c.I (j + 1)|
  (1 + u) * ((1 + u) * (((1 + u) * (c.eI j + c.eI (j + 1)) + u * s) / 2) + u * (s / 2) + c.η) +
    u * (s / 2 + c.Vmax / c.dt + c.Qmax / 2)

/-- Exact ψ and Q of the stored tables. -/
def RouteCase.psiQ (c : RouteCase) (h : ℚ) : ℚ := psi (tab c.E c.Vs) (tab c.E c.Qs) c.dt h
def RouteCase.QQ (c : RouteCase) (h : ℚ) : ℚ := tab c.E c.Qs h

/-- Result of a route check: per step `N`, (measured ψ difference, bound) and (measured outflow
difference, bound), with the Float outflow `Q̃(h̃)` compared with the exact run's outflow. -/
structure RouteReport where
  psi : List (ℚ × ℚ)
  out : List (ℚ × ℚ)
  ok : Bool

/-- Compare a Float route (`sf`) with the exact route (`sq`) of the same case. -/
def RouteCase.check (c : RouteCase) (sf : List (StepResult Float)) (sq : List (StepResult ℚ))
    (QF : Float → Float) : RouteReport :=
  let ok := sf.length == c.N && sq.length == c.N && pondCheck c.E c.Vs c.Qs c.dt c.lo c.hi
  let hF := fun j => R (levels (toF c.h0) sf j)
  let hQ := fun j => levels c.h0 sq j
  let term := fun j => R (resids sf j) / (1 - u) + c.η + c.ηr j + resids sq j
  let B := fun N => sumRange N term
  let psiL := (List.range c.N).map fun j =>
    (|c.psiQ (hF (j + 1)) - c.psiQ (hQ (j + 1))|, B (j + 1))
  let outL := (List.range c.N).map fun j =>
    (|R (QF (levels (toF c.h0) sf (j + 1))) - c.QQ (hQ (j + 1))|, segMax c.tQ + 2 * B (j + 1))
  ⟨psiL, outL, ok && allIn psiL && allIn outL⟩

/-! ## 1. NEH 630 Example 16-1: rain to flood hydrograph -/

def areasF : List (Float × Float) := [(1.0, 85.0)]
def areasQ : List (ℚ × ℚ) := [(1, 85)]
def lamF : Float := toF (1 / 5)
def lamQ : ℚ := st (1 / 5)
def psF : List Float := FL ex161P
def psQ : List ℚ := SL ex161P

def excF : List Float := incComposite lamF areasF psF
def excQ : List ℚ := incComposite lamQ areasQ psQ
def excE : List ℚ := eInc lamQ areasQ psQ

/-- Step runoffs: (measured |Float − exact|, bound), 20 steps. -/
def excCheck : List (ℚ × ℚ) :=
  (List.range 20).map fun i => (|R (excF.getD i 0) - excQ.getD i 0|, excE.getD i 0)

#eval (excF.length, excQ.length, sci (worst excCheck), sci (toD (maxL (excCheck.map (·.1)))),
  sci (toD (maxL (excCheck.map (·.2)))))
#guard excF.length == 20 && excQ.length == 20 && allIn excCheck

-- The same storm on the Heavenly Acres land covers, separate-subarea method (Step 2's mix:
-- CN 98, 61, 74, 74 on 17.5 %, 22.5 %, 30 %, 30 %).
def haF : List (Float × Float) := haAreas.map fun a => (toF a.1, toF a.2)
def haQ : List (ℚ × ℚ) := haAreas.map fun a => (st a.1, st a.2)
def subF : List Float := incSubarea lamF haF psF
def subQ : List ℚ := incSubarea lamQ haQ psQ
def subE : List ℚ := eIncSub lamQ haQ psQ
def subCheck : List (ℚ × ℚ) :=
  (List.range 20).map fun i => (|R (subF.getD i 0) - subQ.getD i 0|, subE.getD i 0)

#eval (subF.length, sci (worst subCheck), sci (toD (maxL (subCheck.map (·.1)))),
  sci (toD (maxL (subCheck.map (·.2)))))
#guard subF.length == 20 && subQ.length == 20 && allIn subCheck

/-- The NRCS dimensionless unit hydrograph as stored (both columns). -/
def duhF : List (Float × Float) := nehDUH.map fun z => (toF z.1, toF z.2)
def duhQ : List (ℚ × ℚ) := nehDUH.map fun z => (st z.1, st z.2)
def dtF : Float := toF (3 / 10)
def dtQ : ℚ := st (3 / 10)
def TcF : Float := toF (23 / 10)
def TcQ : ℚ := st (23 / 10)
def AF : Float := toF (46 / 10)
def AQ : ℚ := st (46 / 10)

def okL {ε β : Type} (r : Except ε (List β)) : List β :=
  match r with | .ok l => l | .error _ => []

def uhF : List Float := okL (uhOrdinates duhF (tpOf dtF TcF) (qpOf 484.0 AF 1.0 (tpOf dtF TcF)) dtF 27)
def uhQ : List ℚ := okL (uhOrdinates duhQ (tpOf dtQ TcQ) (qpOf 484 AQ 1 (tpOf dtQ TcQ)) dtQ 27)
def uhE : List ℚ := eUH duhQ dtQ TcQ AQ 484 27

/-- Unit hydrograph ordinates: (measured, bound), 27 ordinates. -/
def uhCheck : List (ℚ × ℚ) :=
  (List.range 27).map fun k => (|R (uhF.getD k 0) - uhQ.getD k 0|, uhE.getD k 0)

#eval (uhF.length, sci (worst uhCheck), sci (toD (maxL (uhCheck.map (·.1)))), sci (toD (maxL (uhCheck.map (·.2)))),
  toD (maxSlope duhQ))
#guard uhF.length == 27 && uhQ.length == 27 && allIn uhCheck

/-- Flood hydrograph ordinates: (measured, bound), 46 ordinates. -/
def floodCheck : List (ℚ × ℚ) :=
  (List.range 46).map fun n =>
    (|R (convAt excF uhF n) - convAt excQ uhQ n|, eConv excQ uhQ excE uhE n)

#eval (sci (worst floodCheck), sci (toD (maxL (floodCheck.map (·.1)))), sci (toD (maxL (floodCheck.map (·.2)))))
#guard allIn floodCheck

-- The Float flood hydrograph against the printed Table 16-4(d): the same 7.13 ft³/s as the exact
-- run (`ex161_flood`), and the same peak (2,351.8 ft³/s at 6.3 h).
#guard (List.range 46).all fun n =>
  (convAt excF uhF n - (UH.floodList.getD n 0).toFloat).abs < 7.13
#guard 2351.79 < convAt excF uhF 21 && convAt excF uhF 21 < 2351.8

/-! ## 2. NEH 630 Example 17-1 through the chain's solver (outflow used as the level) -/

def c171 : RouteCase :=
  { E := SL ex171O, Vs := SL ex171Vs, Qs := SL ex171O, dt := 1 / 2, lo := 0, hi := 10000, h0 := 0,
    I := fun j => st (ex171I.getD j 0), eI := fun _ => 0, N := 18 }

def r171F : List (StepResult Float) :=
  okL (route (tab (FL ex171O) (FL ex171Vs)) (tab (FL ex171O) (FL ex171O)) 0.5 0.0 10000.0 0.0 30
    (fun j => toF (ex171I.getD j 0)) 0.0 18)
def r171Q : List (StepResult ℚ) :=
  okL (route (tab c171.E c171.Vs) (tab c171.E c171.Qs) (1 / 2) 0 10000 0 30 c171.I 0 18)
def rep171 : RouteReport := c171.check r171F r171Q (tab (FL ex171O) (FL ex171O))

#eval (sci (worst rep171.psi), sci (worst rep171.out), sci (toD (maxL (rep171.out.map (·.1)))),
  sci (toD (maxL (rep171.out.map (·.2)))))
#guard rep171.ok

/-! ## 3. NEH 630 Example 17-2, first 9 steps (Δt = 0.5 day, as in Stage A) -/

def c172 : RouteCase :=
  { E := SL ex172E, Vs := SL ex172St, Qs := SL ex172O, dt := 1 / 2, lo := 580, hi := 595,
    h0 := 580, I := fun j => st (ex172I.getD j 0), eI := fun _ => 0, N := 9 }

def r172F : List (StepResult Float) :=
  okL (route (tab (FL ex172E) (FL ex172St)) (tab (FL ex172E) (FL ex172O)) 0.5 580.0 595.0 0.0 60
    (fun j => toF (ex172I.getD j 0)) 580.0 9)
def r172Q : List (StepResult ℚ) :=
  okL (route (tab c172.E c172.Vs) (tab c172.E c172.Qs) (1 / 2) 580 595 0 30 c172.I 580 9)
def rep172 : RouteReport := c172.check r172F r172Q (tab (FL ex172E) (FL ex172O))

#eval (sci (worst rep172.psi), sci (worst rep172.out), sci (toD (maxL (rep172.out.map (·.1)))),
  sci (toD (maxL (rep172.out.map (·.2)))))
#guard rep172.ok

/-! ## 4. End to end: Example 16-1's storm through Example 17-2's reservoir -/

def wsF : Watershed Float := ⟨areasF, lamF, AF, TcF, 484.0⟩
def wsQ : Watershed ℚ := ⟨areasQ, lamQ, AQ, TcQ, 484⟩
def EF : List Float := FL ex172E
def VhF : List Float := FL ex172Vh
def OF : List Float := FL ex172O
def pondF : PondSpec Float := ⟨tab EF VhF, tab EF OF, 580.0, 595.0, 580.0⟩
def pondQ : PondSpec ℚ := ⟨tab (SL ex172E) (SL ex172Vh), tab (SL ex172E) (SL ex172O), 580, 595, 580⟩

def e2eF : Option (ChainResult Float) :=
  (runChain .composite wsF psF duhF 27 dtF pondF 0.0 30 46).toOption
def e2eQ : Option (ChainResult ℚ) :=
  (runChain .composite wsQ psQ duhQ 27 dtQ pondQ 0 30 46).toOption

def rF : ChainResult Float := e2eF.getD ⟨.ok 0 0, [], [], []⟩
def rQ : ChainResult ℚ := e2eQ.getD ⟨.ok 0 0, [], [], []⟩

/-- Bound on the Float inflow at step `j` (`conv_eval_err`). -/
def eIn (j : ℕ) : ℚ := eConv rQ.excess rQ.uh excE uhE j

def ce2e : RouteCase :=
  { E := SL ex172E, Vs := SL ex172Vh, Qs := SL ex172O, dt := dtQ, lo := 580, hi := 595, h0 := 580,
    I := rQ.inflow, eI := eIn, N := 46 }

def e2eExc : List (ℚ × ℚ) :=
  (List.range 20).map fun i => (|R (rF.excess.getD i 0) - rQ.excess.getD i 0|, excE.getD i 0)
def e2eUH : List (ℚ × ℚ) :=
  (List.range 27).map fun k => (|R (rF.uh.getD k 0) - rQ.uh.getD k 0|, uhE.getD k 0)
def e2eIn : List (ℚ × ℚ) :=
  (List.range 47).map fun j => (|R (rF.inflow j) - rQ.inflow j|, eIn j)
def repE2E : RouteReport := ce2e.check rF.steps rQ.steps pondF.Q

#eval (e2eF.isSome, e2eQ.isSome, rF.guard.isOk, sci (worst e2eExc), sci (worst e2eUH), sci (worst e2eIn))
#eval (sci (toD (maxL (e2eIn.map (·.1)))), sci (toD (maxL (e2eIn.map (·.2)))))
#eval (sci (worst repE2E.psi), sci (worst repE2E.out), sci (toD (maxL (repE2E.out.map (·.1)))),
  sci (toD (maxL (repE2E.out.map (·.2)))))
/-- The part of the end-to-end outflow bound that is rounding, `segMax + 2 Σ (η + η_r)`; the rest
is the two bisections' own residuals (they stop after 30 passes). -/
def roundingPart : ℚ := segMax ce2e.tQ + 2 * sumRange 46 fun j => ce2e.η + ce2e.ηr j
#eval sci (toD roundingPart)

-- Both runs complete; the guard says ok; every stage is inside its proved bound.
#guard e2eF.isSome && e2eQ.isSome && rF.guard.isOk
#guard allIn e2eExc && allIn e2eUH && allIn e2eIn && repE2E.ok

-- The Float end-to-end results agree with Step 4's checked numbers: outflow peak 140.49–140.50
-- ft³/s at step 32 (9.6 h), water at 586.50–586.51 ft, inflow peak 2,351.79–2,351.80 ft³/s.
def outF (j : ℕ) : Float := pondF.Q (rF.level 580.0 j)
#eval (outF 32, rF.level 580.0 32, rF.inflow 21)
#guard 140.49 < outF 32 && outF 32 < 140.5 && 586.5 < rF.level 580.0 32 &&
  rF.level 580.0 32 < 586.51 && (List.range 47).all (fun j => outF j ≤ outF 32)

/-! ## 5. Storing the inputs (measured, no bound claimed) -/

/-- Step 4's exact run on the decimal inputs (`Chain.e2eRun`) against the exact run on the stored
inputs: the effect of storing 0.3 h, 2.3 h, 4.6 mi², 0.2, the rainfall and the tables as Floats. -/
def storeEffect : ℚ :=
  match e2eRun with
  | .ok r => maxL ((List.range 47).map fun j => |e2ePond.Q (r.level 580 j) - pondQ.Q (rQ.level 580 j)|)
  | .error _ => 1000
#eval sci (toD storeEffect)
#guard storeEffect < 1 / 10 ^ 9

end Chain.FloatCheck
