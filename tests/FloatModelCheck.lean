/-
Float tests for `Routing/FloatModel.lean` and `Routing/FloatRun.lean` (Stage A, gap 1).

Author: Eswar Chandra Pudur Vrushailapathi.

Measurements, not proofs. Each check runs the solver's code on Float, reads the exact value of
every Float result (`FloatRun.toRat`), computes the exact answer in fractions for the same stored
numbers, and checks that the measured error lies inside the bound that `FloatModel.lean` proves
under the standard rounding model (`u = 2⁻⁵³`). A failure would mean the hardware or Lean's Float
does not follow the model, or a bound is wrong. Run: `lake env lean tests/FloatModelCheck.lean`.
-/
import StormwaterLean.Routing.FloatModel
import StormwaterLean.Routing.FloatRun

namespace Routing.FloatModel.Check

open Routing.Table Routing.Pond Routing.Solver Routing.FloatRun

def u : ℚ := unitRoundoff
def toF (q : ℚ) : Float := Float.ofInt q.num / Float.ofNat q.den
def R (f : Float) : ℚ := (toRat f).getD 0

/-! ## Exact decoding of Float values -/

#guard toRat 0.5 == some (1 / 2)
#guard toRat 0.1 == some (3602879701896397 / 36028797018963968)
#guard toRat (-3.0) == some (-3)
#guard toRat (2.0 ^ 80) == some (2 ^ 80)
#guard toRat 5e-324 == some (1 / 2 ^ 1074)
#guard toRat (0.0 / 0.0) == none && toRat (1.0 / 0.0) == none && toRat (-1.0 / 0.0) == none

/-! ## Float table check: NaN and infinite entries are rejected with their row -/

#guard validateF [580.0, 581.0, 582.0] [0.0, 1.0 / 0.0, 3.0] == .error (.notFinite 1)
#guard validateF [580.0, 0.0 / 0.0, 582.0] [0.0, 1.0, 3.0] == .error (.notFinite 1)
#guard validateF [580.0, 581.0, 582.0] [0.0, 2.0, 1.0] == .error (.table (.decreasing 1))
#guard (validateF [580.0, 581.0] [0.0, 2.0]).toOption.isSome

/-! ## Example 17-2 tables as stored in Float, and the same stored numbers as exact fractions -/

def EF : List Float := ex172E.map toF
def SF : List Float := ex172St.map toF
def OF : List Float := ex172O.map toF
def tVF := EF.zip SF
def tQF := EF.zip OF
def tVQ : List (ℚ × ℚ) := tVF.map fun p => (R p.1, R p.2)
def tQQ : List (ℚ × ℚ) := tQF.map fun p => (R p.1, R p.2)

def VF (h : Float) : Float := (seg tVF h).getD 0.0
def QF (h : Float) : Float := (seg tQF h).getD 0.0
def VQ (h : ℚ) : ℚ := (seg tVQ h).getD 0
def QQ (h : ℚ) : ℚ := (seg tQQ h).getD 0

-- The stored tables pass the Float check.
#guard (validateF EF SF).toOption.isSome && (validateF EF OF).toOption.isSome

/-- `lerp_eval_err`'s bound `8u(|y₀| + |y₁ − y₀|)` on the segment that holds `x`. -/
def segBound : List (ℚ × ℚ) → ℚ → ℚ
  | [], _ => 0
  | p :: t, x =>
    match t with
    | q :: _ => if x ≤ q.1 then 8 * u * (|p.2| + |q.2 - p.2|) else segBound t x
    | [] => 0

/-- `psi_eval_err`'s bound with `Δt = 1/2`. -/
def psiBound (x : ℚ) : ℚ :=
  (1 + u) ^ 2 * (segBound tVQ x / (1 / 2) + segBound tQQ x / 2) +
    3 * u * (|VQ x| / (1 / 2) + |QQ x| / 2)

/-- Levels 580, 580.005, …, 595 ft (3,001 levels, as Floats). -/
def hs : List Float := (List.range 3001).map fun i => 580.0 + i.toFloat / 200.0

/-- Measured error of the Float ψ against the exact ψ of the stored numbers, and the bound. -/
def psiErrs : List (ℚ × ℚ) := hs.map fun h =>
  (|R (psi VF QF 0.5 h) - psi VQ QQ (1 / 2) (R h)|, psiBound (R h))

def worstRatio : Float :=
  psiErrs.foldl (fun m p => max m (Float.ofScientific p.1.num.natAbs false 0 /
    Float.ofScientific p.1.den false 0 / (toF p.2))) 0.0

#eval (worstRatio, toF (psiErrs.foldl (fun m p => max m p.1) 0))

-- At every level the measured Float error in ψ is inside the proven bound
-- (measured: the largest error is 3.4e-13 ft³/s; the largest error/bound ratio is 0.15).
#guard psiErrs.all fun p => p.1 ≤ p.2

/-! ## The route: computed levels against the proven bound -/

def I (j : ℕ) : ℚ := ex172I.getD j 0
def IF (j : ℕ) : Float := toF (I j)

def runF : List (StepResult Float) :=
  match route VF QF 0.5 580.0 595.0 0.0 60 IF 580.0 9 with | .ok ss => ss | _ => []
def runQ : List (StepResult ℚ) :=
  match route VQ QQ (1 / 2) 580 595 0 60 I 580 9 with | .ok ss => ss | _ => []

/-- The bound `η` on `|ψ̃ − ψ|` over the whole bracket, and the largest |V|, |Q| there. -/
def maxOf (f : ℚ × ℚ → ℚ) (t : List (ℚ × ℚ)) : ℚ := t.foldl (fun m p => max m (f p)) 0
def segMax (t : List (ℚ × ℚ)) : ℚ :=
  ((t.zip t.tail).map fun pq => 8 * u * (|pq.1.2| + |pq.2.2 - pq.1.2|)).foldl max 0
def Vmax : ℚ := maxOf (fun p => |p.2|) tVQ
def Qmax : ℚ := maxOf (fun p => |p.2|) tQQ
def η : ℚ := (1 + u) ^ 2 * (segMax tVQ / (1 / 2) + segMax tQQ / 2) + 3 * u * (Vmax / (1 / 2) + Qmax / 2)

/-- `rhs_eval_err`'s bound for step `j` (with `e_φ = η`). -/
def ηr (j : ℕ) : ℚ :=
  (1 + u) * ((2 + u) * u * |I j + I (j + 1)| / 2 + η) +
    u * (|I j + I (j + 1)| / 2 + Vmax / (1 / 2) + Qmax / 2)

/-- `rounded_route_error`'s bound after `N` steps, plus the exact run's own residuals (it stands in
for the exact routing; `route_error`). -/
def bound (N : ℕ) : ℚ :=
  ((List.range N).map fun j => R ((runF.getD j ⟨0, 0, 0, 0⟩).resid) / (1 - u) + η + ηr j).sum +
    ((List.range N).map fun j => (runQ.getD j ⟨0, 0, 0, 0⟩).resid).sum

/-- Measured `|ψ(h_N) − ψ(x_N)|` for `N = 1 … 9`, exact ψ at the Float levels vs at the exact run. -/
def measured (N : ℕ) : ℚ :=
  |psi VQ QQ (1 / 2) (R (runF.getD (N - 1) ⟨0, 0, 0, 0⟩).level) -
    psi VQ QQ (1 / 2) (runQ.getD (N - 1) ⟨0, 0, 0, 0⟩).level|

#eval (toF η, (List.range 9).map fun j => (toF (measured (j + 1)), toF (bound (j + 1))))
-- Measured: η ≈ 3.1e-12 ft³/s; the difference stays below 1.2e-11 ft³/s over 9 steps, while the
-- bound grows from 1.9e-11 to 1.9e-10 ft³/s (it adds every step's worst case).

-- Both runs complete all 9 steps.
#guard runF.length == 9 && runQ.length == 9
-- After every step the measured difference is inside the proven bound.
#guard (List.range 9).all fun j => measured (j + 1) ≤ bound (j + 1)

end Routing.FloatModel.Check
