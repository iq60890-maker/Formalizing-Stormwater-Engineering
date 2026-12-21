/-
Routing — Stage A benchmark: NEH Examples 17-1 and 17-2 computed from the inflow alone.

Source: USDA-NRCS, National Engineering Handbook Part 630, Chapter 17, Flood Routing
        (210-VI-NEH, Amend. 69, April 2014): Example 17-1 (Tables 17-5, 17-7) and Example 17-2
        (Tables 17-11, 17-12; "The peak outflow is 364 cubic feet per second … the peak elevation
        is 589.9 feet, and the peak storage is 646.4 cubic feet per second-days").

`Example.lean` checks each printed row from the printed row before it. Here nothing printed is
used except the inflow column and the tables of the reservoir or reach: every outflow is
computed from the start, the way design software would, and then compared with the printed
column. Three runs:

1. Example 17-1, outflow form: `O₂ = P⁻¹((I₁ + I₂)/2 + P(O₁) − O₁)` on the working curve
   `P = S/Δt + O/2` (Table 17-5), with the inverse read exactly from the swapped table
   (`Table.seg_swap`) and every reading through the checked `Table.lookup`.
2. Example 17-2, outflow form, switching between the 0.5-day and 0.1-day working curves at 4.5
   and 6.0 days as the handbook does.
3. Example 17-2, level form (Step 8's `route`, bisection with 30 passes) on the elevation,
   discharge and storage columns of Table 17-11, `Δt` = 0.5, 0.1, then 0.5 day.

All three are exact fractions and checked by the kernel. The printed tables are rounded to whole
ft³/s and carry their rounded values forward; the runs here do not round. The deviations found
are stated in each theorem.

Units as printed: ft³/s, h, days, ft, ft³/s-days.
-/
import StormwaterLean.Routing.Solver

namespace Routing

namespace Benchmark

open Table Pond Solver

variable {α : Type*}

/-! ## The outflow form (any number type) -/

/-- **One outflow-form step** (eq. 17-3 with a working curve `P(O)` given as columns `tO`, `tP`):
`O₂ = P⁻¹((I₁ + I₂)/2 + P(O₁) − O₁)`, or the reason a table cannot be read. -/
def oStep [Add α] [Sub α] [Mul α] [Div α] [LE α] [DecidableLE α] [LT α] [DecidableLT α]
    [OfNat α 2] (tO tP : List α) (I₁ I₂ O₁ : α) : Except LookupError α := do
  let p ← lookup (tO.zip tP) O₁
  lookup (tP.zip tO) ((I₁ + I₂) / 2 + p - O₁)

/-- **The outflow-form run** for rows `0 … N`, from `O₀ = 0`: row `n` uses working curve `tP n`;
a row with `skip n` repeats the previous outflow (the handbook's curve-change rows, which repeat a
time). Returns `[O₀, …, O_N]` or the first failing step and the reason. -/
def oRun [Add α] [Sub α] [Mul α] [Div α] [LE α] [DecidableLE α] [LT α] [DecidableLT α]
    [OfNat α 0] [OfNat α 2] (tO : List α) (tP : ℕ → List α) (I : ℕ → α) (skip : ℕ → Bool) :
    ℕ → Except (ℕ × LookupError) (List α)
  | 0 => .ok [0]
  | n + 1 => do
    let os ← oRun tO tP I skip n
    let o₁ := os.getLastD 0
    if skip (n + 1) then return os ++ [o₁]
    match oStep tO (tP (n + 1)) (I n) (I (n + 1)) o₁ with
    | .ok o₂ => return os ++ [o₂]
    | .error e => .error (n, e)

/-- Largest `|computed − printed|` over the rows (0 if the run failed or a column is short). -/
def maxDev {ε : Type} (r : Except ε (List ℚ)) (printed : List ℚ) : ℚ :=
  match r with
  | .ok xs => if xs.length = printed.length then
      ((xs.zip printed).map fun p => |p.1 - p.2|).foldl max 0 else 1000000
  | .error _ => 1000000

/-! ## Example 17-1 -/

/-- Example 17-1 from the inflow alone (`Δt = 0.5` h, Table 17-5's working curve). -/
def ex171Run : Except (ℕ × LookupError) (List ℚ) :=
  oRun ex171O (fun _ => ex171P) (fun j => ex171I.getD j 0) (fun _ => false) 18

/-- **Example 17-1 reproduced from the inflow alone**: all 19 outflows (0.0 to 9.0 h) are within
0.85 ft³/s of the printed Table 17-7 (largest difference 0.845, at 3.0 h). The computed peak is
3,826.2 ft³/s at 3.0 h; the handbook prints 3,827 at 3.0 h. -/
theorem ex171_bench :
    maxDev ex171Run ex171Out < 85 / 100 ∧
      (match ex171Run with
        | .ok os => decide (3826 < os.getD 6 0 ∧ os.getD 6 0 < 3826.2 ∧ ∀ o ∈ os, o ≤ os.getD 6 0)
        | .error _ => false) = true := by
  decide +kernel

/-! ## Example 17-2 -/

/-- The working curve of row `n`: 0.1-day curve in rows 10–25, else the 0.5-day curve. -/
def ex172P (n : ℕ) : List ℚ := if 10 ≤ n ∧ n ≤ 25 then ex172P1 else ex172P5

/-- Example 17-2 in the outflow form, from the inflow alone, with the handbook's curve changes. -/
def ex172ORun : Except (ℕ × LookupError) (List ℚ) :=
  oRun ex172O ex172P (fun j => ex172I.getD j 0) (fun n => n == 10 || n == 26) 34

/-- **Example 17-2 (outflow form) reproduced from the inflow alone**: all 35 outflows (0 to 10
days, both curve changes) are within 0.52 ft³/s of the printed Table 17-12 (largest 0.519 at 8.0
days, on the recession after switching back to the 0.5-day curve). -/
theorem ex172_bench_O : maxDev ex172ORun ex172Out < 52 / 100 := by
  decide +kernel

/-- Example 17-2 in the level form: Step 8's solver with `Δt` = 0.5 day (rows 0–9), 0.1 day (rows
10–25) and 0.5 day (rows 26–34), 30 bisection passes, bracket 580–595 ft. Returns the 35 levels. -/
def ex172HRun : Except (ℕ × StepError ℚ) (List ℚ) := do
  let I := fun j => ex172I.getD j 0
  let s₁ ← route ex172V ex172Q (1 / 2) 580 595 0 30 I 580 9
  let h₉ := (s₁.getLast?.map (·.level)).getD 580
  let s₂ ← route ex172V ex172Q (1 / 10) 580 595 0 30 (fun j => I (10 + j)) h₉ 15
  let h₂₅ := (s₂.getLast?.map (·.level)).getD 580
  let s₃ ← route ex172V ex172Q (1 / 2) 580 595 0 30 (fun j => I (26 + j)) h₂₅ 8
  return [580] ++ s₁.map (·.level) ++ [h₉] ++ s₂.map (·.level) ++ [h₂₅] ++ s₃.map (·.level)

/-- **Example 17-2 (level form) reproduced from the inflow alone**: all 35 outflows are within
0.51 ft³/s of the printed Table 17-12. Peaks: outflow between 364.1 and 364.2 ft³/s (printed
364), elevation between 589.89 and 589.90 ft (printed 589.9), storage between 647.9 and 648.0
ft³/s-days (printed 646.4).

The storage differs by 1.5 ft³/s-days because the handbook reads its peak storage from the
rounded peak outflow 364 ft³/s (589.875 ft, 646.42 ft³/s-days; `neh_round_trip`). Between 588.5
and 590 ft the outflow rises only 8 ft³/s per foot while storage rises 77.5 ft³/s-days per foot,
so rounding 364.16 down to 364 moves the level 0.02 ft and the storage 1.5 ft³/s-days. -/
theorem ex172_bench_H :
    (match ex172HRun with
      | .ok hs => decide (hs.length = 35 ∧
          ((hs.map ex172Q).zip ex172Out).all (fun p => decide (|p.1 - p.2| < 51 / 100)) ∧
          (∃ h ∈ hs, 364.1 < ex172Q h ∧ 589.89 < h ∧ h < 589.9 ∧ 647.9 < ex172V h ∧
            ex172V h < 648) ∧
          ∀ h ∈ hs, ex172Q h < 364.2 ∧ h < 589.9)
      | .error _ => false) = true := by
  decide +kernel

end Benchmark

end Routing
