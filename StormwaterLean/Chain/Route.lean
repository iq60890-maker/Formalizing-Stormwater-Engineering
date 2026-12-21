/-
Chain (Stage B) — Step 4: rain → runoff → flood hydrograph → pond, in one run.

Source: USDA-NRCS, National Engineering Handbook Part 630, Chapter 16, Hydrographs
        (210-VI-NEH, March 2007): Example 16-1, Steps 7–10 and Table 16-4(d) (the flood
        hydrograph by the "strip of paper" sum); Chapter 17, Flood Routing (210-VI-NEH,
        Amend. 69, April 2014): eq. 17-2, eq. 17-3, the time-step warning on p. 17-11, and
        Example 17-2 (Table 17-11, the reservoir used for the end-to-end run).

The chain so far: Step 1 turns a cumulative rainfall table into the runoff in each time step,
Step 2 checks the storm depth against `10/(1 + λ)`, Step 3 computes the unit hydrograph at the
time step. This file joins them to Stage A's pond solver:

  rainfall table ──(Steps 1–2)──▶ step runoffs `p₀, p₁, …` (in)
  unit hydrograph ──(Step 3)───▶ ordinates `u₀, u₁, …` (ft³/s per inch)
  flood hydrograph      `I n = Σ_{k ≤ n} p k · u (n − k)`   (NEH Ex. 16-1, Step 9)
  pond (Stage A)        `ψ(h_{n+1}) = (I n + I (n+1))/2 + φ(h n)`   (eq. 17-3, level form)

`runChain` does all of it with exact fractions (or reals) and returns every intermediate list, or
the first stage that refused, with the reason. It never returns a made-up number.

What is proved:
* **Flows are never negative**: the flood hydrograph (every ordinate) and the pond outflow (every
  computed level) are `≥ 0`.
* **Mass balance from rain to outlet**: runoff depth × unit hydrograph volume = outflow volume +
  water left in the pond, to within `Δt Σ ρ`, the solver's own reported residuals. With the
  composite CN the runoff depth is Module 1's `Q(P)` for the whole storm; with separate subareas it
  is `Σ wₖ Q(P, CNₖ)`. If the unit hydrograph holds exactly one inch, the runoff volume is
  `645.33 · A · Q`.
* **Peak outflow ≤ peak inflow** (plus the largest residual) whenever `φ(h) = V(h)/Δt − Q(h)/2`
  never falls with level, i.e. `Δt ≤ 2 ΔV/ΔQ` on every segment of the pond tables. This is a
  condition, not a formality: without it the scheme can return an outflow peak higher than the
  inflow peak (`peak_needs_dt_limit`).
* **A check for table ponds** (`pondCheck`): from the node values alone it decides that `ψ` and
  `φ` never fall, that the rating never falls and that outflow is `≥ 0`, everywhere between the
  first and last rows (`pondCheck_sound`).

Benchmarks (exact fractions, checked by the kernel): the chain's flood hydrograph for NEH Example
16-1 against Table 16-4(d); the chain's routing on Example 17-2 is Stage A's solver itself; an
end-to-end run of Example 16-1's storm through Example 17-2's reservoir, with the proved
properties checked on the numbers. No handbook example routes a rainfall-generated hydrograph
through a pond, so the end-to-end run has no printed answer.

Units: time in hours, flow in ft³/s, rainfall and runoff in inches, area in mi², pond storage in
ft³/s·h (1 acre-ft = 12.1 ft³/s·h, 1 ft³/s-day = 24 ft³/s·h), level in ft.
-/
import StormwaterLean.Chain.UnitHydro
import StormwaterLean.Routing.Solver

namespace Chain

open Routing Routing.Table Routing.Pond Routing.Solver Finset

variable {α : Type*}

/-! ## The flood hydrograph from two lists (any number type) -/

/-- **Flood hydrograph ordinate `n`** from the step runoffs `p` (in) and the unit hydrograph
ordinates `u` (ft³/s per inch): `Σ_{k ≤ n} p k · u (n − k)`, entries past the end of a list read
as 0. This is Module 3's `UH.conv` (`convAt_real`), computed from lists. -/
def convAt [Add α] [Mul α] [OfNat α 0] (p u : List α) (n : ℕ) : α :=
  ((List.range (n + 1)).map fun k => p.getD k 0 * u.getD (n - k) 0).sum

/-- A list sum over `List.range` is the `Finset` sum over `range`. -/
theorem sum_map_range [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    ((List.range m).map f).sum = ∑ k ∈ range m, f k := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- `convAt` as a `Finset` sum. -/
theorem convAt_eq_sum [Semiring α] (p u : List α) (n : ℕ) :
    convAt p u n = ∑ k ∈ range (n + 1), p.getD k 0 * u.getD (n - k) 0 :=
  sum_map_range _ _

/-- **The list convolution is Module 3's convolution** over the real numbers. -/
theorem convAt_real (p u : List ℝ) (n : ℕ) :
    convAt p u n = UH.conv (fun k => p.getD k 0) (fun j => u.getD j 0) n :=
  convAt_eq_sum p u n

/-- Exact fractions are real numbers: the convolution of fraction lists, read as a real number,
is the convolution of the real lists. -/
theorem convAt_cast (p u : List ℚ) (n : ℕ) :
    ((convAt p u n : ℚ) : ℝ) = convAt (p.map ((↑) : ℚ → ℝ)) (u.map ((↑) : ℚ → ℝ)) n := by
  rw [convAt_eq_sum, convAt_eq_sum, Rat.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Rat.cast_mul, ← Rat.cast_zero (α := ℝ), List.getD_map, List.getD_map]

/-! ## Runoff method, inputs, errors and the chain run (any number type) -/

/-- Which runoff to route (Stage B choice: both can be routed and compared). -/
inductive Method
  /-- One area-weighted curve number for the whole watershed. -/
  | composite
  /-- Each subarea's runoff from its own curve number, area-weighted. -/
  | subarea
  deriving DecidableEq, Repr

/-- The step runoffs by the chosen method (Step 1). -/
def excessOf [Add α] [Sub α] [Mul α] [Div α] [HPow α ℕ α] [OfNat α 0] [OfNat α 1000]
    [OfNat α 10] [LE α] [DecidableLE α] (m : Method) (lam : α) (areas : List (α × α))
    (ps : List α) : List α :=
  match m with
  | .composite => incComposite lam areas ps
  | .subarea => incSubarea lam areas ps

/-- The watershed: land covers, initial abstraction ratio, area and timing. -/
structure Watershed (α : Type*) where
  /-- Land covers as (area fraction, curve number). -/
  areas : List (α × α)
  /-- Initial abstraction ratio `λ` (0.2 in TR-55). -/
  lam : α
  /-- Drainage area, mi². -/
  area : α
  /-- Time of concentration, h. -/
  Tc : α
  /-- Peak rate factor (484 for the standard NRCS unit hydrograph). -/
  prf : α

/-- The pond: storage `V` (ft³/s·h) and outflow `Q` (ft³/s) as functions of the water level, the
range of levels the solver may search (`lo`, `hi`), and the starting level. -/
structure PondSpec (α : Type*) where
  /-- Storage at level `h`, ft³/s·h. -/
  V : α → α
  /-- Outflow at level `h`, ft³/s. -/
  Q : α → α
  /-- Lowest level the solver may return (the pond bottom). -/
  lo : α
  /-- Highest level the solver may return (top of the data). -/
  hi : α
  /-- Level at time zero. -/
  h0 : α

/-- Why a chain run stopped. -/
inductive ChainError (α : Type*)
  /-- Step 1 refused the rainfall table. -/
  | rain (e : RainError)
  /-- Step 3 refused the unit hydrograph input. -/
  | uh (e : UHError)
  /-- The pond step `step` could not be solved (Stage A's reason). -/
  | route (step : ℕ) (e : StepError α)
  deriving Repr

/-- Everything a chain run computes. -/
structure ChainResult (α : Type*) where
  /-- Step 2: the storm-depth guard, with `P` and `10/(1 + λ)`. -/
  guard : Guard α
  /-- Step 1: runoff in each time step (in). -/
  excess : List α
  /-- Step 3: unit hydrograph ordinates at `0, Δt, 2Δt, …` (ft³/s per inch). -/
  uh : List α
  /-- Stage A: one result per pond step (level, final bracket, residual bound). -/
  steps : List (StepResult α)

/-- **The chain run.** Check the rainfall table; compute the step runoffs (Step 1) and the guard
(Step 2); compute `nUH` unit hydrograph ordinates at the time step `dt` from the dimensionless
table `duh`, with `Tp = dt/2 + 0.6 Tc` and `qp = PRF · A / Tp` per inch (Step 3); route the flood
hydrograph `I = convAt excess uh` through the pond for `N` steps of `dt` with Stage A's solver
(bisection, `passes` halvings or until the residual is `≤ ε`). -/
def runChain [Add α] [Sub α] [Mul α] [Div α] [HPow α ℕ α] [OfNat α 0] [OfNat α 1] [OfNat α 2]
    [OfNat α 3] [OfNat α 5] [OfNat α 10] [OfNat α 1000] [NatCast α] [LE α] [DecidableLE α] [LT α]
    [DecidableLT α] (m : Method) (ws : Watershed α) (ps : List α) (duh : List (α × α)) (nUH : ℕ)
    (dt : α) (pond : PondSpec α) (ε : α) (passes N : ℕ) : Except (ChainError α) (ChainResult α) :=
  match checkRain ps with
  | .error e => .error (.rain e)
  | .ok () =>
    match uhOrdinates duh (tpOf dt ws.Tc) (qpOf ws.prf ws.area 1 (tpOf dt ws.Tc)) dt nUH with
    | .error e => .error (.uh e)
    | .ok u =>
      match route pond.V pond.Q dt pond.lo pond.hi ε passes
          (convAt (excessOf m ws.lam ws.areas ps) u) pond.h0 N with
      | .error (k, e) => .error (.route k e)
      | .ok ss => .ok ⟨guard ws.lam ps, excessOf m ws.lam ws.areas ps, u, ss⟩

/-- The inflow (flood hydrograph) of a run at step `j`, ft³/s. -/
def ChainResult.inflow [Add α] [Mul α] [OfNat α 0] (r : ChainResult α) (j : ℕ) : α :=
  convAt r.excess r.uh j

/-- The water level of a run at step `j` (`h0` at `j = 0`). -/
def ChainResult.level [OfNat α 0] (r : ChainResult α) (h0 : α) (j : ℕ) : α :=
  levels h0 r.steps j

/-- **What a successful run is**: the rainfall table passed; `excess` is Step 1's runoff by the
chosen method; `uh` is Step 3's unit hydrograph; and `steps` is Stage A's route of the flood
hydrograph through the pond. -/
theorem runChain_ok [Add α] [Sub α] [Mul α] [Div α] [HPow α ℕ α] [OfNat α 0] [OfNat α 1]
    [OfNat α 2] [OfNat α 3] [OfNat α 5] [OfNat α 10] [OfNat α 1000] [NatCast α] [LE α]
    [DecidableLE α] [LT α] [DecidableLT α] {m : Method} {ws : Watershed α} {ps : List α}
    {duh : List (α × α)} {nUH : ℕ} {dt : α} {pond : PondSpec α} {ε : α} {passes N : ℕ}
    {r : ChainResult α} (h : runChain m ws ps duh nUH dt pond ε passes N = .ok r) :
    checkRain ps = .ok () ∧ r.excess = excessOf m ws.lam ws.areas ps ∧
      uhOrdinates duh (tpOf dt ws.Tc) (qpOf ws.prf ws.area 1 (tpOf dt ws.Tc)) dt nUH = .ok r.uh ∧
      route pond.V pond.Q dt pond.lo pond.hi ε passes r.inflow pond.h0 N = .ok r.steps ∧
      r.guard = guard ws.lam ps := by
  unfold runChain at h
  split at h
  · cases h
  · rename_i hc
    split at h
    · cases h
    · rename_i u hu
      split at h
      · cases h
      · rename_i ss hss
        cases h
        exact ⟨hc, rfl, hu, hss, rfl⟩

/-! ## Ponds given by tables on one elevation column (any number type) -/

/-- Reading a value column `ys` on the elevation column `E` at level `h` (straight lines between
rows; Stage A's `Table.seg`). The Stage A benchmark pond `Pond.ex172V` is `tab ex172E ex172St`. -/
def tab [Add α] [Sub α] [Mul α] [Div α] [LE α] [DecidableLE α] [OfNat α 0] (E ys : List α)
    (h : α) : α :=
  (seg (E.zip ys) h).getD 0

/-- `ψ` at the rows: `V/Δt + Q/2`, written `Δt⁻¹ V + 2⁻¹ Q`. -/
def psiNodes [Add α] [Mul α] [Inv α] [OfNat α 2] (Vs Qs : List α) (dt : α) : List α :=
  List.zipWith (fun v q => dt⁻¹ * v + 2⁻¹ * q) Vs Qs

/-- `φ` at the rows: `V/Δt − Q/2`, written `Δt⁻¹ V + (−2⁻¹) Q`. -/
def phiNodes [Add α] [Mul α] [Neg α] [Inv α] [OfNat α 2] (Vs Qs : List α) (dt : α) : List α :=
  List.zipWith (fun v q => dt⁻¹ * v + -2⁻¹ * q) Vs Qs

/-- **The pond check** for a table pond (elevations `E`, storages `Vs`, outflows `Qs`) with time
step `dt` and solver range `[lo, hi]`. It passes when `dt > 0`; the columns have equal lengths and
at least two rows; elevations rise; the outflow column, the `ψ` column and the `φ` column never
fall; the first outflow is `≥ 0`; `lo` is at or above the first row; and `hi` is at or below the
last row. The `φ` column never falling is the time-step condition `Δt ≤ 2 ΔV/ΔQ` on every
segment. Everything is checked at the rows only. -/
def pondCheck [Field α] [LinearOrder α] (E Vs Qs : List α) (dt lo hi : α) : Bool :=
  decide (0 < dt) && decide (Vs.length = E.length) && (validate E Qs).isOk &&
    (validate E (psiNodes Vs Qs dt)).isOk && (validate E (phiNodes Vs Qs dt)).isOk &&
    decide (0 ≤ Qs.headD 0) && decide (E.headD 0 ≤ lo) && decide (lo ≤ hi) &&
    (seg (E.zip Qs) hi).isSome && (seg (E.zip (psiNodes Vs Qs dt)) hi).isSome &&
    (seg (E.zip (phiNodes Vs Qs dt)) hi).isSome

section Field

variable [Field α] [LinearOrder α] [IsStrictOrderedRing α]

omit [LinearOrder α] [IsStrictOrderedRing α] in
/-- Straight-line interpolation is linear in the tabulated values. -/
theorem lerp_lin (c d x₀ x₁ y₀ y₁ z₀ z₁ x : α) :
    lerp x₀ (c * y₀ + d * z₀) x₁ (c * y₁ + d * z₁) x =
      c * lerp x₀ y₀ x₁ y₁ x + d * lerp x₀ z₀ x₁ z₁ x := by
  unfold lerp; ring

omit [LinearOrder α] [IsStrictOrderedRing α] in
/-- **Reading a combined column is combining the readings**: on one elevation column, the
table of `c·y + d·z` reads `c·(reading of y) + d·(reading of z)` at every level. -/
theorem tab_lin [LE α] [DecidableLE α] (c d : α) :
    ∀ (E ys zs : List α), ys.length = E.length → zs.length = E.length → ∀ x,
      tab E (List.zipWith (fun y z => c * y + d * z) ys zs) x = c * tab E ys x + d * tab E zs x
  | [], _, _, _, _, x => by simp [tab]
  | [_], [_], [_], _, _, x => by simp [tab]
  | e₀ :: e₁ :: E, y₀ :: y₁ :: ys, z₀ :: z₁ :: zs, hy, hz, x => by
    have ih := tab_lin c d (e₁ :: E) (y₁ :: ys) (z₁ :: zs) (by simpa using hy) (by simpa using hz) x
    simp only [tab, List.zipWith_cons_cons, List.zip_cons_cons, seg_cons_cons] at ih ⊢
    split_ifs
    · simp only [Option.getD_some]; exact lerp_lin ..
    · exact ih
  | [_], [], _, hy, _, _ => by simp at hy
  | [_], _ :: _ :: _, _, hy, _, _ => by simp at hy
  | [_], [_], [], _, hz, _ => by simp at hz
  | [_], [_], _ :: _ :: _, _, hz, _ => by simp at hz
  | _ :: _ :: _, [], _, hy, _, _ => by simp at hy
  | _ :: _ :: _, [_], _, hy, _, _ => by simp at hy
  | _ :: _ :: _, _ :: _ :: _, [], _, hz, _ => by simp at hz
  | _ :: _ :: _, _ :: _ :: _, [_], _, hz, _ => by simp at hz

omit [IsStrictOrderedRing α] in
/-- A table that can be read at `hi` can be read at every level below `hi`. -/
theorem seg_isSome_of_le : ∀ (t : List (α × α)) {x hi : α}, (seg t hi).isSome → x ≤ hi →
    (seg t x).isSome
  | [], _, _, h, _ => by simp at h
  | [_], _, _, h, _ => by simp at h
  | p :: q :: r, x, hi, h, hx => by
    rw [seg_cons_cons] at h ⊢
    split_ifs at h with h1
    · rw [ite_eq_left (hx.trans h1)]; rfl
    · split_ifs with h2
      · rfl
      · exact seg_isSome_of_le (q :: r) h hx

/-- **A validated table never falls below its last readable level**: if `validate E ys`
passes and the table can be read at `hi`, then `tab E ys` never falls on `(−∞, hi]`. -/
theorem tab_monotoneOn {E ys : List α} {hi : α} (hv : (validate E ys).isOk = true)
    (hs : (seg (E.zip ys) hi).isSome) : MonotoneOn (tab E ys) (Set.Iic hi) := by
  obtain ⟨t, ht⟩ : ∃ t, validate E ys = .ok t := by
    revert hv; cases validate E ys <;> simp [Except.isOk, Except.toBool]
  obtain ⟨rfl, -, -, hX, hY⟩ := validate_ok ht
  intro x hx y hy hxy
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (seg_isSome_of_le _ hs hx)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (seg_isSome_of_le _ hs hy)
  simp only [tab, ha, hb, Option.getD_some]
  exact seg_mono hX hY hxy ha hb

omit [LinearOrder α] [IsStrictOrderedRing α] in
theorem psi_tab [LE α] [DecidableLE α] {E Vs Qs : List α} (hV : Vs.length = E.length)
    (hQ : Qs.length = E.length) (dt x : α) :
    psi (tab E Vs) (tab E Qs) dt x = tab E (psiNodes Vs Qs dt) x := by
  rw [psiNodes, tab_lin _ _ E Vs Qs hV hQ, psi, div_eq_inv_mul, div_eq_inv_mul]

omit [LinearOrder α] [IsStrictOrderedRing α] in
theorem phi_tab [LE α] [DecidableLE α] {E Vs Qs : List α} (hV : Vs.length = E.length)
    (hQ : Qs.length = E.length) (dt x : α) :
    phi (tab E Vs) (tab E Qs) dt x = tab E (phiNodes Vs Qs dt) x := by
  rw [phiNodes, tab_lin _ _ E Vs Qs hV hQ, phi, div_eq_inv_mul, div_eq_inv_mul]; ring

/-- **What a passed pond check guarantees**, everywhere on `[lo, hi]` (not only at the rows):
`Δt > 0`; `ψ` never falls (so Stage A's solver finds the level, and its mass balance applies);
`φ` never falls (so the peak bound below applies); the rating never falls; and the outflow is
never negative. -/
theorem pondCheck_sound {E Vs Qs : List α} {dt lo hi : α}
    (h : pondCheck E Vs Qs dt lo hi = true) :
    0 < dt ∧ MonotoneOn (psi (tab E Vs) (tab E Qs) dt) (Set.Icc lo hi) ∧
      MonotoneOn (phi (tab E Vs) (tab E Qs) dt) (Set.Icc lo hi) ∧
      MonotoneOn (tab E Qs) (Set.Icc lo hi) ∧ ∀ x ∈ Set.Icc lo hi, 0 ≤ tab E Qs x := by
  simp only [pondCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdt, hVl⟩, hQv⟩, hψv⟩, hφv⟩, hQ0⟩, hlo⟩, hlohi⟩, hQs⟩, hψs⟩, hφs⟩ := h
  obtain ⟨tQ, htQ⟩ : ∃ t, validate E Qs = .ok t := by
    revert hQv; cases validate E Qs <;> simp [Except.isOk, Except.toBool]
  obtain ⟨rfl, hQl, h2, hX, -⟩ := validate_ok htQ
  have hsub : Set.Icc lo hi ⊆ Set.Iic hi := fun _ hx => hx.2
  have hQm := (tab_monotoneOn hQv hQs).mono hsub
  refine ⟨hdt, ?_, ?_, hQm, ?_⟩
  · intro x hx y hy hxy
    rw [psi_tab hVl hQl.symm, psi_tab hVl hQl.symm]
    exact tab_monotoneOn hψv hψs hx.2 hy.2 hxy
  · intro x hx y hy hxy
    rw [phi_tab hVl hQl.symm, phi_tab hVl hQl.symm]
    exact tab_monotoneOn hφv hφs hx.2 hy.2 hxy
  · intro x hx
    obtain ⟨e₀, e₁, E', rfl⟩ : ∃ e₀ e₁ E', E = e₀ :: e₁ :: E' := by
      rcases E with _ | ⟨e₀, _ | ⟨e₁, E'⟩⟩ <;> simp_all; omega
    obtain ⟨q₀, q₁, Q', rfl⟩ : ∃ q₀ q₁ Q', Qs = q₀ :: q₁ :: Q' := by
      rcases Qs with _ | ⟨q₀, _ | ⟨q₁, Q'⟩⟩ <;> simp_all
    have he : tab (e₀ :: e₁ :: E') (q₀ :: q₁ :: Q') e₀ = q₀ := by
      simp only [tab, List.zip_cons_cons]
      rw [seg_head (by simpa [List.zip_cons_cons] using hX)]; rfl
    simp only [List.headD_cons] at hQ0 hlo
    have := (tab_monotoneOn hQv hQs) (show e₀ ∈ Set.Iic hi from hlo.trans hlohi)
      (show x ∈ Set.Iic hi from hx.2) (hlo.trans hx.1)
    rw [he] at this
    exact hQ0.trans this

/-! ## Peak outflow ≤ peak inflow -/

/-- **One step cannot lift the outflow above the inflow peak** (plus the step's residual): if the
rating and `φ` never fall on `s`, both levels are in `s`, both inflows are at most `M`, the old
outflow is at most `M + R`, and the new level misses eq. 17-3 by at most `ρ ≤ R`, then the new
outflow is at most `M + R`. -/
theorem step_peak {V Q : α → α} {s : Set α} {Δt I₁ I₂ h₁ h₂ M R ρ : α} (hQ : MonotoneOn Q s)
    (hφ : MonotoneOn (phi V Q Δt) s) (h₁s : h₁ ∈ s) (h₂s : h₂ ∈ s) (hI₁ : I₁ ≤ M)
    (hI₂ : I₂ ≤ M) (hρ : ρ ≤ R) (hQ₁ : Q h₁ ≤ M + R)
    (hstep : psi V Q Δt h₂ ≤ rhs V Q Δt I₁ I₂ h₁ + ρ) : Q h₂ ≤ M + R := by
  by_contra hc
  push Not at hc
  have hlt : h₁ < h₂ := by
    by_contra hle
    push Not at hle
    have := hQ h₂s h₁s hle
    linarith
  have hφle := hφ h₁s h₂s hlt.le
  rw [psi_eq_phi_add] at hstep
  unfold rhs at hstep
  have : (I₁ + I₂) / 2 ≤ M := by linarith
  linarith

/-- **Peak outflow ≤ peak inflow + largest residual, for a whole route.** If `ψ`, `φ` and the
rating never fall on `[lo, hi]`, the route of `N` steps succeeds, every inflow up to step `N` is at
most `M`, every reported residual is at most `R`, and the start is in `[lo, hi]` with outflow at
most `M + R`, then every computed outflow is at most `M + R`. With an exact solve (`R = 0`) the
outflow never exceeds the inflow peak. -/
theorem route_peak {V Q : α → α} {Δt lo hi ε M R : α} {n : ℕ} {I : ℕ → α} {h₀ : α} {N : ℕ}
    {ss : List (StepResult α)} (hψ : MonotoneOn (psi V Q Δt) (Set.Icc lo hi))
    (hφ : MonotoneOn (phi V Q Δt) (Set.Icc lo hi)) (hQ : MonotoneOn Q (Set.Icc lo hi))
    (hr : route V Q Δt lo hi ε n I h₀ N = .ok ss) (hI : ∀ j ≤ N, I j ≤ M)
    (hR : ∀ j < N, resids ss j ≤ R) (h₀s : h₀ ∈ Set.Icc lo hi) (hQ₀ : Q h₀ ≤ M + R) :
    ∀ j ≤ N, Q (levels h₀ ss j) ≤ M + R := by
  obtain ⟨-, hok⟩ := route_ok hψ hr
  have hmem : ∀ j ≤ N, levels h₀ ss j ∈ Set.Icc lo hi := by
    intro j hj
    cases j with
    | zero => simpa [levels] using h₀s
    | succ j => exact (hok j (by omega)).1
  intro j
  induction j with
  | zero => intro _; simpa [levels] using hQ₀
  | succ j ih =>
    intro hj
    obtain ⟨-, hres⟩ := hok j (by omega)
    exact step_peak hQ hφ (hmem j (by omega)) (hmem (j + 1) hj) (hI j (by omega)) (hI (j + 1) hj)
      (hR j (by omega)) (ih (by omega)) (by linarith [(abs_le.1 hres).2])

/-- **Peak outflow ≤ peak inflow for an exact routing** (Stage A's `IsRoutingH`): if the rating
and `φ` never fall on `s`, every level is in `s`, the inflow never exceeds `M` and the start has
outflow at most `M`, the outflow never exceeds `M`. -/
theorem isRoutingH_peak {V Q : ℝ → ℝ} {s : Set ℝ} {Δt M : ℝ} {I h : ℕ → ℝ}
    (hQ : MonotoneOn Q s) (hφ : MonotoneOn (phi V Q Δt) s) (hR : IsRoutingH V Q Δt I h)
    (hs : ∀ n, h n ∈ s) (hI : ∀ n, I n ≤ M) (h0 : Q (h 0) ≤ M) : ∀ n, Q (h n) ≤ M := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    have := step_peak (R := 0) (ρ := 0) hQ hφ (hs n) (hs (n + 1)) (hI n) (hI (n + 1)) le_rfl
      (by simpa using ih) (by rw [hR n, add_zero])
    simpa using this

end Field

/-- **The time-step condition is needed.** A pond with storage `V(h) = h` and rating
`Q(h) = 10 h` (both rising), routed with `Δt = 1` from an empty pond with inflow `0, 1, 1`, has
levels `0, 1/12, 1/9`, which satisfy eq. 17-3 exactly at both steps; the outflow at the second step
is `10/9`, above the inflow peak 1. Here `φ(h) = −4h` falls with level: `Δt = 1` exceeds
`2 ΔV/ΔQ = 0.2`. -/
theorem peak_needs_dt_limit :
    let V : ℝ → ℝ := fun h => h
    let Q : ℝ → ℝ := fun h => 10 * h
    let I : ℕ → ℝ := fun n => if n = 0 then 0 else 1
    let h : ℕ → ℝ := fun n => if n = 0 then 0 else if n = 1 then 1 / 12 else 1 / 9
    StrictMono V ∧ Monotone Q ∧ (∀ n, I n ≤ 1) ∧
      (∀ n < 2, psi V Q 1 (h (n + 1)) = rhs V Q 1 (I n) (I (n + 1)) (h n)) ∧
      1 < Q (h 2) ∧ StrictAnti (phi V Q 1) := by
  intro V Q I h
  refine ⟨fun a b hab => hab, fun a b hab => by simp only [Q]; linarith, fun n => ?_, ?_, ?_, ?_⟩
  · simp only [I]; split_ifs <;> norm_num
  · intro n hn
    interval_cases n <;> simp [psi, rhs, phi, V, Q, I, h] <;> norm_num
  · simp [Q, h]; norm_num
  · intro a b hab; simp only [phi, V, Q]; linarith

/-! ## Real numbers: flows are never negative, and mass balance from rain to outlet -/

section Real

open NRCS

/-- A list read past its end gives 0, so a list of non-negative numbers reads `≥ 0` everywhere. -/
theorem getD_nonneg {l : List ℝ} (h : ∀ x ∈ l, 0 ≤ x) (k : ℕ) : 0 ≤ l.getD k 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : l[k]? with
  | none => simp
  | some v => simpa using h v (List.mem_of_getElem? hk)

/-- Past its end a list reads 0. -/
theorem getD_eq_zero_of_ge {l : List ℝ} {k : ℕ} (hk : l.length ≤ k) : l.getD k 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]; rfl

/-- The entries of a list add up to its sum. -/
theorem sum_range_getD (l : List ℝ) : ∑ k ∈ range l.length, l.getD k 0 = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, sum_range_succ', List.sum_cons, add_comm]
    simpa using ih

/-- **No negative flood flow**: non-negative step runoffs and unit hydrograph ordinates give a
non-negative flood hydrograph at every step (Module 3's `conv_nonneg`). -/
theorem convAt_nonneg {p u : List ℝ} (hp : ∀ x ∈ p, 0 ≤ x) (hu : ∀ x ∈ u, 0 ≤ x) (n : ℕ) :
    0 ≤ convAt p u n := by
  rw [convAt_real]; exact UH.conv_nonneg (getD_nonneg hp) (getD_nonneg hu) n

/-- The pond's trapezoid inflow volume `Σ Δt (I_j + I_{j+1})/2` is the plain volume `Δt Σ I_j`
less half of the first and last ordinates. -/
theorem trapezoid_sum (Δt : ℝ) (I : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ range N, Δt / 2 * (I j + I (j + 1)) =
      Δt * ∑ j ∈ range (N + 1), I j - Δt / 2 * (I 0 + I N) := by
  induction N with
  | zero => simp; ring
  | succ N ih => rw [sum_range_succ, ih, sum_range_succ _ (N + 1)]; ring

/-- **Inflow volume = runoff × unit hydrograph volume.** If the unit hydrograph starts at 0 and the
route is long enough for the flood hydrograph to end (`#p + #u ≤ N + 1`), the inflow volume the
pond sees over `N` steps is `(Σ p) · Δt · (Σ u)`: (runoff depth) × (volume of the unit hydrograph
for one inch). Module 3's `sum_conv_eq_mul`. -/
theorem inflow_volume {p u : List ℝ} {N : ℕ} (hN : p.length + u.length ≤ N + 1)
    (hu0 : u.getD 0 0 = 0) (Δt : ℝ) :
    ∑ j ∈ range N, Δt / 2 * (convAt p u j + convAt p u (j + 1)) = p.sum * (Δt * u.sum) := by
  have hM : ∀ k, p.length ≤ k → p.getD k 0 = 0 := fun k hk => getD_eq_zero_of_ge hk
  have hR : ∀ j, u.length ≤ j → u.getD j 0 = 0 := fun j hj => getD_eq_zero_of_ge hj
  have h0 : convAt p u 0 = 0 := by rw [convAt_eq_sum, sum_range_one, Nat.sub_zero, hu0, mul_zero]
  have hNz : convAt p u N = 0 := by rw [convAt_real]; exact UH.conv_eq_zero_of_ge hM hR hN
  have hs : ∑ j ∈ range (N + 1), convAt p u j = p.sum * u.sum := by
    simp only [convAt_real]
    rw [UH.sum_conv_eq_mul hM hR (by omega), sum_range_getD, sum_range_getD]
  rw [trapezoid_sum, hs, h0, hNz]; ring

/-- **Mass balance from runoff to outlet, for a computed route.** Route the flood hydrograph
`I = convAt p u` through a pond whose `ψ` never falls on `[lo, hi]`; if the unit hydrograph starts
at 0 and the route is long enough for the flood hydrograph to end, then

  (runoff depth) × (unit hydrograph volume) − (outflow volume) − (storage gained)

is at most `Δt Σ ρ_j` in size, where `ρ_j` are the residual bounds the solver reports. -/
theorem route_mass_balance {V Q : ℝ → ℝ} {Δt lo hi ε : ℝ} {n N : ℕ} {p u : List ℝ} {h₀ : ℝ}
    {ss : List (StepResult ℝ)} (hΔt : 0 < Δt) (hψ : MonotoneOn (psi V Q Δt) (Set.Icc lo hi))
    (hr : route V Q Δt lo hi ε n (convAt p u) h₀ N = .ok ss)
    (hN : p.length + u.length ≤ N + 1) (hu0 : u.getD 0 0 = 0) :
    |p.sum * (Δt * u.sum) -
        ∑ j ∈ range N, Δt / 2 * (Q (levels h₀ ss j) + Q (levels h₀ ss (j + 1))) -
        (V (levels h₀ ss N) - V h₀)| ≤ Δt * ∑ j ∈ range N, resids ss j := by
  obtain ⟨-, hok⟩ := route_ok hψ hr
  have := approx_mass_balance hΔt (convAt p u) (levels h₀ ss) (resids ss) N
    (fun j hj => (hok j hj).2)
  rwa [inflow_volume hN hu0, show levels h₀ ss 0 = h₀ by simp [levels]] at this

/-- The runoff depth (in) of the whole storm by the chosen method: Module 1's `Q(P)` with the
composite CN, or `Σ wₖ Q(P, CNₖ)` over the subareas, at the storm depth `P` (last row). -/
noncomputable def runoffDepth : Method → Watershed ℝ → List ℝ → ℝ
  | .composite, ws, ps => Q (ps.getLastD 0) ws.lam (S (compositeCN ws.areas))
  | .subarea, ws, ps => qSub ws.lam ws.areas (ps.getLastD 0)

/-- **The step runoffs are never negative** (either method), for a valid CN mix and a rainfall
table that passed the check. -/
theorem excessOf_nonneg {m : Method} {ws : Watershed ℝ} {ps : List ℝ} (hmix : ValidMix ws.areas)
    (hps : checkRain ps = .ok ()) : ∀ x ∈ excessOf m ws.lam ws.areas ps, 0 ≤ x := by
  obtain ⟨-, -, -, -, hP⟩ := checkRain_ok hps
  cases m with
  | composite =>
    exact incComposite_nonneg (compositeCN_mem hmix).1 (compositeCN_mem hmix).2 hP
  | subarea =>
    exact incSubarea_nonneg hmix.w_nonneg (fun a ha => hmix.cn_mem a ha) hP

/-- **The step runoffs add up to the storm's runoff depth** (either method), when the rainfall
table starts at 0, `λ ≥ 0` and the CN mix is valid. -/
theorem sum_excessOf {m : Method} {ws : Watershed ℝ} {ps : List ℝ} (hmix : ValidMix ws.areas)
    (hl : 0 ≤ ws.lam) (hp0 : ps.headD 0 = 0) :
    (excessOf m ws.lam ws.areas ps).sum = runoffDepth m ws ps := by
  rcases ps with _ | ⟨p₀, r⟩
  · have he : excessOf m ws.lam ws.areas [] = [] := by cases m <;> rfl
    rw [he, List.sum_nil]
    cases m with
    | composite =>
      exact (Q_eq_zero_of_le
        (mul_nonneg hl (S_nonneg (compositeCN_mem hmix).1 (compositeCN_mem hmix).2))).symm
    | subarea =>
      exact (qSub_eq_zero fun a ha =>
        mul_nonneg hl (S_nonneg (hmix.cn_mem a ha).1 (hmix.cn_mem a ha).2)).symm
  · simp only [List.headD_cons] at hp0
    subst hp0
    have hgl : (0 :: r).getLastD 0 = r.getLastD 0 := by
      cases r using List.reverseRecOn with
      | nil => rfl
      | append_singleton l a _ =>
        rw [← List.cons_append, List.getLastD_eq_getLast?, List.getLastD_eq_getLast?,
          List.getLast?_append, List.getLast?_append]
        simp
    cases m with
    | composite =>
      rw [excessOf, sum_incComposite, runoffDepth, hgl]
      exact mul_nonneg hl (S_nonneg (compositeCN_mem hmix).1 (compositeCN_mem hmix).2)
    | subarea =>
      rw [excessOf, sum_incSubarea, runoffDepth, hgl]
      exact fun a ha => mul_nonneg hl (S_nonneg (hmix.cn_mem a ha).1 (hmix.cn_mem a ha).2)

/-- A dimensionless table starting at `(0, 0)` gives a unit hydrograph that starts at 0. -/
theorem uhVal_zero {q : ℝ × ℝ} {r : List (ℝ × ℝ)} (hX : StrictX ((0, 0) :: q :: r))
    (Tp qp : ℝ) : uhVal ((0, 0) :: q :: r) Tp qp 0 = 0 := by
  have h : lookup ((0, 0) :: q :: r) (0 / Tp) = .ok 0 := by
    rw [zero_div, lookup_eq_ok_iff]
    exact ⟨le_rfl, seg_head hX⟩
  rw [uhVal_of_lookup h, mul_zero]

/-- **Flows are never negative, from rain to outlet.** For a successful chain run with a valid CN
mix, a dimensionless table with rising times and ratios in `[0, 1]`, `PRF ≥ 0`, `A ≥ 0`, a pond
whose `ψ` never falls and whose outflow is `≥ 0` on `[lo, hi]`, and a start in `[lo, hi]`: every
flood hydrograph ordinate (the pond inflow) is `≥ 0`, and every computed outflow is `≥ 0`. -/
theorem chain_flows_nonneg {m : Method} {ws : Watershed ℝ} {ps : List ℝ} {duh : List (ℝ × ℝ)}
    {nUH : ℕ} {dt : ℝ} {pond : PondSpec ℝ} {ε : ℝ} {passes N : ℕ} {r : ChainResult ℝ}
    (hrun : runChain m ws ps duh nUH dt pond ε passes N = .ok r) (hmix : ValidMix ws.areas)
    (hX : StrictX duh) (h01 : ∀ z ∈ duh, 0 ≤ z.2 ∧ z.2 ≤ 1) (hprf : 0 ≤ ws.prf)
    (hA : 0 ≤ ws.area) (hψ : MonotoneOn (psi pond.V pond.Q dt) (Set.Icc pond.lo pond.hi))
    (hQ : ∀ x ∈ Set.Icc pond.lo pond.hi, 0 ≤ pond.Q x) (h0 : pond.h0 ∈ Set.Icc pond.lo pond.hi) :
    (∀ j, 0 ≤ r.inflow j) ∧ ∀ j ≤ N, 0 ≤ pond.Q (r.level pond.h0 j) := by
  obtain ⟨hps, hex, hu, hr, -⟩ := runChain_ok hrun
  obtain ⟨hTp, -, -, -⟩ := uhOrdinates_ok hu
  have hqp : 0 ≤ qpOf ws.prf ws.area 1 (tpOf dt ws.Tc) :=
    div_nonneg (by simpa using mul_nonneg hprf hA) hTp.le
  have hun : ∀ x ∈ r.uh, 0 ≤ x := fun x hx => (uhOrdinates_mem hX h01 hqp hu x hx).1
  have hpn : ∀ x ∈ r.excess, 0 ≤ x := hex ▸ excessOf_nonneg hmix hps
  refine ⟨fun j => convAt_nonneg hpn hun j, fun j hj => hQ _ ?_⟩
  obtain ⟨-, hok⟩ := route_ok hψ hr
  cases j with
  | zero => simpa [ChainResult.level, levels] using h0
  | succ j => exact (hok j (by omega)).1

/-- **Mass balance from rain to outlet.** For a successful chain run with a valid CN mix, `λ ≥ 0`,
a rainfall table starting at 0, a dimensionless table starting at `(0, 0)` with rising times, a
pond whose `ψ` never falls on `[lo, hi]`, and a route long enough for the flood hydrograph to end
(`#rain − 1 + nUH ≤ N + 1`):

  `|D · Vu − (outflow volume) − (V(h_N) − V(h₀))| ≤ Δt Σ ρ_j`,

where `D` is the storm's runoff depth (Module 1's `Q(P)` for the composite CN, `Σ wₖ Q(P, CNₖ)`
for subareas), `Vu = Δt Σ u` is the volume of the computed unit hydrograph for one inch (Module 3's
`volume`), and `ρ_j` are the residuals the solver reports. Every inch of runoff that leaves the
watershed either leaves the pond or is still in it, up to numbers the run itself reports. -/
theorem rain_to_outlet {m : Method} {ws : Watershed ℝ} {ps : List ℝ} {q : ℝ × ℝ}
    {rows : List (ℝ × ℝ)} {nUH : ℕ} {dt : ℝ} {pond : PondSpec ℝ} {ε : ℝ} {passes N : ℕ}
    {r : ChainResult ℝ}
    (hrun : runChain m ws ps ((0, 0) :: q :: rows) nUH dt pond ε passes N = .ok r)
    (hmix : ValidMix ws.areas) (hl : 0 ≤ ws.lam) (hp0 : ps.headD 0 = 0)
    (hX : StrictX ((0, 0) :: q :: rows))
    (hψ : MonotoneOn (psi pond.V pond.Q dt) (Set.Icc pond.lo pond.hi))
    (hN : ps.length - 1 + nUH ≤ N + 1) :
    |runoffDepth m ws ps * UH.volume dt (fun j => r.uh.getD j 0) nUH -
        ∑ j ∈ range N, dt / 2 * (pond.Q (r.level pond.h0 j) + pond.Q (r.level pond.h0 (j + 1))) -
        (pond.V (r.level pond.h0 N) - pond.V pond.h0)| ≤
      dt * ∑ j ∈ range N, resids r.steps j := by
  obtain ⟨-, hex, hu, hr, -⟩ := runChain_ok hrun
  obtain ⟨-, hdt, -, -⟩ := uhOrdinates_ok hu
  obtain ⟨hlen, hget⟩ := uhOrdinates_getD hu
  have hu0 : r.uh.getD 0 0 = 0 := by
    rcases Nat.eq_zero_or_pos nUH with h | h
    · subst h; rw [List.length_eq_zero_iff.1 hlen]; rfl
    · rw [hget 0 h, Nat.cast_zero, zero_mul, uhVal_zero hX]
  have hplen : r.excess.length = ps.length - 1 := by
    rw [hex]; cases m <;> simp [excessOf, incComposite, incSubarea, length_diffs, cumComposite,
      cumSubarea]
  have hmb := route_mass_balance hdt hψ hr (by rw [hplen, hlen]; omega) hu0
  rw [hex, sum_excessOf hmix hl hp0] at hmb
  have hv : UH.volume dt (fun j => r.uh.getD j 0) nUH = dt * r.uh.sum := by
    rw [UH.volume, ← hlen, sum_range_getD]
  rw [hv]
  exact hmb

/-- **With a unit hydrograph that holds exactly one inch** over `A` mi², the runoff volume in the
mass balance is `645.33 · A · D` ft³/s·h. (The NRCS table read at a time step holds slightly more
or less than one inch; for Example 16-1 it holds 0.13 % more, `UnitHydro.ex161_volume`.) -/
theorem rain_to_outlet_one_inch {m : Method} {ws : Watershed ℝ} {ps : List ℝ} {q : ℝ × ℝ}
    {rows : List (ℝ × ℝ)} {nUH : ℕ} {dt : ℝ} {pond : PondSpec ℝ} {ε : ℝ} {passes N : ℕ}
    {r : ChainResult ℝ}
    (hrun : runChain m ws ps ((0, 0) :: q :: rows) nUH dt pond ε passes N = .ok r)
    (hmix : ValidMix ws.areas) (hl : 0 ≤ ws.lam) (hp0 : ps.headD 0 = 0)
    (hX : StrictX ((0, 0) :: q :: rows))
    (hψ : MonotoneOn (psi pond.V pond.Q dt) (Set.Icc pond.lo pond.hi))
    (hN : ps.length - 1 + nUH ≤ N + 1)
    (h1 : UH.HoldsOneInch dt ws.area (fun j => r.uh.getD j 0) nUH) :
    |UH.convFactor * ws.area * runoffDepth m ws ps -
        ∑ j ∈ range N, dt / 2 * (pond.Q (r.level pond.h0 j) + pond.Q (r.level pond.h0 (j + 1))) -
        (pond.V (r.level pond.h0 N) - pond.V pond.h0)| ≤
      dt * ∑ j ∈ range N, resids r.steps j := by
  have := rain_to_outlet hrun hmix hl hp0 hX hψ hN
  rw [UH.HoldsOneInch] at h1
  rwa [h1, mul_comm] at this

/-- **Peak outflow ≤ peak inflow for a chain run** (plus the largest residual): if `ψ`, `φ` and
the rating never fall on `[lo, hi]`, the start is in `[lo, hi]` with outflow at most `M + R`, the
flood hydrograph never exceeds `M` up to step `N` and every residual is at most `R`, then no
computed outflow exceeds `M + R`. -/
theorem chain_peak {m : Method} {ws : Watershed ℝ} {ps : List ℝ} {duh : List (ℝ × ℝ)}
    {nUH : ℕ} {dt : ℝ} {pond : PondSpec ℝ} {ε M R : ℝ} {passes N : ℕ} {r : ChainResult ℝ}
    (hrun : runChain m ws ps duh nUH dt pond ε passes N = .ok r)
    (hψ : MonotoneOn (psi pond.V pond.Q dt) (Set.Icc pond.lo pond.hi))
    (hφ : MonotoneOn (phi pond.V pond.Q dt) (Set.Icc pond.lo pond.hi))
    (hQ : MonotoneOn pond.Q (Set.Icc pond.lo pond.hi)) (hI : ∀ j ≤ N, r.inflow j ≤ M)
    (hR : ∀ j < N, resids r.steps j ≤ R) (h0 : pond.h0 ∈ Set.Icc pond.lo pond.hi)
    (hQ0 : pond.Q pond.h0 ≤ M + R) : ∀ j ≤ N, pond.Q (r.level pond.h0 j) ≤ M + R := by
  obtain ⟨-, -, -, hr, -⟩ := runChain_ok hrun
  exact route_peak hψ hφ hQ hr hI hR h0 hQ0

end Real

/-! ## Benchmarks (exact fractions, checked by the kernel) -/

section Benchmarks

/-- Example 16-1's exact step runoffs (Step 1, CN 85, λ = 0.2; 20 steps of 0.3 h). -/
def ex161Exc : List ℚ := incComposite (1 / 5) ex161Areas ex161P

/-- **NEH 630 Example 16-1, Table 16-4(d), from the chain.** The flood hydrograph the chain feeds
the pond (exact step runoffs of Step 1 convolved with the unit hydrograph of Step 3) is within
7.13 ft³/s of every one of the 46 printed ordinates (largest at 5.7 h: 7.12–7.13 ft³/s). The
chain's peak is 2,351.79–2,351.80 ft³/s at 6.3 h; the handbook prints 2,356 at 6.3 h. The
differences come from the two inputs, not the convolution: the handbook uses rounded step runoffs
(with the 2.54 misprint, `ex161_col3`) and a unit hydrograph read off a graph (`ex161_close`);
with the printed inputs the same convolution is within 1 ft³/s (`UH.example161_ordinates`). -/
theorem ex161_flood :
    (∀ n < 46, |convAt ex161Exc ex161UH n - (UH.floodList.getD n 0 : ℚ)| < 7.13) ∧
      7.12 < |convAt ex161Exc ex161UH 19 - (UH.floodList.getD 19 0 : ℚ)| ∧
      (∀ n < 46, convAt ex161Exc ex161UH n ≤ convAt ex161Exc ex161UH 21) ∧
      2351.79 < convAt ex161Exc ex161UH 21 ∧ convAt ex161Exc ex161UH 21 < 2351.8 ∧
      UH.floodList.getD 21 0 = 2356 := by
  have h : ((List.range 46).all fun n =>
      decide (|convAt ex161Exc ex161UH n - (UH.floodList.getD n 0 : ℚ)| < 7.13) &&
        decide (convAt ex161Exc ex161UH n ≤ convAt ex161Exc ex161UH 21)) = true := by
    decide +kernel
  rw [List.all_eq_true] at h
  refine ⟨fun n hn => ?_, ?_, fun n hn => ?_, ?_⟩
  · have := h n (List.mem_range.2 hn); simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  · decide +kernel
  · have := h n (List.mem_range.2 hn); simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  · decide +kernel

/-- NEH Example 17-1 as a level-form pond: the "level" is the outflow itself (`Q(h) = h`), and
storage is `Δt · (S₂/Δt)` from Table 17-5 (`Δt = 0.5` h, ft³/s·h). -/
def ex171Vs : List ℚ := ex171S.map (· / 2)

/-- Example 17-1 through the solver the chain uses (Stage A's `route`, 30 passes, bracket 0 to
10,000 ft³/s), from the inflow alone. -/
def ex171LRun : Except (ℕ × StepError ℚ) (List (StepResult ℚ)) :=
  route (tab ex171O ex171Vs) (tab ex171O ex171O) (1 / 2) 0 10000 0 30
    (fun j => ex171I.getD j 0) 0 18

/-- **Example 17-1 through the chain's solver**: the pond check passes (so `ψ`, `φ` and the rating
never fall, and outflow is `≥ 0`), and all 19 outflows are within 0.85 ft³/s of the printed
Table 17-7 (the same as Stage A's outflow-form run); peak 3,826.1–3,826.2 ft³/s at 3.0 h (printed
3,827). -/
theorem ex171_chain_solver :
    pondCheck ex171O ex171Vs ex171O (1 / 2) 0 10000 = true ∧
      (match ex171LRun with
        | .ok ss => decide (ss.length = 18 ∧
            ((List.range 19).all fun j =>
              decide (|tab ex171O ex171O (levels 0 ss j) - ex171Out.getD j 0| < 85 / 100) &&
              decide (tab ex171O ex171O (levels 0 ss j) ≤ tab ex171O ex171O (levels 0 ss 6))) ∧
            3826.1 < tab ex171O ex171O (levels 0 ss 6) ∧
            tab ex171O ex171O (levels 0 ss 6) < 3826.2)
        | .error _ => false) = true := by
  decide +kernel

/-- **The pond check passes for Example 17-2's reservoir** at both of the handbook's time steps
(0.5 and 0.1 day, storage in ft³/s-days), so the peak bound and the mass balance apply to Stage A's
level-form benchmark run of Example 17-2 (`Benchmark.ex172_bench_H`), whose `ex172V`, `ex172Q` are
these tables. -/
theorem ex172_pondCheck :
    pondCheck ex172E ex172St ex172O (1 / 2) 580 595 = true ∧
      pondCheck ex172E ex172St ex172O (1 / 10) 580 595 = true ∧
      ex172V = tab ex172E ex172St ∧ ex172Q = tab ex172E ex172O := by
  refine ⟨by decide +kernel, by decide +kernel, rfl, rfl⟩

/-! ### End to end: Example 16-1's storm through Example 17-2's reservoir -/

/-- Example 16-1's watershed: CN 85, λ = 0.2, 4.6 mi², `Tc` = 2.3 h, PRF 484. -/
def ex161WS : Watershed ℚ := ⟨ex161Areas, 1 / 5, 46 / 10, 23 / 10, 484⟩

/-- Example 17-2's storage column in ft³/s·h (24 × ft³/s-days). -/
def ex172Vh : List ℚ := ex172St.map (24 * ·)

/-- Example 17-2's reservoir (Table 17-11), storage in ft³/s·h, bracket 580–595 ft, empty at the
start (580 ft). -/
def e2ePond : PondSpec ℚ := ⟨tab ex172E ex172Vh, tab ex172E ex172O, 580, 595, 580⟩

/-- **The end-to-end run**: Example 16-1's rainfall table (5.00 in in 6 h), composite CN, NRCS
unit hydrograph at `Δt = 0.3` h (27 ordinates), routed through Example 17-2's reservoir for 46
steps (13.8 h, until the flood hydrograph has ended), 30 bisection passes. -/
def e2eRun : Except (ChainError ℚ) (ChainResult ℚ) :=
  runChain .composite ex161WS ex161P nehDUH 27 (3 / 10) e2ePond 0 30 46

/-- The pond check for the end-to-end run: `Δt = 0.3` h is far inside the time-step condition
(the largest `Δt ΔQ / (2 ΔV)` over the segments is 0.014, against 1). -/
theorem e2e_pondCheck : pondCheck ex172E ex172Vh ex172O (3 / 10) 580 595 = true := by
  decide +kernel

/-- What the end-to-end run is checked against: every number below is computed by the kernel from
the run's own output. -/
def e2eCheck : Bool :=
  match e2eRun with
  | .ok r =>
    let qs := (List.range 47).map fun j => e2ePond.Q (r.level 580 j)
    let ins := (List.range 47).map r.inflow
    let inV := ∑ j ∈ range 46, (3 / 10 : ℚ) / 2 * (r.inflow j + r.inflow (j + 1))
    let outV := ∑ j ∈ range 46,
      (3 / 10 : ℚ) / 2 * (e2ePond.Q (r.level 580 j) + e2ePond.Q (r.level 580 (j + 1)))
    let dS := e2ePond.V (r.level 580 46) - e2ePond.V 580
    let res := ∑ j ∈ range 46, resids r.steps j
    decide (r.guard = .ok 5 (25 / 3)) && decide (r.excess = ex161Exc) &&
      decide (r.uh = ex161UH) && decide (r.steps.length = 46) &&
      ins.all (fun x => decide (0 ≤ x ∧ x ≤ r.inflow 21)) &&
      decide (2351.79 < r.inflow 21 ∧ r.inflow 21 < 2351.8) &&
      qs.all (fun x => decide (0 ≤ x ∧ x ≤ e2ePond.Q (r.level 580 32))) &&
      decide (140.49 < e2ePond.Q (r.level 580 32) ∧ e2ePond.Q (r.level 580 32) < 140.5) &&
      decide (586.5 < r.level 580 32 ∧ r.level 580 32 < 586.51) &&
      decide (10011 < inV ∧ inV < 10011.01) &&
      decide (1232.4 < outV ∧ outV < 1232.41 ∧ 8778.6 < dS ∧ dS < 8778.61) &&
      decide (|inV - outV - dS| ≤ 3 / 10 * res ∧ 3 / 10 * res < 0.0011) &&
      (List.range 46).all (fun j => decide (resids r.steps j < 1 / 10000))
  | .error _ => false

/-- **End to end, rain to outlet, checked.** The run succeeds; the guard says `ok` (5.00 in ≤
10/1.2 = 8.33 in); the step runoffs and unit hydrograph are those of Steps 1 and 3; the inflow
(flood hydrograph) is never negative and peaks at step 21 (6.3 h) at 2,351.8 ft³/s; the outflow is
never negative and peaks at step 32 (9.6 h) at 140.49–140.50 ft³/s, with the water at
586.50–586.51 ft; the inflow volume is 10,011.00 ft³/s·h (= runoff depth × unit hydrograph
volume), the outflow volume 1,232.40, and the water left in the reservoir 8,778.60; the mass
balance closes to within `Δt Σ ρ < 0.0011` ft³/s·h; every residual is below 0.0001 ft³/s.

This reservoir is large for this watershed (its outflow peak is 6 % of the inflow peak), so the
run tests the chain's arithmetic and its guarantees, not a design. No handbook example routes a
rainfall-generated hydrograph through a pond, so there is no printed answer to compare with. -/
theorem e2e_check : e2eCheck = true := by
  decide +kernel

/-- **The peak bound applied to the end-to-end run**, as a theorem rather than a check: from the
pond check and the run's own inflow and residuals, no computed outflow exceeds the inflow peak
2,351.8 ft³/s plus 0.0001 ft³/s (`route_peak`). -/
theorem e2e_peak {r : ChainResult ℚ} (hr : e2eRun = .ok r) :
    ∀ j ≤ 46, e2ePond.Q (r.level 580 j) ≤ 2351.8 + 1 / 10000 := by
  obtain ⟨-, -, -, hroute, -⟩ := runChain_ok hr
  obtain ⟨-, hψ, hφ, hQ, -⟩ := pondCheck_sound e2e_pondCheck
  have hc := e2e_check
  rw [e2eCheck, hr] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map,
    List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hin⟩, hpk⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hres⟩ := hc
  refine route_peak hψ hφ hQ hroute (fun j hj => ?_) (fun j hj => (hres j hj).le) ⟨le_rfl, by norm_num⟩
    (by simp only [e2ePond]; decide +kernel)
  have := (hin j (by omega)).2
  simp only [ChainResult.inflow] at this hpk ⊢
  linarith [hpk.2]

end Benchmarks

end Chain
