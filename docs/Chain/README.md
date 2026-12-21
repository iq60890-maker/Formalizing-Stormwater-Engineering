# Rain to pond, step by step (Stage B) in plain English

Author: Eswar Chandra Pudur Vrushailapathi.

Lean folder: `StormwaterLean/Chain/`.

Stage B joins the modules into one chain: a cumulative rainfall table goes in, runoff is computed
in each time step (Module 1), turned into a flood hydrograph with the unit hydrograph (Module 3),
and routed through the pond (Stage A, Modules 4–6). Each link is written once for any number type,
proved over the real numbers, and run over exact fractions against a published example.

| File | Step | Content |
|---|---|---|
| `RunoffTable.lean` | 1 | Runoff in each time step from a cumulative rainfall table, by composite CN and by separate subareas; NEH 630 Example 16-1, Table 16-3 reproduced |
| `Guard.lean` | 2 | The storm-depth guard `P ≤ 10/(1 + λ)`: `ok` guarantees the composite CN never gives more runoff than separate subareas at any time step, for any CN mix; `exceeds` means some CN mix reverses this |
| `UnitHydro.lean` | 3 | The unit hydrograph at the routing time step, read from the NRCS dimensionless unit hydrograph (Table 16-2) by straight lines between its rows; NEH 630 Example 16-1, Table 16-4(a) reproduced |
| `Route.lean` | 4 | The whole chain in one run: step runoffs convolved with the unit hydrograph and routed through the pond with Stage A's solver; flows never negative, mass balance from rain to outlet, peak outflow ≤ peak inflow under a checkable time-step condition; NEH 630 Example 16-1 Table 16-4(d), Examples 17-1 and 17-2, and an end-to-end run |
| `FloatRun.lean`, `FloatModel.lean` | 5 | The same chain run in computer (Float) arithmetic; proved bounds on what rounding can do at every stage (runoff, unit hydrograph, flood hydrograph, pond), and a check that every measured Float error lies inside them (`tests/ChainFloatCheck.lean`) |
| (docs) | 6 | This overview: why the chain is useful, the whole-chain pictures, every benchmark in one table, the assumptions each guarantee needs, and the limits |
| (dashboard) | – | One page with the end-to-end run's inputs and results, drawn from the Lean Float run: [`docs/dashboard/`](../dashboard/README.md) |

Source: USDA-NRCS, National Engineering Handbook Part 630, Chapter 16, Hydrographs (March 2007),
Example 16-1, Tables 16-2, 16-3 and 16-4; Chapter 10 for the runoff equation; Chapter 17, Flood
Routing (Amend. 69, April 2014), eq. 17-2, eq. 17-3, Examples 17-1 and 17-2.

No machine learning is used anywhere: every result is a proof checked by Lean.

## Stage B in one page

### What the chain does

One run takes a storm (a cumulative rainfall table), a watershed (land covers with their curve
numbers, area, time of concentration) and a pond (storage and outflow against water level), and
returns the pond's inflow and outflow hydrographs, the water level at every time step, the peak
outflow and peak level, and a flag saying whether the storm is inside the composite-CN bound
`P ≤ 10/(1 + λ)`. It is the TR-55/TR-20 calculation a designer does for a detention pond, done the
NEH 630 way: runoff from the curve number equation applied to the cumulative rainfall, the NRCS
unit hydrograph, the "strip of paper" convolution, and storage-indication routing (eq. 17-3).
If any input is unusable the run stops and names the first stage that refused and why; it never
returns a made-up number.

![What one run computes](figures/chain_flowchart.png)

### Why this is useful (in plain words)

* **Design software is trusted because it is tested on examples. This chain also comes with
  proofs that hold for every input**, not only for the examples tried: flows are never negative
  anywhere from rain to outlet; every inch of runoff either leaves the pond or is still in it;
  and the pond never makes the peak bigger than the inflow peak, provided a time-step condition
  holds that the software checks before it routes. A reviewer does not have to trust the code for
  these; Lean has checked them.
* **The proofs found things the examples alone did not.** The peak result needs the condition
  `Δt ≤ 2ΔV/ΔQ` on every segment of the pond tables, and Lean has a counterexample showing that
  without it the method itself (not a bug) can return an outflow peak above the inflow peak. The
  condition is a stricter, slope form of the handbook's warning `Δt ≤ 2S/O` (p. 17-11). Rebuilding NEH 630
  Table 16-3 exactly from its rainfall column showed that the printed 2.54 in at 4.8 h should be
  2.53 in.
* **It tells the designer which way the composite-CN shortcut errs.** Below `10/(1 + λ)` inches
  (8.33 in at λ = 0.2) one area-weighted CN can never give more runoff volume than working out each
  land cover separately, whatever the mix; above it, some mix reverses. The guard reports this on
  every storm.
* **Computer rounding cannot change the answer in any way that matters.** The same code runs in
  the computer's double-precision numbers, and the effect of rounding at every stage is bounded by
  a proved formula. On the end-to-end run the measured rounding effect on outflow is 4 × 10⁻¹⁵ cfs.
* **It is the base for the paper and the website.** Each guarantee is one statement, explained
  below and drawn in the pictures, and each number in the benchmarks can be re-run.

What it does **not** do: make the NRCS method more accurate. The proofs show the software computes
the published method correctly and behaves sensibly for every input; whether the method predicts
a real flood (λ = 0.2, the unit hydrograph shape, the curve numbers themselves) is a separate,
empirical question that no proof answers.

### Pictures of the whole chain (one picture each, black and white)

| Picture | What it shows |
|---|---|
| [`chain_flowchart.png`](figures/chain_flowchart.png) | What one run computes, input to output, with the formula at each step and the checks that can stop the run |
| [`chain_network_guarantees.png`](figures/chain_network_guarantees.png) | The proved properties of the whole chain and how they build on each other: flows never negative, mass balance rain to outlet, peak outflow ≤ peak inflow, the guard |
| [`chain_network_reuse.png`](figures/chain_network_reuse.png) | Which results of Module 1 (curve number), Module 3 (unit hydrograph) and Module 6 / Stage A (tables and pond routing) the chain is built on. The chain's formulas are those modules' formulas, proved equal, not copies |
| [`chain_network_rounding.png`](figures/chain_network_rounding.png) | What rounding can do at each stage, and how the bounds pass from runoff to unit hydrograph to flood hydrograph to pond |
| [`chain_network_benchmarks.png`](figures/chain_network_benchmarks.png) | Each published example, the result, and the formula or theorem it checks |
| [`chain_network_assumptions.png`](figures/chain_network_assumptions.png) | Which assumption each guarantee needs, and which check supplies it |

In the four networks an arrow A → B means that the Lean proof of B uses A; the arrows are read
from the compiled code (`build/decls.json`), not drawn by hand. The assumptions picture is read
from the theorem statements. Boxes show formulas, not Lean names. All six are redrawn by
`scripts/check.sh` (`scripts/plots/chain.py`). The full generated network, with every declaration
and Lean name, is [`network.md`](network.md).

![Guarantees of the whole chain](figures/chain_network_guarantees.png)

### Benchmarks (all of Stage B in one table)

Exact fractions, every number checked by Lean's kernel, unless the row says Float.

| Link | Published example | Result |
|---|---|---|
| Runoff per time step | NEH 630 Ex 16-1, Table 16-3 (CN 85, 5.00 in, 21 rows) | 20 of 21 accumulated-runoff rows match to 0.01 in; at 4.8 h the exact value is 2.5294 in, printed 2.54. Step runoffs add up to `Q(5.00) = 3.3681` in (printed 3.37) |
| Guard | Ex 16-1; Heavenly Acres (TR-55 Ex 2-2) at the 100- and 1000-yr depths | 5.00 in and 7.49 in: `ok`, and composite ≤ subareas at every row. 9.62 in: `exceeds`, and the order really reverses in rows 18–20 (composite 6.5593 in vs subareas 6.5420 in at the end) |
| Unit hydrograph | Ex 16-1, Table 16-4(a) (27 ordinates) | Within 4.9 ft³/s (0.34 % of peak) from `A`, `Tc` and `ΔD` alone; volume 0.13 % above one inch (the table itself holds 1.33595 instead of 4/3) |
| Flood hydrograph | Ex 16-1, Table 16-4(d) (46 ordinates) | Within 7.13 ft³/s; peak 2,351.8 ft³/s against 2,356 printed, both at 6.3 h |
| Pond routing | NEH 630 Ex 17-1 (Table 17-7) and Ex 17-2 (Table 17-12) | Ex 17-1 through the chain's solver: 19 outflows within 0.85 ft³/s. Ex 17-2 (Stage A): within 0.51 ft³/s, and the reservoir passes the pond check |
| Rain to outlet | Ex 16-1 storm through Ex 17-2 reservoir, Δt = 0.3 h | No printed answer exists. Checked against the theorems: outflow never negative; peak 140.5 ft³/s at 9.6 h, below the inflow peak as `chain_peak` requires; 10,011.00 ft³/s·h in = 1,232.40 out + 8,778.60 stored, closing within 0.0011 ft³/s·h |
| Float (computer numbers) | All of the above runs | Every measured Float error inside its proved bound; end to end: outflow 4.3 × 10⁻¹⁵ ft³/s measured, bound 1.4 × 10⁻² ft³/s (of which rounding 2.9 × 10⁻⁸; the rest is the bisection's own tolerance) |

![Benchmarks](figures/chain_network_benchmarks.png)

### Assumptions

Every guarantee is a statement "if these hold, then …". These are the "if"s, in one place.

| Assumption | Needed by | Supplied by |
|---|---|---|
| The rainfall table never falls and starts at 0 (or before any runoff) | step runoffs ≥ 0, they add up to the storm runoff, the guard result, mass balance | the rainfall table check; a run with a bad table stops |
| A valid CN mix: area fractions ≥ 0 adding to 1, every CN in (0, 100] | runoff ≥ 0, the guard result, mass balance | the user's input (`ValidMix`) |
| `λ ≥ 0`; the guard result also needs `λ < 1` | the guard result, mass balance | the user's input |
| The storm depth `P ≤ 10/(1 + λ)` | composite ≤ subareas (volume) | the guard, which checks it exactly |
| The dimensionless table: times rising from (0, 0), ratios in [0, 1]; `A ≥ 0`, `PRF ≥ 0` | unit hydrograph in `[0, qp]`, flows ≥ 0, mass balance | the check of NEH Table 16-2 (51 rows); a run with a bad table stops |
| `ψ = V/Δt + Q/2` never falls with level | the pond step has a solution, flows ≥ 0, mass balance | the pond check (table ponds); Stage A's theorem for a pond built from Module 4 storage and a Module 5 riser |
| `φ = V/Δt − Q/2` never falls, that is `Δt ≤ 2ΔV/ΔQ` on every table segment | peak outflow ≤ peak inflow | the pond check |
| Outflow `Q(h) ≥ 0` and never falling | flows ≥ 0; peak; rounding bound | the pond check |
| The route runs until the flood hydrograph has ended (`#rain − 1 + nUH ≤ N + 1`) | mass balance as stated | the user's choice of `N` |
| The rounding model `fl(x) = x(1 + δ)`, `|δ| ≤ 2⁻⁵³` (IEEE double, no overflow) | the rounding bounds | **not proved**: an assumption about the hardware; the Float test runs agree with it |

Model assumptions that come with the NRCS method itself and are not proved here: the curve number
runoff equation (Module 1 derives it from its proportionality hypothesis; λ = 0.2 is an empirical
fit), a linear watershed (unit hydrograph and superposition), the NRCS dimensionless curve with
PRF 484, and a level pool (storage and outflow depend on the water level only).

![Assumptions](figures/chain_network_assumptions.png)

### Limits stated honestly

* **The guard is about runoff volume, not peak flow.** It compares cumulative runoff depths. An
  order between two running totals does not carry over to the peaks after convolution with a unit
  hydrograph, so the chain routes both runoff columns (composite and subareas) and reports both
  peaks rather than claiming an order between them.
* **`exceeds` means some CN mix reverses the order, not this one.** For a given mix the reversal
  starts at its own crossover depth, which can be higher (Heavenly Acres: 8.72 in). A
  mix-specific check is possible (Module 1's `composite_CN_le_of_cond`) and is not wired in.
* **No NEH example chains rain to a pond.** The end-to-end run has no printed answer. It pairs two
  published examples and is checked against the proved properties; the reservoir is large for
  this watershed (outflow peak 6 % of inflow peak), so it tests the chain, not a design.
* **The halves are benchmarked separately** (Ex 16-1 for rain to hydrograph, Ex 17-1 and 17-2 for
  routing). The benchmarks reproduce handbook arithmetic; none compares with measured flows.
* **Mass balance and the peak hold up to residuals the run itself reports** (the bisection's
  stopping tolerance). They are small here (below 0.0011 ft³/s·h and 0.0001 ft³/s) and shrink with
  more halvings, but they are not zero.
* **The peak theorem needs the time-step condition**, and the counterexample shows the condition
  cannot be dropped.
* **Scope.** One watershed, one pond. The routing step equals the unit duration `ΔD`; rainfall is a
  table; `Tc` is an input (Module 2 computes it but is not chained); only the standard PRF 484
  curve is checked (others need their own table, e.g. Delmarva); the unit hydrograph is not
  rescaled to hold exactly one inch (the mass balance uses its true volume). Not included: channel
  routing between subareas (Module 6's Muskingum–Cunge is not chained), baseflow, tailwater, and
  exfiltration outlets.
* **Rounding.** The rounding model is assumed, not proved, and the Float tests are measurements.

### What is new and what is not

Known, and reproduced here: the NEH 630 procedure itself, Examples 16-1, 17-1 and 17-2, and
Module 1's runoff equation. From earlier modules of this project: the composite-CN storm bound
`P ≤ 10/(1 + λ)` (Module 1, Step 7b; preliminary literature search found no prior statement) and
Stage A's verified pond solver. New in Stage B: joining them into one run with proved guarantees
from rain to outlet, the exact guard, the time-step condition for the peak with its
counterexample, and the proved rounding bounds for the whole chain. We have not searched the
literature for the time-step condition or the 2.54 misprint; treat both as unchecked for novelty.

## Symbols

| Symbol | Meaning | Lean name |
|---|---|---|
| `P₀, P₁, …, Pₙ` | cumulative rainfall at the end of each time step (the mass curve), in | `ps` |
| `ΔPᵢ = Pᵢ₊₁ − Pᵢ` | rain that fell during step `i + 1` | `(diffs ps)[i]` |
| `λ` | initial abstraction ratio (0.2 in TR-55) | `lam` |
| `S = 1000/CN − 10` | potential maximum retention, in | `sOf CN` (= Module 1's `S`) |
| `Q(P)` | TR-55 runoff for cumulative rainfall `P` | `qOf P lam S` (= Module 1's `Q`) |
| `wₖ, CNₖ` | area fraction and curve number of subarea `k` | `areas : List (w, CN)` |
| `CN_c = Σ wₖ CNₖ` | area-weighted (composite) curve number | `compositeCN areas` |
| `Q_sub(P) = Σ wₖ Q(P, CNₖ)` | runoff computed for each subarea, then area-weighted | `qSub lam areas P` |
| `ΔQᵢ` | runoff produced in step `i + 1` | `incComposite`, `incSubarea` |

## Step 1: runoff in each time step from a rainfall table (`RunoffTable.lean`)

Design software receives a storm as a table of cumulative rainfall at equal time steps. The NRCS
method applies the runoff equation to the cumulative rainfall and takes differences,
`ΔQᵢ = Q(Pᵢ₊₁) − Q(Pᵢ)`; it never applies the equation to each step's own rain (Module 1,
`sum_Q_incP_le`, shows that would underestimate runoff). This step computes those increments two
ways, with one composite CN and with each subarea separately, because Step 2 will compare them.

The same code runs over exact fractions and over real numbers. Over fractions it produces the
table below with no rounding at all; `qOf_cast` proves each of those fractions is exactly the value
of Module 1's runoff equation, so the theorems proved over the real numbers apply to it.

| Theorem | Statement | Plain English |
|---|---|---|
| `qOf` (def) | `Q = (P − λS)²/(P − λS + S)` if `P > λS`, else `0` | The TR-55 runoff equation, written so a computer can run it exactly |
| `sOf` (def) | `S = 1000/CN − 10` | Retention from curve number (inches) |
| `compositeCN` (def) | `CN_c = Σ wₖ CNₖ` | The usual area-weighted curve number |
| `qSub` (def) | `Q_sub(P) = Σ wₖ Q(P, S(CNₖ))` | Runoff worked out for each land cover separately, then area-weighted |
| `diffs` (def) | `[x₁ − x₀, …, xₙ − xₙ₋₁]` | Turn a running total into amounts per step |
| `incComposite`, `incSubarea` (defs) | `ΔQᵢ = Q(Pᵢ₊₁) − Q(Pᵢ)` | Runoff produced in each time step: Table 16-3 column 4 |
| `RainError`, `checkRain` (defs) | empty / negative start / falls at row `i` | A rainfall table is refused, with the reason and the first bad row, instead of giving a number |
| `length_diffs` | `n + 1` rows give `n` steps | One increment per time step |
| `sum_diffs` | `Σ (xᵢ₊₁ − xᵢ) = xₙ − x₀` | The amounts per step always add back up to the change over the whole storm |
| `getD_diffs` | step `i` is row `i + 1` minus row `i` | What each entry of the increment column means |
| `diffs_map` | converting the numbers commutes with taking differences | Lets results move between fractions and real numbers |
| `diffs_nonneg_of` | a table that never falls has no negative differences | A rising running total never has a negative step |
| `qOf_real`, `sOf_real` | over ℝ, `qOf = Q` and `sOf = S` of Module 1 | The computable formula **is** Module 1's formula, not a copy of it |
| `qOf_cast`, `sOf_cast` | the exact fraction value equals Module 1's real value | Computing with fractions introduces no error at all |
| `compositeCN_cast`, `qSub_cast` | the same for the composite CN and subarea runoff | |
| `incComposite_cast`, `incSubarea_cast` | the whole increment column over fractions equals the real one | Every number in the computed table is a value of the proven formula |
| `incComposite_eq_incQ` | step `i` of the composite column is Module 1's `incQ` for `S(CN_c)` | Links this step to Module 1's time-series results (Step 6 of Module 1) |
| `incComposite_nonneg` | rising rainfall table, `0 < CN_c ≤ 100` ⇒ every `ΔQᵢ ≥ 0` | **No negative runoff in any time step** with a composite CN |
| `sum_incComposite` | table starting at `P₀ ≤ λS` (e.g. `P₀ = 0`) ⇒ `Σ ΔQᵢ = Q(Pₙ)` | **The step runoffs add up to the TR-55 runoff for the total storm depth**: nothing is lost or created by splitting the storm into steps |
| `incComposite_le_rain` | `ΔQᵢ ≤ ΔPᵢ` at every step | No time step yields more runoff than the rain that fell in it |
| `qSub_nonneg` | weights `≥ 0`, valid CNs ⇒ `Q_sub ≥ 0` | Subarea runoff is never negative |
| `qSub_mono` | `P ≤ P'` ⇒ `Q_sub(P) ≤ Q_sub(P')` | More rain never means less subarea runoff |
| `incSubarea_nonneg` | rising table ⇒ every subarea `ΔQᵢ ≥ 0` | **No negative runoff in any time step** with separate subareas |
| `qSub_eq_zero` | `P` below every subarea's `λS` ⇒ `Q_sub = 0` | No runoff before the initial abstraction is met everywhere |
| `sum_incSubarea` | table starting before any runoff ⇒ `Σ ΔQᵢ = Σ wₖ Q(Pₙ, CNₖ)` | **The subarea step runoffs add up to the area-weighted storm runoff** |
| `incSubarea_eq` | step `i` = `Σ wₖ · incQ(P, S(CNₖ), i)` | Each step's subarea runoff is the area-weighted sum of the subareas' own increments (Module 1's `incQ`) |
| `incSubarea_single` | one subarea ⇒ both methods give the same column | With one land cover there is nothing to average, so the two methods agree |
| `checkRain_ok` | a passed check ⇒ non-empty, starts `≥ 0`, never falls | What the table check guarantees: exactly what the theorems above assume |

### Check: NEH 630 Example 16-1, Table 16-3

Example 16-1 has one land cover, CN 85, λ = 0.2, and a 5.00-in storm tabulated every 0.3 h for
6 h (21 rows). Module 3 (`UnitHydrograph/Example.lean`) already checked the printed accumulated
runoff row by row. Here the whole table is produced by the code that the chain will run, from the
rainfall column alone, in exact fractions, and checked by the Lean kernel.

| Theorem | Result |
|---|---|
| `ex161_rain_ok` | The printed rainfall column passes the table check |
| `ex161_S` | CN 85 gives `S = 30/17 = 1.7647` in and `Iₐ = 6/17 = 0.3529` in |
| `ex161_col3` | The exact accumulated runoff, rounded to 0.01 in, matches **20 of the 21** printed rows. At 4.8 h (rainfall 4.08 in) the exact runoff is 2.5294 in, which rounds to 2.53; the handbook prints 2.54. It is not a borderline rounding case (the value lies between 2.529 and 2.530) |
| `ex161_col4` | The printed incremental runoff is exactly the difference of neighbouring printed (rounded) cumulative values, in all 20 steps. That is how the handbook builds column 4. With the corrected 2.53, the two steps around 4.8 h become 0.41 and 0.32 instead of 0.42 and 0.31; the total does not change |
| `ex161_exact` | The exact (unrounded) step runoffs are all `≥ 0`, add up to `Q(5.00) = 3.3681` in (printed 3.37), and differ from the printed column by less than 0.012 in at every step. The largest difference is at 4.8 h (exact 0.4082 against printed 0.42), caused by the 2.54 misprint |
| `ex161_round_each` | Rounding each exact step runoff on its own differs from the printed column 4 at 7 of the 20 steps, by 0.01 in each time (see the note below) |
| `ex161_is_module1` | Each exact step runoff of the example, read as a real number, is Module 1's `incQ` for CN 85 and λ = 0.2 |

A note on rounding: rounding each exact step runoff on its own does not reproduce the printed
column 4 (it differs by 0.01 in at 7 of 20 steps, `ex161_round_each`). The handbook takes differences of the rounded
running totals, so its column 4 always adds up to its column 3. Software that wants to match the
handbook digit for digit must do the same; software that wants the exact values should not round
until the end.

Limits stated honestly: this step is about runoff **volume** per time step. It says nothing yet
about peak flow, which needs the unit hydrograph (Step 3).

## Step 2: the storm-depth guard `P ≤ 10/(1 + λ)` (`Guard.lean`)

Module 1 (Step 7b) proved that the composite CN never gives more runoff than computing each
subarea separately, for every CN mix, exactly when the storm depth satisfies `P ≤ 10/(1 + λ)`
inches (8.33 in at λ = 0.2, 9.52 in at λ = 0.05). This step turns that result into a check that
design software runs on every storm: it reads the storm depth (the last row of the cumulative
rainfall table), compares it with the bound and returns `ok` or `exceeds`, with both numbers.

The comparison is done as `P (1 + λ) ≤ 10`, without division, which is exactly the condition
of Module 1's theorem. The guard runs over exact fractions, real numbers and floating point.

| Theorem | Statement | Plain English |
|---|---|---|
| `Guard` (type) | `ok P bound` or `exceeds P bound` | The answer of the check, always carrying the storm depth and the bound |
| `guard` (def) | `ok` if `P (1 + λ) ≤ 10`, else `exceeds`; `P` = last row | **The storm-depth guard** |
| `RunoffReport`, `runoffReport` (defs) | guard + step runoffs by both methods | What the chain will pass on: the flag, and both runoff columns so both can be routed and both peaks reported |
| `guard_values` | the result always carries `P` = last row and `10/(1 + λ)` | The guard reports the numbers it compared |
| `guard_isOk_iff` | `ok` ⇔ `P (1 + λ) ≤ 10` | What `ok` means, in any number system |
| `guard_isOk_iff_le` | for `λ ≥ 0`: `ok` ⇔ `P ≤ 10/(1 + λ)` | The same in the familiar form |
| `le_getLastD_of_chain`, `head_le_of_chain` | in a rising table every row lies between the first and the last | Every intermediate rainfall depth is at most the storm total |
| `rows_mem_of_checkRain` | a checked table has `0 ≤ Pᵢ ≤ P` at every row | So if the storm total passes the guard, every row does |
| `sum_take_diffs` | the first `i` step changes add up to row `i` minus row `0` | Running totals of the step runoffs are the cumulative runoff |
| `ValidMix` (def; parts `w_nonneg`, `w_sum`, `cn_mem`) | area fractions `≥ 0` adding to 1, every CN in `(0, 100]` | What a real watershed's CN mix looks like |
| `compositeCN_mem` | a valid mix has `0 < CN_c ≤ 100` | The area-weighted CN is itself a valid curve number |
| `composite_le_qSub` | `0 ≤ P ≤ 10/(1 + λ)` ⇒ `Q(P, CN_c) ≤ Σ wₖ Q(P, CNₖ)` | Module 1's result, restated for a list of subareas as the software stores them |
| `guard_ok_cum` | `ok` ⇒ at every row `i`, `Q(Pᵢ, CN_c) ≤ Σ wₖ Q(Pᵢ, CNₖ)`, for every valid mix | **If the guard says ok, the composite CN cannot give more cumulative runoff than separate subareas at any time during the storm, whatever the land covers** |
| `guard_ok_running` | `ok`, table starting at 0 ⇒ `Σⱼ<ᵢ ΔQᶜⱼ ≤ Σⱼ<ᵢ ΔQˢⱼ` for every `i` | The same for the running totals of the step runoffs that go into the unit hydrograph |
| `getD_length_sub_one` | row `n − 1` is the last row | Bookkeeping |
| `guard_exceeds_sharp` | `exceeds` ⇒ there are `CN₁ < CN₂ ≤ 100` such that a watershed of two equal halves gets **more** runoff from the composite CN at the last row | **If the guard says exceeds, the warning is not a false alarm in general: some real CN mix does get more runoff from the composite CN in this storm.** The bound cannot be raised |
| `guard_ok_iff` | `ok` ⇔ the order holds for every valid mix at every row | The guard is exact: it says `ok` precisely when the guarantee holds for all CN mixes |
| `ex161_guard` | NEH 630 Ex 16-1 (5.00 in, λ = 0.2): `ok`, bound 25/3 | The handbook example is inside the bound |
| `haAreas`, `ha_valid` | Heavenly Acres per surface: 17.5 % at CN 98, 22.5 % at 61, 60 % at 74; `CN_c = 75.275` | TR-55 Example 2-2 split into its surfaces (from `cn-examples`) |
| `ha100`, `ha1000` (defs) | Ex 16-1 storm pattern scaled to 7.49 in and 9.62 in | The 100-yr and 1000-yr 24-hour depths at Dyersburg, TN (NOAA Atlas 14) |
| `ha100_ok` | 7.49 in: `ok`, and composite ≤ subareas at all 21 rows | Below the bound, as the theorem says |
| `ha1000_exceeds` | 9.62 in: `exceeds`; composite ≤ subareas in rows 0–17, **reversed** in rows 18–20; at 9.62 in composite 6.5593 in vs subareas 6.5420 in | Above the bound the order does reverse for this watershed, at 9.04, 9.43 and 9.62 in |

What the guard does **not** say. `exceeds` means *some* CN mix reverses the order, not that this
watershed's mix does. For a particular mix the reversal starts at its own crossover storm, which
can be higher: for Heavenly Acres it is 8.72 in (from `cn-examples`), so storms between 8.33 and
8.72 in get `exceeds` although this mix has not reversed yet. The guard is the right check when
the CN mix should not matter; a mix-specific check is possible (Module 1's
`composite_CN_le_of_cond`) and can be added if wanted.

The guarantee is about runoff **volume** (cumulative depth), not peak flow. An order between two
running totals does not carry over to the peaks after convolution with a unit hydrograph, which
is why the chain routes both runoff columns and reports both peaks.

## Step 3: the unit hydrograph at the routing time step (`UnitHydro.lean`)

The NRCS unit hydrograph of a watershed is one dimensionless curve, stretched. NEH 630 Table 16-2
gives the curve as 51 rows `(t/Tp, q/qp)` at `t/Tp = 0, 0.1, …, 5.0`; a watershed with time to peak
`Tp = ΔD/2 + 0.6 Tc` and peak discharge `qp = 484 A Q / Tp` (Q = 1 in) has

  `q(t) = qp · r(t/Tp)`,

where `r` is read from the table by a straight line between the two rows around `t/Tp`. This is
the table lookup of Stage A (`Routing.Table.lookup`), the one already used for the pond's
stage–storage–discharge table. Software needs `q` at the routing time step `Δt`:
`q(0), q(Δt), q(2Δt), …`. That list is what Step 4 will convolve with the step runoffs.

Before Step 3 the chain could only use the unit hydrograph printed in the handbook. Now it computes
one for any watershed from `A`, `Tc` and `ΔD`.

| Theorem | Statement | Plain English |
|---|---|---|
| `tpOf` (def) | `Tp = ΔD/2 + 0.6 Tc` (NEH Eq. 16-5) | Time to peak from the unit duration and the time of concentration |
| `qpOf` (def) | `qp = PRF · A · Q / Tp` (NEH Eq. 16-4) | Peak discharge; PRF = 484 for the standard curve |
| `uhVal` (def) | `q(t) = qp · r(t/Tp)`, `r` read from the table; 0 after the table ends | **One ordinate of the unit hydrograph** |
| `UHError`, `uhOrdinates` (defs) | the list `q(0), q(Δt), …, q((n−1)Δt)`, or a named refusal | Refuses `Tp ≤ 0`, `Δt ≤ 0`, a table of fewer than two rows, or a table that starts after `t = 0`, instead of returning numbers |
| `tpOf_real`, `qpOf_real` | over ℝ they are Module 3's `timeToPeakTc` and `peak484` | The chain uses Module 3's formulas, not copies of them |
| `lerp_mem_Icc` | a straight line between two rows stays between their values | Interpolation never invents a value outside its two rows |
| `seg_mem_Icc` | every reading lies between any lower and upper bound of the table | Holds for any table, also one that rises and then falls like a hydrograph (Stage A's results needed a rising table) |
| `uhVal_scale` | `q(t) = qp · q₁(t/Tp)` | **Every NRCS unit hydrograph is the same curve, stretched** by `Tp` in time and `qp` in discharge |
| `uhVal_mul_qp` | ordinates are proportional to `qp` | Doubling the area (or the runoff depth) doubles every ordinate |
| `uhVal_mem`, `uhVal_nonneg`, `uhVal_le_qp` | table ratios in `[0, 1]` ⇒ `0 ≤ q(t) ≤ qp` | **No negative ordinate, and none above the peak discharge** |
| `uhVal_node` | at `t = (t/Tp)ᵢ · Tp`, `q = qp · (q/qp)ᵢ` | At the table's own times the ordinate is exactly Table 16-2 column 4 |
| `uhVal_above` | past the last row, `q = 0` | The unit hydrograph ends |
| `uhVal_eq_min` | for a table ending at 0, `q(t) = qp · r(min(t/Tp, end))` | Past its end the curve just stays at 0 |
| `uhVal_lipschitz` | `|q(t) − q(t′)| ≤ K · qp/Tp · |t − t′|`, `K` = steepest segment | **The unit hydrograph changes by at most `K qp / Tp` per hour**: no jumps, and a reading time off by `δ` hours moves an ordinate by at most `K qp δ / Tp` |
| `uhOrdinates_ok`, `uhOrdinates_eq` | success ⇔ good `Tp`, `Δt` and table; the result is `q(kΔt)` | What a successful run means, and that good input always runs |
| `uhOrdinates_getD` | `n` ordinates, entry `k` is `q(kΔt)` | Bookkeeping for Step 4 |
| `uhOrdinates_mem` | every computed ordinate lies in `[0, qp]` | The list handed to Step 4 has no negative and no oversized flows |
| `seg_cast`, `lookup_cast`, `uhVal_cast` | reading the table commutes with fractions → real numbers | **Values computed in exact fractions are exactly the real-number values**, so the theorems over ℝ apply to them |
| `nehDUH` (def) | Table 16-2 columns 1 and 3, built from Module 3's `duhRatios` | The NRCS table (one copy in the project) |
| `neh_table` | 51 rows; times rise strictly from `(0,0)` to `(5,0)`; ratios in `[0,1]`; peak row `(1,1)`; steepest slope `1.9` | The table passes every condition the theorems above need. The steepest part is on the **rising** limb (0.47 → 0.66 from 0.5 to 0.6 Tp), not on the recession (steepest there 1.2, Module 3's `duhRatios_steepest`) |
| `nehR_table`, `nehDUHR_eq` | the same over ℝ | |
| `neh_peak` | `q(Tp) = qp` exactly | **The NRCS unit hydrograph peaks at `qp`, at `t = Tp`** |
| `neh_bounds` | `0 ≤ q(t) ≤ qp` for all `t` | |
| `neh_zero_after` | `t > 5 Tp` ⇒ `q(t) = 0` | **The unit hydrograph lasts exactly `5 Tp`** |
| `neh_lipschitz` | `|q(t) − q(t′)| ≤ 1.9 · qp/Tp · |t − t′|` for `t, t′ ≥ 0` | **Sensitivity to the reading time**: e.g. for Ex 16-1 (`qp/Tp = 951` ft³/s per h) a 0.03-h shift moves an ordinate by at most 54 ft³/s |

### Check: NEH 630 Example 16-1, Table 16-4(a)

Example 16-1: 4.6 mi², `Tc = 2.3` h, `ΔD = 0.3` h. The handbook reads its unit hydrograph at
0.3-h steps (Table 16-4(a), column 2; 27 ordinates, 0 to 7.8 h, summing to 9,914). The chain
computes the same 27 ordinates from `A`, `Tc` and `ΔD` alone, in exact fractions.

| Theorem | Result |
|---|---|
| `ex161_Tp_qp` | `Tp = 1.53` h; `qp = 222640/153 = 1,455.16` ft³/s (printed 1,455); equal to Module 3's values |
| `ex161_run` | The run succeeds and gives the 27 ordinates `ex161UH` |
| `ex161_close` | Every ordinate is within **4.9 ft³/s** of the printed one (0.34 % of the peak). The largest difference is at 0.9 h: 927.88 computed, 923 printed |
| `ex161_round` | Rounded to whole ft³/s, **15 of 27** ordinates equal the printed ones (0 h, 3.0–3.3 h, 3.9–4.2 h, 4.8 h and every time from 5.4 h). Of the other 12, eight differ by 2 to 5 ft³/s, all between 0.3 and 2.7 h (rise, peak, start of the recession), and four by 1 ft³/s (2.1, 3.6, 4.5 and 5.1 h) |
| `ex161_sum` | The ordinates add up to **9,907.8** (printed 9,914; 0.06 % less) |
| `ex161_volume` | Volume `0.3 × Σ = 2,972.3` ft³/s·h against the exact one-inch volume `645.33 × 4.6 = 2,968.53`: **0.13 % high**. The printed ordinates are 0.19 % high (`9,914 × 0.3 = 2,974.2`). The excess comes from Table 16-2 itself, whose area is 1.33595 instead of 4/3 (Module 3, `prf_table`) |
| `ex161_peak` | The largest computed ordinate is 1,452.31 ft³/s at 1.5 h, below `qp` = 1,455.16, which falls at 1.53 h, between two 0.3-h steps. The handbook prints 1,455 (that is, `qp`) at 1.5 h |
| `ex161UHR_eq` | Each ordinate, as a real number, is `uhVal` of the real table with Module 3's `Tp` and `qp` (ready for Module 3's convolution in Step 4) |

Why the differences. The chain draws straight lines between the rows of Table 16-2. The
handbook's readings look like readings of a smooth curve through the same rows (this is an
inference from the numbers; the example does not say how it read them). On the strongly curved
part of the hydrograph a straight line cuts the corner, which is where the larger differences
are. A smoother reading rule
(for example the gamma equation, Module 3's `gammaDUH`) would need its own proofs; straight lines
were chosen because Stage A already proved them, and the effect here is at most 0.34 % of the
peak and 0.06 % of the volume.

Limits stated honestly: this step builds the unit hydrograph for **one inch** of runoff; it is
scaled by each time step's runoff in Step 4. It uses the standard curve (PRF 484); other peak
rate factors need their own dimensionless table.

## Step 4: rain to outlet in one run (`Route.lean`)

Step 4 joins everything. The step runoffs `p₀, p₁, …` (Step 1) and the unit hydrograph ordinates
`u₀, u₁, …` (Step 3) give the flood hydrograph by the handbook's "strip of paper" sum (NEH Example
16-1, Step 9):

  `I(n) = Σ_{k ≤ n} p(k) · u(n − k)`,

and `I` is the inflow to the pond, routed with Stage A's level-form solver:

  `V(h₂)/Δt + Q(h₂)/2 = (I₁ + I₂)/2 + V(h₁)/Δt − Q(h₁)/2`   (eq. 17-3).

`runChain` does the whole run from a rainfall table, a watershed (land covers, λ, area, Tc, PRF), a
dimensionless unit hydrograph table and a pond, in exact fractions. It returns every intermediate
list (guard, step runoffs, unit hydrograph, every pond step with its residual), or the first stage
that refused and why: a bad rainfall table, bad unit hydrograph input, or a pond step with no
solution (water above the data, or a time step so long on the recession that the outflow would have
to be negative). It never returns a made-up number. The routing time step is the unit duration
`ΔD`, and pond storage is in ft³/s·h (1 acre-ft = 12.1 ft³/s·h).

### Symbols added in Step 4

| Symbol | Meaning | Lean name |
|---|---|---|
| `p(k)` | runoff in step `k` (in), either method | `excessOf`, `r.excess` |
| `u(j)` | unit hydrograph ordinate at `jΔt` (ft³/s per inch) | `r.uh` |
| `I(n)` | flood hydrograph = pond inflow at `nΔt` (ft³/s) | `convAt p u n`, `r.inflow n` |
| `h(n)`, `V(h)`, `Q(h)` | pond level (ft), storage (ft³/s·h), outflow (ft³/s) | `r.level`, `pond.V`, `pond.Q` |
| `ψ(h) = V/Δt + Q/2`, `φ(h) = V/Δt − Q/2` | the two sides of eq. 17-3 (Stage A) | `psi`, `phi` |
| `ρ(n)` | residual the solver reports for step `n`: how far its level can miss eq. 17-3, in ft³/s | `resids r.steps n` |
| `D` | runoff depth of the whole storm (in) | `runoffDepth` |

### What is proved

| Theorem | Statement | Plain English |
|---|---|---|
| `convAt` (def), `convAt_real`, `convAt_cast` | the strip-of-paper sum, from two lists; equal to Module 3's `conv`; fractions give exactly the real values | The chain's flood hydrograph is Module 3's convolution, so all of Module 3's theorems apply to it |
| `runChain` (def), `runChain_ok` | a successful run is: rainfall table passed, runoff from Step 1, unit hydrograph from Step 3, route from Stage A | What a run that returns numbers means |
| `convAt_nonneg`, `excessOf_nonneg` | `p ≥ 0`, `u ≥ 0` ⇒ `I ≥ 0` | No negative runoff and no negative flood flow |
| `chain_flows_nonneg` | every inflow ordinate `≥ 0`, and every computed outflow `≥ 0` | **Flows are never negative, from rain to outlet**, for any valid CN mix and any pond whose rating is `≥ 0` |
| `trapezoid_sum`, `inflow_volume` | the pond's inflow volume `Σ Δt (I₁+I₂)/2 = (Σ p) · Δt Σ u` once the flood hydrograph has ended | **The water the pond receives is the runoff depth times the unit hydrograph volume**, exactly |
| `sum_excessOf`, `runoffDepth` (def) | `Σ p = Q(P)` (composite CN) or `Σ wₖ Q(P, CNₖ)` (subareas), for a table starting at 0 | The step runoffs add up to the storm's runoff from Module 1 |
| `route_mass_balance`, **`rain_to_outlet`** | `|D · Vu − outflow volume − (V(h_N) − V(h₀))| ≤ Δt Σ ρ(n)` | **Mass balance from rain to outlet**: every inch of runoff either leaves the pond or is still in it, up to an error bounded by numbers the run itself reports (here below 0.0011 ft³/s·h). `Vu = Δt Σ u` is the volume of the computed unit hydrograph for one inch |
| `rain_to_outlet_one_inch` | if the unit hydrograph holds exactly one inch, `D · Vu = 645.33 · A · D` | The runoff volume in acre-inch terms. The NRCS table read at a time step holds slightly more or less than one inch (Example 16-1: 0.13 % more), so the theorem uses the actual unit hydrograph volume rather than pretending it is exact |
| `step_peak`, `route_peak`, `chain_peak` | if `φ`, `ψ` and the rating never fall with level, outflow ≤ (inflow peak) + (largest residual), at every step | **Peak outflow never exceeds peak inflow** (to within the solver's residual, here below 0.0001 ft³/s) |
| `isRoutingH_peak` | the same with an exact solve: outflow ≤ inflow peak | |
| **`peak_needs_dt_limit`** | a pond with `V = h`, `Q = 10h`, `Δt = 1`: exact solution of eq. 17-3, inflow ≤ 1, outflow 10/9 | **The condition is needed.** If `φ` falls with level the scheme itself can return an outflow peak higher than the inflow peak. `φ` never falling means `Δt ≤ 2 ΔV/ΔQ` on every part of the pond tables: a stricter, slope form of the handbook's warning `Δt ≤ 2S/O` (p. 17-11) |
| `tab_lin`, `psi_tab`, `phi_tab` | on one elevation column, `ψ` and `φ` of a table pond are themselves tables | Lets the condition be checked at the table rows only |
| `pondCheck` (def), **`pondCheck_sound`** | checking the rows ⇒ `ψ`, `φ`, `Q` never fall and `Q ≥ 0` at **every** level in `[lo, hi]` | **A checkable time-step and table condition**: run it before routing, and the mass balance and peak theorems apply to the run |

### Checks (exact fractions, every number checked by Lean's kernel)

| Theorem | Result |
|---|---|
| `ex161_flood` | NEH Example 16-1, Table 16-4(d): the chain's flood hydrograph (exact step runoffs, computed unit hydrograph) is within **7.13 ft³/s** of all 46 printed ordinates (largest at 5.7 h). Peak **2,351.8** ft³/s at 6.3 h; printed **2,356** at 6.3 h (0.18 % lower). The differences come from the inputs: the handbook uses rounded runoff (with the 2.54 misprint, Step 1) and a unit hydrograph read off a smooth curve (Step 3). With the printed inputs, the same convolution is within 1 ft³/s (Module 3) |
| `ex171_chain_solver` | NEH Example 17-1 through the chain's solver (outflow used as the "level"): pond check passes, all 19 outflows within **0.85 ft³/s** of Table 17-7, peak 3,826.2 ft³/s at 3.0 h (printed 3,827) |
| `ex172_pondCheck` | Example 17-2's reservoir passes the pond check at both handbook time steps (0.5 and 0.1 day), so the peak and mass balance theorems cover Stage A's Example 17-2 run (within 0.51 ft³/s of Table 17-12) |
| `e2e_pondCheck`, **`e2e_check`**, `e2e_peak` | **End to end**: Example 16-1's storm (5.00 in, CN 85) through Example 17-2's reservoir at `Δt = 0.3` h. Guard `ok` (5.00 ≤ 8.33 in). Inflow never negative, peak 2,351.8 ft³/s at 6.3 h. Outflow never negative, peak **140.5 ft³/s at 9.6 h**, water at 586.5 ft. Inflow volume 10,011.00 ft³/s·h = outflow 1,232.40 + still stored 8,778.60, closing to within 0.0011 ft³/s·h. `e2e_peak` derives "outflow ≤ inflow peak" for this run from the theorem, not by inspection |

Limits stated honestly:
* No handbook example routes a rainfall-generated hydrograph through a pond, so the end-to-end run
  has no printed answer. It pairs two published examples; the reservoir is large for this
  watershed (outflow peak 6 % of inflow peak), so it tests the chain and its guarantees, not a
  design.
* The halves are benchmarked separately (Example 16-1 for rain to hydrograph; Examples 17-1 and
  17-2 for routing), and the end-to-end run is checked against the proved properties.
* The routing step equals the unit duration `ΔD`, the rainfall is a table, and the unit hydrograph
  is not rescaled to hold exactly one inch (the mass balance uses its true volume).
* Everything here is exact arithmetic. Running the same code in computer (Float) arithmetic, with
  a check that rounding stays inside a proved bound, is Step 5 (below).

## Step 5: the chain on computer arithmetic (`FloatRun.lean`, `FloatModel.lean`)

Design software does not compute in exact fractions; it uses the computer's double-precision
numbers (Lean's `Float`), and every `+ − × ÷` is rounded. Step 5 runs the very same chain code on
Float and answers the question a reviewer will ask: **can rounding change the answer?**

Lean cannot prove anything about `Float` itself (it is opaque). So, as in Stage A, the proofs are
about real numbers that obey the **standard rounding model** of numerical analysis: each operation
returns the exact result times `(1 + δ)` with `|δ| ≤ u`, `u = 2⁻⁵³ ≈ 1.1 × 10⁻¹⁶` for doubles
(Higham 2002, §2.2). That the hardware follows this model (no overflow, no tiny subnormal
numbers) is an assumption, stated, not proven. A test file then runs the chain on Float, decodes
every Float into the exact fraction it stands for, runs the chain again in exact fractions on the
same stored inputs, and checks that every measured difference is inside the proved bound.

`FloatRun.lean` gives Float the two operations the chain needs and Lean lacks: a whole number as a
Float (the times `k · Δt` of the unit hydrograph; exact below `2⁵³`) and the square `x² = x · x`.
Both are scoped, so they change nothing outside the files that ask for them.

### What is proved (real numbers under the rounding model)

| Theorem | Statement | Plain English |
|---|---|---|
| `rq_lip_x` | `|Q(x) − Q(y)| ≤ |x − y|` for the excess `x = P − λS` | **The runoff equation never amplifies an error in the rainfall**: an error of 0.01 in in `P − λS` changes runoff by at most 0.01 in |
| `rq_lip_S` | `|Q(S) − Q(S')| ≤ |S − S'|` | The same for an error in the retention `S` |
| **`qOf_eval_err`** | `|Q̃ − Q| ≤ e_t + e_S + 8u |P − λ̃S̃|` | **Runoff computed with rounding** is within the input errors plus 8 roundings' worth of the excess. It also covers the case where rounding flips the test `P ≤ λS`: then the true runoff is itself smaller than `e_t`, so the switch from 0 to the formula is not a jump |
| `sOf_eval_err`, `tpOf_eval_err` | `S̃ = fl(fl(1000/CN) − 10)` within a bound of `S`; `|Tp̃ − Tp| ≤ 4u Tp` | Retention and time to peak with rounding |
| `add_eval_err`, `sub_eval_err`, `mul_eval_err`, `div_inexact_err` | rounded `+ − × ÷` of numbers that already carry errors | The building blocks; a step runoff `ΔQ = Q₂ − Q₁` is `sub_eval_err` |
| **`uh_eval_err`** | ordinate error ≤ `(1+u)(e_q(1 + K e_x + e_ρ) + qp(K e_x + e_ρ)) + u·qp` | **A unit hydrograph ordinate with rounding**: the error in `qp`, plus the error in the reading point `t/Tp` times the curve's steepest slope `K` (1.9 for Table 16-2, Step 3), plus the interpolation's own rounding |
| `RSum` (def), **`rsum_err`** | rounded sum of `n` inexact terms ≤ `(1+u)ⁿ Σ e + ((1+u)ⁿ − 1) Σ |a|` | A long sum adds at most one rounding per term |
| **`conv_eval_err`** | flood-hydrograph ordinate `I(n) = Σ p(k) u(n−k)` with rounding: ≤ `(1+u)ⁿ⁺¹ Σ [product errors] + ((1+u)ⁿ⁺¹ − 1) Σ |p u|` | **The strip-of-paper sum with rounding**: the errors of the step runoffs and of the unit hydrograph pass into the flood hydrograph, scaled by the other factor, plus one rounding per term |
| `rhs_eval_err_in` | the pond's known side `(I₁+I₂)/2 + φ` from inexact inflows | The pond step's right-hand side when the inflow itself carries rounding error from upstream |
| **`rounded_vs_exact_run`** | `|ψ(h̃_N) − ψ(g_N)| ≤ Σ (ρ̃/(1−u) + η + η_r + σ)`, outflow ≤ 2 × that | **A Float route against an exact route of the same storm**: the gap after `N` steps is at most the sum of each step's worst rounding plus both solvers' reported residuals. Errors add up; they are never multiplied (Stage A's non-growth theorem) |

### Checks (`tests/ChainFloatCheck.lean`: measurements against the proved bounds)

Every check compares Float with exact fractions **on the numbers the computer stores** (0.3 h is
stored as 0.299999999999999988898…). All pass.

| Run | Largest measured Float error | Largest proved bound |
|---|---|---|
| Ex 16-1 step runoffs (CN 85, 20 steps) | 8.9 × 10⁻¹⁶ in | 1.8 × 10⁻¹⁴ in |
| Ex 16-1 storm, Heavenly Acres mix, subarea method | 3.5 × 10⁻¹⁶ in | 1.5 × 10⁻¹⁴ in |
| Ex 16-1 unit hydrograph (27 ordinates) | 2.6 × 10⁻¹³ cfs/in | 1.2 × 10⁻¹¹ cfs/in |
| Ex 16-1 flood hydrograph (46 ordinates) | 1.1 × 10⁻¹² cfs | 1.8 × 10⁻¹⁰ cfs |
| Ex 17-1 through the chain's solver (18 steps) | 0 cfs (same levels as exact) | 1.6 × 10⁻³ cfs |
| Ex 17-2, first 9 steps (Float 60 passes, exact 30) | 1.7 × 10⁻⁷ cfs | 3.1 × 10⁻⁵ cfs |
| **End to end** (Ex 16-1 storm → Ex 17-2 reservoir, 46 steps): outflow | **4.3 × 10⁻¹⁵ cfs** | **1.4 × 10⁻² cfs**, of which rounding 2.9 × 10⁻⁸ |

The Float flood hydrograph is also within 7.13 cfs of the printed Table 16-4(d), and the Float
end-to-end run gives the same peak outflow as Step 4 (140.49 cfs at 9.6 h, water at 586.51 ft).

What the numbers mean for a hydrologist:
* Rounding is about a millionth of a millionth of a cubic foot per second here. The proved bound
  is looser (it assumes every rounding goes the worst way), but even the bound is far below any
  number a design reads.
* Most of the outflow bound (0.014 cfs of it) is not rounding at all: it is the bisection's own
  stopping tolerance after 30 halvings, which both runs report. More halvings shrink it.
* The effect of storing the decimal inputs as Floats (0.3, 2.3, 4.6, 0.2, the tables) on the
  end-to-end outflow is measured at 1.5 × 10⁻¹² cfs. That is a measurement, not a proved bound.

Limits stated honestly:
* The rounding model is an assumption about the hardware (IEEE 754 round-to-nearest, no
  overflow or subnormal numbers). Lean proves what follows from it, not the model itself.
* The test file checks the bounds by running them; it is a measurement, like Stage A's
  `tests/FloatModelCheck.lean`. The theorems are proved; that the Float run meets the
  theorems' other hypotheses (bisection bracket, pond check) is checked on the run's numbers.

## Everything else in the code (helpers and example data)

The tables above explain every theorem a hydrologist needs. For completeness, these are the
remaining declarations in `StormwaterLean/Chain/`: bookkeeping that the proofs use, the records
a run passes around, and the example data.

### Records and options of a run (`Route.lean`)

| Name | What it is |
|---|---|
| `Method` | Which runoff to route: `composite` (one area-weighted CN) or `subarea` (each land cover separately, area-weighted) |
| `Watershed` | The watershed input: land covers `(wₖ, CNₖ)`, `λ`, area `A` (mi²), `Tc` (h), `PRF` |
| `PondSpec` | The pond input: storage `V(h)` (ft³/s·h), outflow `Q(h)` (ft³/s), the levels the solver may search `[lo, hi]`, and the starting level `h₀` |
| `ChainError` | Why a run stopped: the rainfall table was refused, the unit hydrograph input was refused, or pond step `k` had no solution (with Stage A's reason) |
| `ChainResult` | Everything a successful run returns: the guard, the step runoffs, the unit hydrograph ordinates and every pond step with its residual |
| `cumComposite`, `cumSubarea` (`RunoffTable.lean`) | Cumulative runoff `Q(Pᵢ)` at every row of the rainfall table, by either method (Table 16-3, column 3) |
| `rainAt` (`RunoffTable.lean`) | The rainfall table read as a function of the row number, as Module 1's time-series results use it |
| `psiNodes`, `phiNodes` | `ψ = V/Δt + Q/2` and `φ = V/Δt − Q/2` at the rows of a table pond, which the pond check tests |
| `castRow` (`UnitHydro.lean`) | A table row of exact fractions read as real numbers |
| `npowF` (`FloatRun.lean`) | `x²` on the computer as `x · x` (one rounding), so the runoff equation runs on Float |

### Helper lemmas (used inside proofs)

| Name | Statement in words |
|---|---|
| `sum_map_range`, `convAt_eq_sum` | A sum over a list of the first `m` whole numbers is the usual `Σ`; so the chain's flood-hydrograph ordinate is the familiar `Σₖ p(k) u(n − k)` |
| `getD_nonneg` | A list of non-negative numbers, read past its end, gives 0; so every reading is `≥ 0` |
| `getD_eq_zero_of_ge` | A list read past its end gives 0 (the flood hydrograph ends) |
| `sum_range_getD`, `sum_range_getD_cast` | Adding the entries of a list one by one gives the list's sum, also after turning fractions into real numbers |
| `uhVal_zero` | A dimensionless table that starts at `(0, 0)` gives a unit hydrograph that starts at 0 flow |
| `uhVal_of_lookup`, `uhVal_of_lookup_error` | A successful table reading `r` gives the ordinate `qp · r`; a failed reading gives 0 |
| `lerp_lin` | A straight-line reading of a combined column `c·y + d·z` is `c` times the reading of `y` plus `d` times the reading of `z`; this is why `ψ` and `φ` of a table pond are themselves tables |
| `seg_isSome_of_le` | A table that can be read at level `hi` can be read at every level below it |
| `tab_monotoneOn` | A validated table whose values never fall gives a reading that never falls, at every level up to the last readable one (used by the pond check) |
| `abs_list_sum_le` (`FloatModel.lean`) | The size of a sum is at most the sum of the sizes |
| `rq`, `qOf_eq_rq`, `rq_nonneg`, `rq_le` (`FloatModel.lean`) | The runoff equation written in the excess `x = P − λS`: `Q = x²/(x + S)` for `x > 0`, else 0; it is the chain's `Q`; it is `≥ 0`; and it never exceeds the excess `x` |

### Example data (exact fractions, from the handbooks)

| Name | What it holds |
|---|---|
| `ex161P`, `ex161Areas`, `ex161Q`, `ex161dQ` | NEH 630 Ex 16-1: the rainfall column (21 rows, 0.3 h apart), the single land cover CN 85, and the printed accumulated and incremental runoff (Table 16-3) |
| `round2` | Rounding to the nearest 0.01 in, halves up, as the handbook prints |
| `ex161Tp`, `ex161qp`, `ex161WS` | Ex 16-1: `Tp = 1.53` h, `qp = 1,455.16` ft³/s per inch, and the watershed (4.6 mi², `Tc = 2.3` h, λ = 0.2, PRF 484) |
| `ex161Exc` | Ex 16-1's exact step runoffs, as the chain computes them |
| `ex171Vs`, `ex171LRun` | Ex 17-1's storage (Table 17-5, `Δt · S/Δt` with `Δt = 0.5` h) against outflow, and the run of the chain's solver on it, with the outflow itself used as the "level" |
| `ex172Vh`, `e2ePond` | Ex 17-2's reservoir with storage converted from ft³/s-days to ft³/s·h (× 24), searched between 580 and 595 ft, empty at the start |
| `e2eRun`, `e2eCheck` | The end-to-end run (Ex 16-1's storm through Ex 17-2's reservoir, 46 steps of 0.3 h, 30 halvings) and the list of things checked on its numbers |
