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

Source: USDA-NRCS, National Engineering Handbook Part 630, Chapter 16, Hydrographs (March 2007),
Example 16-1 and Table 16-3; Chapter 10 for the runoff equation.

No machine learning is used anywhere: every result is a proof checked by Lean.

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
