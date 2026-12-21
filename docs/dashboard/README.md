# Stage B dashboard

Author: Eswar Chandra Pudur Vrushailapathi.

`index.html` is one page that shows a single run of the Stage B chain: NEH 630 Example 16-1's
storm and watershed (rainfall table, CN 85, λ = 0.2, 4.6 mi², Tc = 2.3 h) routed through
Example 17-2's reservoir (Table 17-11) at a 0.3-h time step for 46 steps. Download it and open it
in any browser; it needs no server and no internet connection.

What it shows:

* **Results**: peak inflow, peak outflow and when it happens, peak water level, the storm-depth
  guard `P ≤ 10/(1 + λ)` (OK or EXCEEDS), and the mass balance (inflow volume = outflow volume +
  water stored, with the error and the solver's proved bound `Δt Σρ`).
* **Graphs**: inflow and outflow hydrographs, water level over time, the stage-storage and
  stage-outflow tables; hover (or use the arrow keys) for values at each step.
* **Inputs**: the rainfall table and the runoff it gives, the unit hydrograph, the watershed
  numbers (CN, S, λ, Tc, Tp, qp) and the reservoir table.
* **What is proved and what is measured**, with links to the theorems.

## Where the numbers come from

```
scripts/Dashboard.lean  --(Lean runs Chain.runChain on Float)-->  run.json
scripts/dashboard/build.py  --(copies run.json into template.html)-->  index.html
```

`scripts/Dashboard.lean` runs the chain's own code (`Chain.runChain`, the same definition the
theorems are about) in the computer's arithmetic (Lean `Float`) and writes every input and output
to `run.json`, each number with 17 significant digits read from its exact binary value, so the
browser holds the same number Lean computed. It also runs the chain in exact fractions on the same
stored inputs and records the largest difference (a measurement; the proved bounds are in
`tests/ChainFloatCheck.lean`).

The page does no hydrology: its JavaScript only rounds numbers for display and draws them. Nothing
is recomputed in the browser. `scripts/check.sh` (step 6) rebuilds both files, so they always
match the current Lean code. Do not edit `index.html` by hand; edit
`scripts/dashboard/template.html` instead.

Black and white throughout: series are told apart by line style (solid, dashed) and marker shape.
