# StormwaterLean

A Lean 4 + Mathlib formalization of the mathematics behind stormwater hydrology, as published in
public engineering standards: USDA-NRCS **TR-55**, **TR-20** and **NEH Part 630**, FHWA **HDS-5**
and **HEC-22**, and the **Modified Puls** (storage-indication) and **Muskingum–Cunge** routing methods.
These are the methods implemented in commercial tools such as HydroCAD; this project formalizes the
public standards, not any proprietary code.

The aim is not to re-implement the formulas but to **prove things about them**:

1. **Derivations from physical assumptions**, e.g. the NRCS runoff equation follows from Mockus'
   proportionality hypothesis and is its only solution.
2. **Sanity properties** of empirical equations: bounds, monotonicity, limits.
3. **Algorithm properties**: conservation of mass, linearity, existence and uniqueness.

Every theorem comes with a plain-English explanation written for hydrologists, a theorem network
(dependency graph) and, where useful, a graph of the formula.

## Paper

The accompanying paper, *Formalizing NRCS Stormwater Hydrology Standards in Lean 4*
(Eswar Chandra Pudur Vrushailapathi), is in [`paper/`](paper/): the PDF
[`stormwaterlean-paper.pdf`](paper/stormwaterlean-paper.pdf) and its LaTeX source
[`stormwaterlean-paper.tex`](paper/stormwaterlean-paper.tex). It describes the six modules, the
representative Lean statements, the reproduced handbook examples and the composite curve number
storm bound `P ≤ 10/(1+λ)` in (8.33 in for λ = 0.20).

At a glance: 654 theorems in 32 Lean files over six modules; an axiom audit of all 810 exported
declarations finds only `propext`, `Classical.choice` and `Quot.sound`.

## Modules

| Module | Lean folder | What is proved |
|---|---|---|
| NRCS Curve Number runoff | `StormwaterLean/NRCS` | Runoff equation derived from the proportionality hypothesis; bounds, monotonicity and limits; runoff from a storm time series; λ = 0.20 vs 0.05 and the Hawkins conversion; composite CN, sharp storm bound 10/(1+λ) in |
| Time of concentration | `StormwaterLean/TimeOfConcentration` | Sheet flow, shallow concentrated flow, Manning channel flow, lag method, kinematic wave; TR-55 Example 3-1 reproduced |
| Unit hydrograph | `StormwaterLean/UnitHydrograph` | 484 derived, `ΔD = (2/15) Tc`, convolution conserves volume; NEH 630 Example 16-1 reproduced |
| Stage–storage | `StormwaterLean/StageStorage` | Average end area, prismoidal and frustum methods: exactness, error formulas, 50 % bound, unique stage from storage; NEH 630 Table 17-1 and the NEH 650 excavated pond reproduced |
| Weirs and orifices | `StormwaterLean/Outlets` | Orifice and weir equations derived from Bernoulli, contracted and V-notch weirs, Villemonte submergence, weir-to-orifice control and two-stage outlets; EFH gabion example and NEH 630 Table 17-10 reproduced |
| Storage-indication and Muskingum–Cunge routing | `StormwaterLean/Routing` | Continuity and mass balance, unique storage-indication step, the handbook's negative-outflow rule, peak attenuation and the peak on the falling limb, Muskingum with its linear-reservoir and translation limits, Muskingum-Cunge celerity, X, Courant and grid Reynolds numbers; NEH 630 Examples 17-1, 17-2 and 17-4 reproduced |
| Rain-to-pond chain (Stage B, in progress) | `StormwaterLean/Chain` | Step 1: runoff in each time step from a cumulative rainfall table, by composite CN and by separate subareas; increments never negative, add up to the storm runoff, equal Module 1's formula exactly; NEH 630 Table 16-3 reproduced from the rainfall column. Step 2: the storm-depth guard `P ≤ 10/(1 + λ)`, proved exact (ok ⇒ composite ≤ subareas at every step for every CN mix; exceeds ⇒ some mix reverses). Step 3: the unit hydrograph read from the NRCS dimensionless table (NEH 630 Table 16-2) at the routing time step; ordinates in `[0, qp]`, exactly `qp` at `Tp`, zero after `5 Tp`, change at most `1.9 qp/Tp` per hour; NEH 630 Table 16-4(a) reproduced within 4.9 ft³/s |

## Layout

```
StormwaterLean/<Module>/*.lean   Lean source, one folder per method
docs/<Module>/README.md          plain-English guide for hydrologists
docs/<Module>/network.md         theorem network: diagram + table (generated)
docs/<Module>/network_<Step>.png one picture of the network per step (generated)
docs/<Module>/figures/           graphs of the formulas (generated, one PNG per graph)
docs/CONVENTIONS.md              how Lean code and docs are written
paper/                           the paper (PDF and LaTeX source)
scripts/check.sh                 build, sorry scan, axiom audit, regenerate diagrams and figures
scripts/Export.lean              exports all declarations to build/decls.json + axiom audit
scripts/network.py               theorem networks from build/decls.json
scripts/plots/<module>.py        formula figures
```

## Building

Toolchain: `leanprover/lean4:v4.37.0-rc2`, Mathlib pinned to the matching tag `v4.37.0-rc2`.

On a personal computer (recommended):

```bash
# install elan: https://github.com/leanprover/elan
lake exe cache get      # downloads prebuilt Mathlib (minutes)
lake build
```

Full check (needs Python 3 with `matplotlib` and `numpy`, and Graphviz for the network pictures):

```bash
pip install matplotlib numpy
./scripts/check.sh
```

## Checking the proofs

- No `sorry` or `admit` anywhere (checked by `scripts/check.sh`).
- Every declaration depends only on the standard axioms `propext`, `Classical.choice`,
  `Quot.sound` (checked automatically by `scripts/Export.lean` for every declaration).

To reproduce the build and the axiom audit without regenerating the figures:

```bash
lake exe cache get
lake build
lake env lean --run scripts/Export.lean build/decls.json   # axiom audit of every declaration
```

The exporter fails if any declaration uses an axiom other than the three above, and writes every
declaration with its dependencies and axioms to `build/decls.json`.

## Citing

Citation metadata is in [`CITATION.cff`](CITATION.cff); GitHub shows it under "Cite this
repository". Please cite the paper in [`paper/`](paper/) together with the archived release of this
repository.

## License

Copyright 2026 Eswar Chandra Pudur Vrushailapathi. Licensed under the
[Apache License, Version 2.0](LICENSE), the same license as Lean and Mathlib.

## Authorship

Author: Eswar Chandra Pudur Vrushailapathi. The Lean code and documentation were developed with Claude (Anthropic) as an AI
assistant; this role is disclosed in the methods section of the paper.
