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

## Status

| Module | Lean folder | Status |
|---|---|---|
| NRCS Curve Number runoff | `StormwaterLean/NRCS` | Steps 1–7 proved; Step 7b (composite CN, sharp storm bound 10/(1+λ) in) proved, awaiting review |
| Time of concentration | `StormwaterLean/TimeOfConcentration` | Steps 1–5 proved, Example 3-1 reproduced, accepted |
| Unit hydrograph | `StormwaterLean/UnitHydrograph` | Steps 1–4 proved (484 derived, `ΔD = (2/15) Tc`, convolution conserves volume), Example 16-1 reproduced, awaiting review |
| Stage–storage | `StormwaterLean/StageStorage` | Steps 1–4 proved (average end area, prismoidal, frustum: exactness, error formulas, 50 % bound, unique stage from storage), NEH 630 Table 17-1 and the NEH 650 excavated pond reproduced, awaiting review |
| Weirs and orifices | `StormwaterLean/Outlets` | Steps 1–4 proved (orifice and weir equations derived from Bernoulli, contracted and V-notch weirs, Villemonte submergence, weir-to-orifice control and two-stage outlets), EFH gabion example and NEH 630 Table 17-10 reproduced, accepted |
| Storage-indication and Muskingum–Cunge routing | `StormwaterLean/Routing` | Steps 1–4 proved (continuity and mass balance, unique storage-indication step, the handbook's negative-outflow rule, peak attenuation and the peak on the falling limb, Muskingum with its linear-reservoir and translation limits, Muskingum-Cunge celerity, X, Courant and grid Reynolds numbers), NEH 630 Examples 17-1, 17-2 and 17-4 reproduced, awaiting review |

Details and done conditions for each step: [docs/ROADMAP.md](docs/ROADMAP.md).

## Layout

```
StormwaterLean/<Module>/*.lean   Lean source, one folder per method
docs/<Module>/README.md          plain-English guide for hydrologists
docs/<Module>/network.md         theorem network: diagram + table (generated)
docs/<Module>/network_<Step>.png one picture of the network per step (generated)
docs/<Module>/figures/           graphs of the formulas (generated, one PNG per graph)
docs/ROADMAP.md                  every step with its done condition
docs/DECISIONS.md                open and settled decisions
docs/CONVENTIONS.md              how Lean code and docs are written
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

In sandboxes where `release.lean-lang.org` and `cache.mathlib.org` are blocked, see
[docs/BUILD_OFFLINE.md](docs/BUILD_OFFLINE.md).

## Trust

- No `sorry` or `admit` anywhere (checked by `scripts/check.sh`).
- Every declaration depends only on the standard axioms `propext`, `Classical.choice`,
  `Quot.sound` (checked automatically by `scripts/Export.lean` for every declaration).

## Authorship

Author: Eswar Chandra Pudur Vrushailapathi. The Lean code and documentation were developed with Claude (Anthropic) as an AI
assistant; this role will be disclosed in the methods section of any paper.
