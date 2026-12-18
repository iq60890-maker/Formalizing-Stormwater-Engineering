# Decisions

Rule: nothing about the final product is decided without Eswar Chandra Pudur Vrushailapathi. Claude proposes options with a
recommendation; Eswar Chandra Pudur Vrushailapathi decides; the outcome is recorded here.

## Open

| # | Question | Options | Claude's recommendation |
|---|---|---|---|
| D1 | How to present the theorem network | (a) Lean **Blueprint** (LaTeX + dependency graph website, standard in Lean projects); (b) the generated Mermaid/Graphviz diagrams already in this repo; (c) both | (c): keep the generated diagrams for day-to-day work and add Blueprint once the paper outline exists |
| D2 | Units | (a) inches only, as TR-55; (b) add SI versions of each formula with proved conversion lemmas; (c) unit-agnostic core theorems plus thin inch/SI wrappers | (c): most NRCS theorems hold for any consistent unit; only `S = 1000/CN − 10` is inch-specific |
| D3 | Repository name and visibility | name `stormwater-lean` (proposed) or other; private until the paper is submitted, or public now | `stormwater-lean`, private until submission |
| D4 | Paper venue | Digital Discovery; Environmental Modelling & Software; Journal of Hydrology; a formal-methods workshop (e.g. ITP / CICM) | decide after NRCS and Tc are done |
| D5 | Website technology | (a) static site generator (e.g. Astro or MkDocs) with interactive charts; (b) Lean Blueprint site + separate interactive pages; (c) Claude Artifacts for prototypes | decide later; prototype pages as Artifacts meanwhile |

## Provisional technical choices (made during setup; Eswar Chandra Pudur Vrushailapathi can overrule)

| Choice | Why |
|---|---|
| Mathlib pinned to tag `v4.37.0-rc2` instead of `master` | Reproducible builds: `master` moves daily and can break proofs. Upgrade deliberately. |
| Module folders: NRCS, TimeOfConcentration, UnitHydrograph, StageStorage, Outlets, Routing | Mirrors the planned order of work |
| Figures with matplotlib, networks with Graphviz + Mermaid | Works offline. Output format: see Settled, 2026-12-17 |

## Settled

| Date | Decision |
|---|---|
| 2026-12-18 | **License: Apache-2.0**, the same license as Lean and Mathlib. `LICENSE` holds the standard text; `CITATION.cff` records it. |
| 2026-12-17 | **One file per graph, no repeats.** Each figure and each step's theorem network is saved once, as a PNG; no SVG copies. One graph per image (no multi-panel PNGs). No whole-module network picture, since it only repeated the step pictures; the module network is the Mermaid diagram and table in `network.md`. The relative-error composite-CN figure was dropped as a repeat of the absolute-error one. |
