# Working on StormwaterLean with Claude

Read `README.md`, `docs/ROADMAP.md`, `docs/DECISIONS.md` and `docs/CONVENTIONS.md` first.

## Rules (from Eswar Chandra Pudur Vrushailapathi)

- Never decide anything about the final product without asking Eswar Chandra Pudur Vrushailapathi. Propose options with a
  recommendation, then wait. Record outcomes in `docs/DECISIONS.md`.
- One step per session, with a clear done condition (see `docs/ROADMAP.md`).
- No `sorry`/`admit`. Every declaration's axioms must be only `propext`, `Classical.choice`,
  `Quot.sound`; `scripts/check.sh` verifies this for every declaration.
- Explain every theorem in plain English for a hydrologist in `docs/<Module>/README.md`.
- Keep the theorem network current: run `scripts/check.sh` after every change.
- Value is in proving things about formulas: derivations from physical assumptions, sanity
  properties (bounds, monotonicity, limits), algorithm properties (conservation, linearity,
  uniqueness). Prefer many small named intermediate lemmas.
- Frame the work as formalizing public standards (TR-55, TR-20, NEH 630, HDS-5, HEC-22), not
  HydroCAD's code.
- Ask before pushing, merging or opening a pull request.

## Build

Local: `lake exe cache get && lake build`. Sandboxes with blocked Lean hosts: `docs/BUILD_OFFLINE.md`.
Full check: `./scripts/check.sh`.
