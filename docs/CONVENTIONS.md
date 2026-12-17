# Conventions

## Lean

- One folder per method under `StormwaterLean/`; one file per step or per coherent group of steps.
  Every new file is imported from `StormwaterLean.lean`.
- File header: a `/- ... -/` block naming the source (standard, chapter, equation numbers) and the
  units convention.
- One namespace per module (`NRCS`, `Tc`, `UH`, `Storage`, `Outlets`, `Routing`).
- Every `def` and `theorem` gets a docstring: one sentence, in words a hydrologist would use,
  citing the equation it formalizes where there is one. The docstring is what appears in the
  generated network table and, later, on the website.
- Prefer many small named lemmas over one long proof: intermediate results are part of the
  product and appear as nodes in the theorem network.
- Hypotheses are stated explicitly (`0 < S`, `Ia < P`, ...). Hidden assumptions made explicit
  are part of the value.
- Mathlib naming style: `Q_nonneg`, `S_strictAnti`, `F_tendsto_S`.
- No `sorry`, `admit`, or new `axiom`. `scripts/check.sh` enforces this.

## Documentation per step

1. Add rows to `docs/<Module>/README.md`: theorem name, the statement, why a hydrologist cares.
2. If the step proves a derivation, write the algebra or calculus as numbered steps.
3. Add or update a figure in `scripts/plots/<module>.py` and name the theorems it illustrates in
   the figure caption.
4. Run `scripts/check.sh` to regenerate `docs/<Module>/network.md` and the step pictures
   `docs/<Module>/network_<Step>.png`.
5. Update the status in `docs/ROADMAP.md` and `README.md`.

## Figures

- Same formulas as the Lean definitions, written as small Python functions with the Lean name.
- Shared style in `scripts/plots/style.py`: fixed colour order, light background, PNG only.
- One graph per image: no multi-panel figures, and never the same graph twice (in another
  format, or in other units).
- Every figure caption lists the Lean theorems it illustrates.
