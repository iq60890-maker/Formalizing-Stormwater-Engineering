# Handoff prompt: Formalizing Stormwater Engineering

Paste everything below the line into the new conversation, and attach `stormwater-lean.zip`.

---

## Who I am and what we're doing

I'm a stormwater/hydrology engineer. I'm building a **Lean 4 + Mathlib formalization of stormwater hydrology** with Claude as my AI collaborator, inspired by Dr. Tyler Josephson's Lean formalizations in chemistry and physics.

**Scope:** the math behind engineering stormwater reports and the methods implemented in HydroCAD, which come from public standards: NRCS TR-55 / TR-20 / NEH Part 630, FHWA HDS-5 and HEC-22, and Modified Puls / Muskingum-Cunge routing.

**End goals:**
1. A research paper. I'm the author, and Claude Code's role is disclosed in the methods, since most journals don't allow AI co-authors.
2. Later, an interactive website (and maybe videos) that explains every method, step and theorem with graphs.

## How we work (rules for Claude)

- **Never decide anything about the final product without asking me.** Propose options with a recommendation, then wait.
- One step per session, with a clear "done" condition.
- No `sorry` left in Lean files. Check with `#print axioms`, which should list only propext, Classical.choice and Quot.sound.
- Explain every theorem in plain English for a hydrologist, not a mathematician.
- Keep a **theorem network** (dependency graph) up to date for each module.
- The value is in *proving things about* the formulas:
  (a) derivations from physical assumptions, Josephson-style;
  (b) sanity properties of empirical equations (bounds, monotonicity, limits);
  (c) algorithm properties (conservation, linearity, uniqueness).
- Frame the work as formalizing the **public standards** HydroCAD implements, not HydroCAD's proprietary code.

## Done so far: NRCS Curve Number, Steps 1–4 (all proved, no sorry)

File `StormwaterLean/NRCS/Basic.lean`. Units are inches, as in TR-55 (provisional).

- **Step 1:** S = 1000/CN − 10. Theorems: S_nonneg, S_pos, S_eq_zero_iff (S = 0 ⇔ CN = 100), S_strictAnti, CN_eq_of_S.
- **Step 2:** Ia = λS, Pe = P − Ia, and Q = Pe²/(Pe + S) if P > Ia, else 0. Theorems: Ia_nonneg, Ia_le_S, Q_eq_zero_of_le, Q_pos_of_gt, Q_nonneg.
- **Step 3:** F = Pe − Q. Theorems: water_balance (P = Ia + F + Q), F_eq (F = Pe·S/(Pe + S)), F_nonneg, F_lt_S, Q_lt_Pe, Q_le_P.
- **Step 4:** derivation from the Mockus proportionality hypothesis F/S = Q/Pe. Theorems: runoff_of_proportionality (the hypothesis forces the Q formula), proportionality_of_runoff (converse), Q_satisfies_hypothesis.
- Docs: `docs/NRCS_Steps_1-4.md` has the plain-English guide and a Mermaid theorem network.

## Next steps (NRCS Steps 5–7)

- Q increases with P and with CN (monotonicity)
- F → S as P → ∞ (a limit)
- Storm time series: Σ ΔQᵢ = Q_total (telescoping), and ΔQᵢ ≥ 0 when cumulative P is non-decreasing
- λ = 0.20 vs 0.05 comparison (Hawkins/Woodward conversion)
- **Open research question:** does area-weighting CN first always underestimate runoff compared with computing Q per sub-area and then weighting? Prove it or find a counterexample. This is a possible new result for the paper.

After NRCS, in this order: Time of concentration (TR-55) → unit hydrograph (derive PRF 484; convolution is linear and conserves volume) → stage-storage (frustum volume by integration) → weirs and orifices (from Bernoulli) → storage-indication routing (existence, uniqueness, mass balance).

## Decisions still open (ask me)

- Lean Blueprint for the theorem network (Claude recommended it)
- Units: inches only, or add SI
- Paper venue (e.g. Digital Discovery, Environmental Modelling & Software, Journal of Hydrology, a formal-methods workshop)
- Repo name and visibility (proposed: `stormwater-lean`). GitHub wasn't connected yet.
- Website technology (later)

## Technical setup notes

- Lean toolchain: `leanprover/lean4:v4.37.0-rc2`, with Mathlib `master` (Dec 2026). A `lakefile.toml` is in the zip.
- In Claude cloud sessions, `release.lean-lang.org` and `cache.mathlib.org` may be blocked. The workaround:
  - install elan from raw.githubusercontent.com;
  - download the toolchain from the GitHub releases page and register it with `elan toolchain link`;
  - build only the Mathlib modules we import (about 30 min on 4 cores).
- On a personal computer, `lake exe cache get` fetches prebuilt Mathlib in minutes.
- Imports used: Mathlib.Basic.Real.Basic and Mathlib.Tactic.{Linarith, Positivity, FieldSimp, Ring, LinearCombination, GCongr}.

## First task in the new session

Unzip the project, rebuild it, and confirm all Steps 1–4 theorems still pass. Then propose a plan for Step 5 and wait for my go-ahead.
