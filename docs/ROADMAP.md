# Roadmap

One step per working session. A step is **done** when all of these hold:

1. The Lean file builds and `scripts/check.sh` passes (no `sorry`/`admit`, axiom audit clean).
2. Every new definition and theorem has a docstring citing its source (standard, chapter, equation).
3. The module guide `docs/<Module>/README.md` has a plain-English row for every new theorem.
4. The theorem network is regenerated (`docs/<Module>/network.md` and `.svg`).
5. Where a formula can be graphed, a figure in `docs/<Module>/figures/` illustrates the step and
   names the theorems it shows.
6. Esh has reviewed and accepted the step.

Status key: ✅ done · 🔜 next · ⬜ planned · ❓ open research question

## 1. NRCS Curve Number runoff (TR-55 Ch. 2, NEH 630 Ch. 10)

| Step | Content | Status |
|---|---|---|
| 1 | `S = 1000/CN − 10`: bounds, `S = 0 ⇔ CN = 100`, strictly decreasing, invertible | ✅ |
| 2 | `Ia = λS`, `Pe = P − Ia`, runoff `Q`: zero below `Ia`, positive above, non-negative | ✅ |
| 3 | Water balance `P = Ia + F + Q`; `F = Pe·S/(Pe+S)`; `0 ≤ F < S`; `Q < Pe`; `Q ≤ P` | ✅ |
| 4 | Derivation of `Q` from Mockus' proportionality hypothesis, and its converse | ✅ |
| 5 | Monotonicity: `Q` non-decreasing in `P` and in `CN`; `0 < dQ/dP < 1`; limits `F → S`, `Q/P → 1` as `P → ∞` | ✅ |
| 6 | Storm time series: `Σ ΔQᵢ = Q_total` (telescoping); `ΔQᵢ ≥ 0` for non-decreasing cumulative `P` | ✅ |
| 7 | `λ = 0.20` vs `0.05`: smaller λ gives more runoff; unique equivalent `S`, always in `(8/7·S, 4·S)`; Hawkins/Woodward `1.33·S^1.15` crosses `λ = 0.20` runoff once for CN ≤ 96 and overpredicts for CN ≥ 97 | ✅ |
| 7b | Area-weighted CN vs area-weighted runoff. Answer: runoff is convex in CN exactly for `P ≤ 10/(1+λ)` in (8.33 in at λ = 0.20), so the composite CN underestimates for any sub-areas (Jensen); the bound is sharp; every non-uniform watershed overestimates in large enough storms, with limit `(1+λ)(Σwᵢ Sᵢ − S(Σwᵢ CNᵢ))`. Open: that each watershed flips exactly once (numerical) | 🔜 (awaiting review) |

## 2. Time of concentration (TR-55 Ch. 3)

Sheet flow (kinematic form), shallow concentrated flow, channel flow (Manning), `Tc = Σ Tt`:
additivity, monotone in length, anti-monotone in slope. ⬜

## 3. Unit hydrograph (NEH 630 Ch. 16)

Derive the peak rate factor 484; discrete convolution is linear and conserves volume. ⬜

## 4. Stage–storage

Frustum and average-end-area volumes by integration; storage monotone in stage; unique inverse. ⬜

## 5. Weirs and orifices (HEC-22 Ch. 8, HDS-5)

Orifice and weir equations from Bernoulli; monotone in head. ⬜

## 6. Routing (NEH 630 Ch. 17, TR-20; Muskingum–Cunge)

Storage-indication: existence and uniqueness of each step's outflow, mass balance, peak
attenuation. Muskingum–Cunge: linearity, conservation, non-negative coefficients. ⬜

## Paper and website

Paper outline and website come after enough modules are done; both are Esh's decisions
(see [DECISIONS.md](DECISIONS.md)).
