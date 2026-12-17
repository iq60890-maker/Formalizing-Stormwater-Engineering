# Roadmap

One step per working session. A step is **done** when all of these hold:

1. The Lean file builds and `scripts/check.sh` passes (no `sorry`/`admit`, axiom audit clean).
2. Every new definition and theorem has a docstring citing its source (standard, chapter, equation).
3. The module guide `docs/<Module>/README.md` has a plain-English row for every new theorem.
4. The theorem network is regenerated (`docs/<Module>/network.md` and the step pictures
   `network_<Step>.png`).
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

## 2. Time of concentration (TR-55 Ch. 3, NEH 630 Ch. 15)

| Step | Content | Status |
|---|---|---|
| 1 | `Tt = L/(3600 V)`, `Tc = Σ Tt`: additivity, order-independence, monotonicity, velocity bracket | ✅ |
| 2 | Sheet flow Eq. 3-3: positivity, monotone in n, L, P₂, s; exact exponents; depends on n, s only via n/√s; strictly subadditive in L (k pieces ⇒ ×k^0.2) | ✅ |
| 2b | Kinematic wave + Manning: `tₑ = ∫ dx/c = (L/α)^0.6 / i^0.4`, derived by integration | ✅ |
| 3 | Manning Eq. 3-4, shallow flow (Appendix F constants = Manning with 1.486), whole-path `Tc`; slope elasticity of any path between −0.5 and −0.4 | ✅ |
| 4 | Lag method Eqs. 15-2, 15-3a/b with Module 1's `S(CN)`: higher CN ⇒ shorter Tc; CN = 100 floor | ✅ |
| 5 | Lag vs segment method: slope cancels against shallow/channel flow, length cancels against sheet flow; agreement length `ℓ* = (6K/19)^5 (S+1)^3.5`; unique agreement CN | ✅ |
| check | TR-55 Example 3-1 (Worksheet 3) reproduced from the definitions to the printed precision | ✅ |

## 3. Unit hydrograph (NEH 630 Ch. 16)

| Step | Content | Status |
|---|---|---|
| 1 | Triangular UH: volume by integration (16A-1), `qp = 2Q/(Tp+Tr)`, `K`, `645.33 = 1936/3`, `PRF = 484` exactly for a 3/8 rising-limb share; 483.4 from `Tr = 1.67 Tp`; PRF decreasing in `Tr/Tp`, below 1290.67 | 🔜 (awaiting review) |
| 2 | `Tp = ΔD/2 + L`, `L = 0.6 Tc`: `ΔD = (2/15) Tc` (NEH 0.133), `Tp = (2/3) Tc`, `ΔD = 0.2 Tp`; positive `ΔD` needs inflection beyond `5/3 Tp`; `ΔD ≤ 0.25 Tp ⇔ ΔD ≤ (2/7) L`; higher CN ⇒ higher peak (Module 2) | 🔜 (awaiting review) |
| 3 | Convolution: superposition, proportionality, invariance, impulse response, non-negativity, peak bound, finite length, volume conservation; flood volume = `645.33 · A · Q(P)` with Module 1's increments | 🔜 (awaiting review) |
| 4 | Table 16-1 and Eq. 16-2 (PRF of the table 483.05); gamma Eq. 16-1 peaks at `t = Tp` with `q = qp` for every `m` | 🔜 (awaiting review) |
| check | Example 16-1: 43 of 46 flood ordinates exact when rounded, all within 1 ft³/s; peak 2,356 ft³/s at 6.3 h; Figure 16-2 peaks (C2 printed 988, formula 968) | 🔜 (awaiting review) |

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
