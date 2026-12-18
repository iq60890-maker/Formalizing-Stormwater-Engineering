# Roadmap

One step per working session. A step is **done** when all of these hold:

1. The Lean file builds and `scripts/check.sh` passes (no `sorry`/`admit`, axiom audit clean).
2. Every new definition and theorem has a docstring citing its source (standard, chapter, equation).
3. The module guide `docs/<Module>/README.md` has a plain-English row for every new theorem.
4. The theorem network is regenerated (`docs/<Module>/network.md` and the step pictures
   `network_<Step>.png`).
5. Where a formula can be graphed, a figure in `docs/<Module>/figures/` illustrates the step and
   names the theorems it shows.
6. Eswar Chandra Pudur Vrushailapathi has reviewed and accepted the step.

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

## 4. Stage–storage (NEH 630 Ch. 17, NEH 650 Ch. 11, NEH 631 Subpart X)

| Step | Content | Status |
|---|---|---|
| 1 | Storage `V = ∫ A dz`: layers add up, non-negative, strictly increasing in stage, `dV/dh = A`, continuous, bracketed by bottom/top area for ponds widening upward; unique stage for each storage; power-law pond `V = A D/(k+1)`, the NRCS 0.4 rule exact iff `k = 3/2` | 🔜 (awaiting review) |
| 2 | Average end area and the NEH 630 table: exact for linear area, never low for convex area, never high for concave area; accumulated column non-decreasing; table = storage of the linearly interpolated pond | 🔜 (awaiting review) |
| 3 | Prismoidal formula exact for cubic areas (Simpson); sloped rectangular pond `V = LWD + (Lq + Wp) D²/2 + pq D³/3`; average end area overestimates it by `pq D³/6` | 🔜 (awaiting review) |
| 4 | Frustum (conic) formula exact when `√A` is linear in stage, derived from Step 3; average end area − frustum `= d(√A₁ − √A₂)²/6`; at most 50 % (cone); splitting a layer leaves the frustum total unchanged; `n` equal layers ⇒ error `d(s₂ − s₁)²/(6n²)` | 🔜 (awaiting review) |
| check | NEH 630 Table 17-1: every printed value of columns 3–6 reproduced, total exactly 3,994.01 acre-ft; NEH 650 excavated pond: prismoidal = exact 107,904 ft³ (printed 3,996 yd³), printed sum 59,952 is a typo for 53,952; 0.4-rule example 16.0 ac-ft | 🔜 (awaiting review) |

## 5. Weirs and orifices (NEH 650 Ch. 3, NEH 630 Ch. 17)

HEC-22 and HDS-5 were not reachable from the build sandbox; this module uses the NRCS sources.

| Step | Content | Status |
|---|---|---|
| 1 | Orifice: Bernoulli to `v = √(2gh)` (unique non-negative root), `Q = C_d a √(2gh)` with `C_d = C_c C_v`; zero at zero head, strictly increasing, continuous, `Q(4h) = 2Q(h)`; unique head `Q²/(2g C_d² a²)`; submerged orifice | ✅ |
| 2 | Weir by integrating orifice strips: `C_w = (2/3) C_d √(2g)`, 3.33 ⇔ `C_d ≈ 0.6224`, 3.1 ⇔ 0.5794; monotone, `k^{3/2}` scaling; contracted formula = eq. 3-26 with N = 2, rises only up to `H = 3L`, zero at `5L`; eq. 3-29 is the exact strip integral with approach velocity and lies between eqs. 3-25 and 3-27; V-notch `(8/15) C_d √(2g) tan(θ/2) H^{5/2}`; 2.52 `H^{2.47}` below the 5/2 law exactly for `H > 1` ft | ✅ |
| 3 | Villemonte eq. 3-28: factor in [0, 1], 1 at no tailwater, 0 at equal levels, strictly decreasing; unique 10 % ratio, between 0.38 and 0.40 (factor at 0.4 is below 0.9) | ✅ |
| 4 | Control = smaller of weir and orifice capacity: monotone and continuous (no jump at the control change); riser changes control exactly once, at `h* = C_d a √(2g)/(C_w L)`; stages add monotonically; two-stage rule with conduit cap | ✅ |
| check | EFH gabion drop structure: 88 and 77 cfs reproduced (unrounded free flow gives 76); NEH 630 Table 17-10: every total reproduced by the min rule, control changes at 585 and 588.5 ft as the text says | ✅ |

## 6. Routing (NEH 630 Ch. 17: storage-indication, Muskingum, Muskingum-Cunge)

Convex and Modified Att-Kin routing are described in NEH 630 Ch. 17 without equations, so they
are not formalized. FHWA sources were not reachable from the build sandbox.

| Step | Content | Status |
|---|---|---|
| 1 | Continuity eqs. 17-1 to 17-3: same statement in three forms; exact mass balance over a storm (telescoping); storage-indication `S/Δt + O/2` strictly increasing, so each step has exactly one outflow (IVT); handbook rule "negative outflow when `Δt > 2S/O`" proved, and equal to the working curve lying right of the line of equal values | 🔜 (awaiting review) |
| 2 | Level pool: outflow rises iff average outflow < average inflow; peak attenuation (outflow never exceeds the inflow peak, given `S/Δt − O/2` non-decreasing); outflow stays below inflow on the rising limb; continuous form: the outflow peak lies on the inflow curve, so it is on the falling limb | 🔜 (awaiting review) |
| 3 | Muskingum: eq. 17-7 derived from eqs. 17-5 and 17-6 (unique outflow); coefficients sum to 1; all non-negative iff `2|X| ≤ Δt/K ≤ 2(1 − X)`; superposition; non-negative outflow and peak bound; volume conserved; `X = 0` is the linear reservoir (= storage-indication with `S = KO`, `C₃ ≥ 0 ⇔ Δt ≤ 2K`); `X = ½`, `Δt = K` is pure translation | 🔜 (awaiting review) |
| 4 | Muskingum-Cunge: `c = dQ/dA = mQ/A = mV` from `Q = xA^m` (wide channel `m = 5/3`); wave faster than water iff `m > 1`; `K = (Δx/V)/m`; kinematic wave `∂Q/∂t + c ∂Q/∂x = 0` and its travelling solution; eq. 17-20 ⇔ equal diffusivities (17-19); `X < ½`, `X ≥ 0 ⇔ Δx ≥ Q/(TSc)`, increasing in `Δx`; `Dg = 1 − 2X`, `Cg = Δt/K`; coefficients in `Cg, Dg`, all non-negative iff `|1 − Dg| ≤ Cg ≤ 1 + Dg`; `e^{2.3Cg}` limit increasing | 🔜 (awaiting review) |
| check | Example 17-1 (channel): column 4 exact in 14 of 18 rows (others off by 1); outflow read from the working curve in 16 of 18 (others within 1); peak 3,827 < 5,000, on the falling limb. Example 17-2 (reservoir): column 4 exact in 28 of 32 rows (others within 2); outflow in 33 of 35 (others within 1); curve changes use unrounded outflow; peak 364 where inflow crosses; peak storage 646.4, elevation 589.9, 1,282 acre-ft. Example 17-4 (Muskingum-Cunge): c, Δx, X, K, C₀–C₃, Cg, Dg reproduced; Dg below the limit; all 36 outflows within 0.0065 of eq. 17-7; peak 645.72 < 684.18 | 🔜 (awaiting review) |

## Whole-project network

Whole-project network: one connected graph of every method, formula, assumption and theorem
across all modules, built after Module 6 (requested by Eswar Chandra Pudur Vrushailapathi). ⬜

## Full coverage phase

Full coverage phase: formalize all remaining NRCS chapters (NEH 630, TR-55). ⬜

## Paper and website

Paper outline and website come after enough modules are done; both are decisions for Eswar Chandra Pudur Vrushailapathi
(see [DECISIONS.md](DECISIONS.md)).
