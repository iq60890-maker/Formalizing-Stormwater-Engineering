# Validation of the unit hydrograph formulas

Author: Eswar Chandra Pudur Vrushailapathi.

Edition checked: NEH Part 630 Chapter 16, Hydrographs (210-VI-NEH, March 2007), downloaded from
directives.nrcs.usda.gov. Every formula and every number below was read from that PDF.

## 1. Formulas and constants

| Formula | Lean | Source, page | Matches |
|---|---|---|---|
| Principles of invariance and superposition (with proportionality) | `conv_delay`, `conv_add_left`, `conv_smul_left` | §630.1602, p. 16-2 | yes |
| Table 16-1, `q/qp` at `t/Tp` | `duhRatios` (0.1 spacing, from Table 16-2 col. 3) | p. 16-4; p. 16-9 | yes, every value |
| Gamma equation `q/qp = e^m (t/Tp)^m e^(−m t/Tp)` | `gammaDUH` | Eq. 16-1, p. 16-14 | yes |
| `PRF = 645.33 / (Σ DUH coordinates × ΔT)` | `prfOfArea` | Eq. 16-2, p. 16-15 | yes |
| `Q = qp Tp/2 + qp Tr/2 = qp/2 (Tp + Tr)` | `tri_volume` (theorem, by integration) | Eq. 16A-1, p. 16A-1 | yes |
| `qp = 2Q / (Tp + Tr)` | `peak_of_volume` | Eq. 16A-2, p. 16A-1 | yes |
| `Tb = 1.00/0.375 = 2.67`, `Tr = 1.67 Tp` | `timeBase_of_fraction`, `fraction_38_iff` | p. 16A-1 | yes; exact value `5/3` |
| `K = 2 / (1 + Tr/Tp)` | `K` | Eq. 16A-3, p. 16A-2 | yes |
| `qp = K Q / Tp` | `peak_eq_K` | Eq. 16A-4, p. 16A-2 | yes |
| `qp = 645.33 K A Q / Tp` | `peak_rate_equation` | Eq. 16A-5, p. 16A-2 | yes; `645.33 = 1936/3` |
| `qp = 484 A Q / Tp` | `peak484`, `prf_484` | Eq. 16A-6, p. 16A-2 | yes |
| `Tp = ΔD/2 + L` | `timeToPeak` | Eq. 16A-7, p. 16A-2 | yes |
| `qp = 484 A Q / (ΔD/2 + L)` | `peak484_lag` | Eq. 16A-8, p. 16A-2 | yes |
| `qp = 484 A Q / (ΔD/2 + 0.6 Tc)` | `peak484_Tc` | Eq. 16A-9, p. 16A-2 | yes |
| `Tc + ΔD = 1.7 Tp` | hypothesis of `dD_eq_of_17` | Eq. 16A-10, p. 16A-3 | yes |
| `ΔD/2 + 0.6 Tc = Tp` | `timeToPeakTc` | Eq. 16A-11, p. 16A-3 | yes |
| `0.15 ΔD = 0.02 Tc`, `ΔD = 0.133 Tc` | `dD_eq_of_17` | Eqs. 16A-12, 16A-13, p. 16A-3 | yes; exact value `2/15` |
| `ΔD = 0.2 Tp`; `ΔD` no greater than `0.25 Tp` | `dD_eq_02_Tp`, `dD_limit_iff` | p. 16A-3 | yes |
| `L = 0.6 Tc` | `timeToPeakTc`, Module 2's `Tc.lag_eq_mul_lagTc` | p. 16A-2 (citing Ch. 15) | yes |
| Volume check: Σ ordinates × ΔD | `volume` | Example 16-1, Steps 3 and 10, pp. 16-8, 16-13 | yes |

## 2. Example 16-1 (pp. 16-7 to 16-13), proved in Lean

Inputs: 4.6 mi², `Tc = 2.3 h`, CN 85, ARC II; unit hydrograph ordinates from Table 16-4(a),
column 2; runoff increments from Table 16-3, column 4.

| Quantity | Lean | NEH prints |
|---|---|---|
| `ΔD` | `0.133 × 2.3 = 0.3059`; exact rule 0.3067 | 0.306, use 0.3 h |
| `Tp` | 1.53 h exactly | 1.53 h |
| `qp` | 1455.1–1455.2 ft³/s | 1,455 ft³/s |
| Σ unit hydrograph ordinates | 9914 | 9,914 |
| Unit hydrograph volume | 2974.2 vs. exact 2968.5–2968.6 ft³/s·h | 2,974 vs. 2,969 |
| Accumulated runoff, Table 16-3 | Module 1's `Q` rounds to the printed value in 20 of 21 rows | at 4.08 in: Lean 2.53, NEH 2.54 |
| Flood ordinates, Table 16-4(d) | 43 of 46 equal the exact convolution rounded; all 46 within 1 ft³/s | 3 are one lower: 320, 232, 34 vs. exact 320.59, 232.60, 34.54 |
| Peak | 2356.15 ft³/s at 6.3 h | 2,356 ft³/s at 6.3 h |
| Σ flood ordinates | exact 33410.18 = 3.37 × 9914 | 33,409 (sum of rounded values) |
| Flood volume | 10023.054 ft³/s·h | 10,022.7 ft³/s·h |

## 3. Figure 16-2 (pp. 16-5, 16-6)

| Area | Inputs | Lean | NEH prints |
|---|---|---|---|
| A | 4.6 mi², Tc 2.3, ΔD 0.3 | Tp 1.53, qp 1455.1–1455.2 | Tp 1.53, qp 1455 |
| B | 4.6 mi², Tc 6.0, ΔD 0.8 | Tp 4.0, qp 556.5–556.7 | Tp 4.0, qp 557 |
| C1 | 2.6 mi², Tc 6.0, ΔD 0.8 | Tp 4.0, qp 314.5–314.7 | Tp 4.0, qp 315 |
| C2 | 2.0 mi², Tc 1.5, ΔD 0.2 | Tp 1.0, qp 968 exactly | Tp 1.0, **qp 988** |

Theorems: `example161_*`, `fig162_B_C1`, `fig162_C2` in `StormwaterLean/UnitHydrograph/Example.lean`.
