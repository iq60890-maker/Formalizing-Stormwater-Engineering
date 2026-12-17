# Validation of the time of concentration formulas

Author: Eswar Chandra Pudur Vrushailapathi.

Each Lean definition was checked three ways: (1) against the equation as printed in the
standard, (2) by reproducing TR-55's worked Example 3-1 inside Lean, and (3) numerically against
the sheet and shallow flow rows of a real stormwater report built on TR-55 (Lakewood, NJ).

**Page numbers are not yet verified.** The NRCS site refuses automated downloads from this
build environment, so the equation numbers below are from the standard's published numbering
and still need checking against the PDFs.

## 1. Formulas and constants

| Formula | Lean | Source | Notes |
|---|---|---|---|
| `Tt = L / (3600 V)` | `Tt` | TR-55 Eq. 3-1 | hours, ft, ft/s |
| `Tc = Tt₁ + ⋯ + Ttₘ` | `TcSum`, `pathTc` | TR-55 Eq. 3-2 | |
| `Tt = 0.007 (nL)^0.8 / (P₂^0.5 s^0.4)` | `sheetTt` | TR-55 Eq. 3-3 | 1986 text: sheet flow < 300 ft; later NRCS guidance 100 ft. Not a hypothesis of any theorem |
| `V = 1.49 r^(2/3) s^(1/2) / n` | `manningV` | TR-55 Eq. 3-4 | `r = a / pw` |
| `V = 16.1345 √s` (unpaved) | `shallowVUnpaved` | TR-55 Appendix F, Eq. F-1 | Manning with n = 0.05, r = 0.4 ft |
| `V = 20.3282 √s` (paved) | `shallowVPaved` | TR-55 Appendix F, Eq. F-2 | Manning with n = 0.025, r = 0.2 ft |
| `L = ℓ^0.8 (S+1)^0.7 / (1900 Y^0.5)` | `lag` | NEH 630 Ch. 15, Eq. 15-4 | ℓ ft, Y percent, S in |
| `L = 0.6 Tc` | `lagTc` | NEH 630 Ch. 15, Eq. 15-3 | |
| `S = 1000/CN − 10` | `NRCS.S` | TR-55 Eq. 2-4 | Module 1 |

Proved checks on the constants: `unpaved_coeff_eq_manning_1486` and
`paved_coeff_eq_manning_1486` show that 16.1345 and 20.3282 are Manning's equation with the
stated n and r and the unit constant 1.486, to within 0.0001 ft/s. With 1.49 they would be
16.178 and 20.383 (`unpaved_coeff_with_149`, `paved_coeff_with_149`).

## 2. TR-55 Example 3-1 (Worksheet 3), proved in Lean

| Segment | Inputs | Lean (proved interval) | TR-55 prints |
|---|---|---|---|
| AB sheet | n = 0.24, L = 100 ft, P₂ = 3.6 in, s = 0.01 | 0.2958 to 0.2959 h | 0.30 h |
| BC shallow, unpaved | L = 1400 ft, s = 0.01 | V = 1.61345 ft/s; 0.2410 to 0.2411 h | 1.6 ft/s; 0.24 h |
| CD channel | a = 27 ft², pw = 28.2 ft, s = 0.005, n = 0.05, L = 7300 ft | V 2.0469 to 2.0471 ft/s; 0.9905 to 0.9908 h | 2.05 ft/s; 0.99 h |
| Watershed | | Tc 1.527 to 1.529 h | 1.53 h |

Theorems: `example31_sheet`, `example31_shallow`, `example31_channel_V`, `example31_channel`,
`example31_Tc` in `StormwaterLean/TimeOfConcentration/Example.lean`.

## 3. Real stormwater report (numerical, Python with the Lean formulas)

| Row | Inputs | Formula gives | Report prints |
|---|---|---|---|
| Sheet, woods | n = 0.40, L = 100, s = 0.0213, P₂ = 3.42 | 20.26 min | 20.3 min |
| Sheet, short grass | n = 0.15, L = 100, s = 0.0050, P₂ = 3.24 | 16.95 min | 17.0 min |
| Sheet, short grass | n = 0.15, L = 56, s = 0.0247, P₂ = 3.24 | 5.63 min | 5.6 min |
| Sheet, smooth | n = 0.011, L = 100, s = 0.0075, P₂ = 3.24 | 1.78 min | 1.8 min |
| Shallow, paved | L = 160, s = 0.0206 | 0.91 min | 0.9 min |

All rows agree to the printed precision.
