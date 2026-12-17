# Validation of the time of concentration formulas

Author: Eswar Chandra Pudur Vrushailapathi.

Each Lean definition was checked three ways: (1) against the equation as printed in the
standard, with page numbers, (2) by reproducing TR-55's worked Example 3-1 inside Lean, and
(3) numerically against the sheet and shallow flow rows of a real stormwater report that uses
TR-55 (Lakewood, NJ).

Editions checked: TR-55, Second Edition, June 1986 (210-VI-TR-55); NEH Part 630 Chapter 15,
**draft, October 2008** (210-VI-NEH). The equation numbers of the final NEH edition may differ
from the draft.

## 1. Formulas and constants

| Formula | Lean | Source, page | Matches | Notes |
|---|---|---|---|---|
| `Tt = L / (3600 V)` | `Tt` | TR-55 Eq. 3-1, p. 3-1; NEH Eq. 15-7, p. 15-4 | yes | hours, ft, ft/s |
| `Tc = Tt₁ + ⋯ + Ttₘ` | `TcSum`, `pathTc` | TR-55 Eq. 3-2, p. 3-1; NEH Eq. 15-6, p. 15-4 | yes | |
| `Tt = 0.007 (nL)^0.8 / (P₂^0.5 s^0.4)` | `sheetTt` | TR-55 Eq. 3-3, p. 3-3; NEH Eq. 15-8, p. 15-4 | yes | TR-55: "less than 300 feet" (p. 3-3, limitations p. 3-4); NEH: sheet flow ends after about 100 ft (p. 15-5). Not a hypothesis of any theorem |
| Sheet flow n values | Example 3-1 uses 0.24 | TR-55 Table 3-1, p. 3-3; NEH Table 15-1, p. 15-4 | yes | dense grasses 0.24 |
| `V = 1.49 r^(2/3) s^(1/2) / n` | `manningV` | TR-55 Eq. 3-4, p. 3-4; NEH Eq. 15-9, p. 15-5 | yes | `r = a / pw` |
| `V = 16.1345 √s` (unpaved) | `shallowVUnpaved` | TR-55 Appendix F, p. F-1 (unnumbered); NEH Table 15-2, p. 15-5 ("grass waterway") | yes | TR-55: n = 0.05, r = 0.4 |
| `V = 20.3282 √s` (paved) | `shallowVPaved` | TR-55 Appendix F, p. F-1 (unnumbered); NEH Table 15-2, p. 15-5 | yes | TR-55: n = 0.025, r = 0.2. NEH prints 20.328 |
| `L = ℓ^0.8 (S+1)^0.7 / (1900 Y^0.5)` | `lag` | NEH Eq. 15-3a, p. 15-3 | yes | ℓ ft, Y percent, S in |
| `Tc = ℓ^0.8 (S+1)^0.7 / (1140 Y^0.5)` | `lagTc_eq` (theorem) | NEH Eq. 15-3b, p. 15-3 | yes, proved from 15-3a and 15-2 | |
| `L = 0.6 Tc` | `lagTc` | NEH Eq. 15-2, p. 15-2 | yes | |
| `S = 1000/cn′ − 10` | `NRCS.S` | NEH p. 15-3; TR-55 Eq. 2-4 | yes | NEH: CN below 50 or above 95 should not be used (p. 15-4); the theorems hold for all 0 < CN ≤ 100 |

Corrections made after reading the PDFs: the NEH lag equation is 15-3a, not 15-4, and
`L = 0.6 Tc` is 15-2, not 15-3. TR-55's Appendix F equations have no numbers, so the earlier
labels "F-1" and "F-2" were wrong; F-1 is the page number. The formulas themselves were correct.

Proved checks on the constants: `unpaved_coeff_eq_manning_1486` and
`paved_coeff_eq_manning_1486` show that 16.1345 and 20.3282 are Manning's equation with the
stated n and r and the unit constant 1.486, to within 0.0001 ft/s. With 1.49 they would be
16.178 and 20.383 (`unpaved_coeff_with_149`, `paved_coeff_with_149`).

## 2. TR-55 Example 3-1 (p. 3-4) and Worksheet 3 (Figure 3-2, p. 3-5), proved in Lean

| Segment | Inputs | Lean (proved interval) | TR-55 prints |
|---|---|---|---|
| AB sheet | dense grass n = 0.24, L = 100 ft, P₂ = 3.6 in, s = 0.01 | 0.2958 to 0.2959 h | 0.30 h |
| BC shallow, unpaved | L = 1400 ft, s = 0.01 | V = 1.61345 ft/s; 0.2410 to 0.2411 h | 1.6 ft/s; 0.24 h |
| CD channel | a = 27 ft², pw = 28.2 ft, s = 0.005, n = 0.05, L = 7300 ft | V 2.0469 to 2.0471 ft/s; 0.9905 to 0.9908 h | r = 0.957; 2.05 ft/s; 0.99 h |
| Watershed | | Tc 1.527 to 1.529 h | 1.53 h |

All inputs were checked against the PDF. Theorems: `example31_sheet`, `example31_shallow`,
`example31_channel_V`, `example31_channel`, `example31_Tc` in
`StormwaterLean/TimeOfConcentration/Example.lean`.

## 3. Real stormwater report (numerical, Python with the Lean formulas)

| Row | Inputs | Formula gives | Report prints |
|---|---|---|---|
| Sheet, woods | n = 0.40, L = 100, s = 0.0213, P₂ = 3.42 | 20.26 min | 20.3 min |
| Sheet, short grass | n = 0.15, L = 100, s = 0.0050, P₂ = 3.24 | 16.95 min | 17.0 min |
| Sheet, short grass | n = 0.15, L = 56, s = 0.0247, P₂ = 3.24 | 5.63 min | 5.6 min |
| Sheet, smooth | n = 0.011, L = 100, s = 0.0075, P₂ = 3.24 | 1.78 min | 1.8 min |
| Shallow, paved | L = 160, s = 0.0206 | 0.91 min | 0.9 min |

All rows agree to the printed precision.
