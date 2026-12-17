# Validation of the stage–storage formulas

Author: Eswar Chandra Pudur Vrushailapathi.

Editions checked, all downloaded from directives.nrcs.usda.gov and read from the PDF:

- NEH Part 630, Chapter 17, Flood Routing (210-VI-NEH, Amend. 69, April 2014).
- NEH Part 650, Chapter 11, Ponds and Reservoirs (210-650-H, 2nd Ed., Feb 2021).
- NEH Part 631, Subpart X, Sediment Deposition (August 2024).

FHWA HEC-22 (Chapter 8, detention storage) was not reachable from the build sandbox, so none
of its equation numbers are cited here.

## 1. Formulas

| Formula | Lean | Source, page | Matches |
|---|---|---|---|
| Elevation–storage from contour areas; accumulate storage increments | `storage`, `storage_add`, `accumulated` | NEH 630 §630.1702(a), Steps 1–6, p. 17-5 | yes |
| Average area × depth increment (Table 17-1, columns 3–5) | `avgEndArea`, `increment` | NEH 630 Table 17-1, p. 17-5; Table 17-9, p. 17-18 | yes |
| Capacity ≈ 0.4 × surface area × maximum depth | `powerLaw_factor`, `factor_eq_04_iff` | NEH 650 §650.1103 E(1)(iii), p. 650-11.20 | yes; exact for area ∝ depth^1.5 |
| "Average end-area method" for more accuracy | `avgEndArea` | NEH 650 §650.1103 E(2), p. 650-11.20 | yes |
| Prismoidal formula `V = (A + 4B + C)/6 × D/27` (yd³) | `prismoidal` (in ft³; /27 in `efh_cuyd`) | NEH 650 §650.1117 C(2), p. 650-11.83 | yes |
| Modified prismoidal equation `V = L/3 (A_l + √(A_l A_u) + A_u)`, applied layer by layer and summed | `frustum` | NEH 631 §631X.5(B)(6)–(7), p. 35 | yes; this is the frustum formula |

## 2. NEH 630 Table 17-1 (p. 17-5), proved in Lean

Inputs: columns 1 and 2 as printed. Every printed number in columns 3–6 is reproduced
(`t171_col3` to `t171_col6`, to the two printed decimals).

| Elevation (ft) | Area (acres) | Column 5, Lean exact | NEH prints | Column 6, Lean exact | NEH prints |
|---|---|---|---|---|---|
| 570 | 0 | | | 0 | 0.00 |
| 572 | 9.64 | 9.64 | 9.64 | 9.64 | 9.64 |
| 574 | 27.09 | 36.73 | 36.73 | 46.37 | 46.37 |
| 576 | 54.5 | 81.59 | 81.59 | 127.96 | 127.96 |
| 580 | 88.75 | 286.5 | 286.50 | 414.46 | 414.46 |
| 585 | 124.59 | 533.35 | 533.35 | 947.81 | 947.81 |
| 590 | 182.6 | 767.975 | 767.98 | 1,715.785 | 1,715.79 |
| 595 | 228.67 | 1,028.175 | 1,028.18 | 2,743.96 | 2,743.96 |
| 600 | 271.35 | 1,250.05 | 1,250.05 | 3,994.01 | 3,994.01 |

Notes:
- NEH accumulated unrounded increments (`t171_unrounded`): adding the printed 1,715.79 and
  1,028.18 would give 2,743.97, but the exact running total is 2,743.96, as printed.
- The bottom layer starts from zero area. If it is cone-shaped, its volume is 6.43 acre-ft and
  the printed 9.64 is exactly 1.5 times that (`t171_first_layer`).
- The frustum (conic) formula on the same contours gives 3,974.17 acre-ft at 600 ft (computed
  in `scripts/plots/storage.py`); Lean proves it is below 3,994.01 (`t171_frustum_total_lt`).

## 3. NEH 650 excavated pond (pp. 650-11.82 to 650-11.83), proved in Lean

Inputs: depth 12 ft, bottom 100 ft × 40 ft, ramp end 4:1, other slopes 2:1.

| Quantity | Lean | NEH prints | Matches |
|---|---|---|---|
| Top 172 × 88 ft, `A` | 15,136 ft² (`efh_areas`) | 15,136 | yes |
| Mid 136 × 64 ft, `4B` | 34,816 ft² | 34,816 | yes |
| Bottom 40 × 100 ft, `C` | 4,000 ft² | 4,000 | yes |
| `A + 4B + C` | 53,952 ft² (`efh_sum`) | 59,952, then 53,952 in the next line | typo in the first |
| `V` | 107,904 ft³ = 3,996.4 yd³ (`efh_volume`, `efh_cuyd`) | 3,996 yd³ (or 4,000) | yes |
| Exact? | prismoidal = integral (`basin_prismoidal`) | "with enough accuracy" | exact for this pond |
| Average end area instead | 114,816 ft³, 6,912 ft³ (6.4 %) high (`efh_avgEndArea`) | not given | |
| Storage, acre-ft | 2.477 exact; 4,000 × 0.00062 = 2.48 (`efh_acft`) | 2.48 | yes |
| yd³ → gallons | 201.97 (`efh_units`) | 202.0 | yes |

The example says the pond is "shown in figure 11-71"; in this edition figure 11-71 is the
construction check notes.

## 4. NEH 650 0.4 rule (p. 650-11.20)

| Quantity | Lean | NEH prints | Matches |
|---|---|---|---|
| `0.4 × 12.5 × 3.2` | 16 (`efh_rule04`) | 16.0 ac-ft | yes |
| 1 acre-foot in US gallons | 325,851.4 (`gal_per_acft`) | 325,857 | off by about 6 gallons |
