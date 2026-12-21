# Validation of the weir and orifice formulas

Author: Eswar Chandra Pudur Vrushailapathi.

Editions checked, both downloaded from directives.nrcs.usda.gov and read from the PDF (the
equations were read from the rendered pages, since text extraction drops them):

- NEH Part 650, Engineering Field Handbook, Chapter 3, Hydraulics (210-650-H, 2nd Ed., July 2022).
- NEH Part 630, Chapter 17, Flood Routing (210-VI-NEH, Amend. 69, April 2014).

FHWA HEC-22 (Chapter 8) and HDS-5 were not reachable from the build sandbox
(www.fhwa.dot.gov is blocked there), so none of their equations are cited here.

## 1. Formulas

| Formula | Lean | Source, page | Matches |
|---|---|---|---|
| Bernoulli to vena contracta, solved for `v₂` | `bernoulli_velocity` | EFH 650.0307 D(1)–(2), p. 650-3.57 | yes |
| `v = √(2g(h − h₁))`, `v_t = √(2gh)` | `velocity_free_discharge`, `torricelli` | D(3)–(4), p. 650-3.57 | yes |
| `v = C_v √(2gh)` (eq. 3-32), `C_c = a₂/a`, `Q = C_c a C_v √(2gh)` | `orificeQ_of_coefficients` | E(1)–(3), p. 650-3.57 | yes |
| `Q = C_d a √(2gh)` (eq. 3-33) | `orificeQ` | E(4), p. 650-3.57 | yes |
| Submerged orifice: same equation | `submergedQ` | F(2), p. 650-3.58 | yes; head taken as the level difference |
| `Q_w = C_w L_w H_w^{3/2}` (eq. 3-25) | `weirQ` | 650.0306 F(1), p. 650-3.48 | yes |
| `L_e = L_w − 0.1 N H` (eq. 3-26) | `effLength` | G(2), p. 650-3.48 | yes |
| `Q_w = C_w L_w (H_w + v²/2g)^{3/2}` (eq. 3-27) | `weirQApproach` | H, p. 650-3.49 | yes |
| `Q_sub/Q_free = (1 − (H₂/H₁)^{3/2})^{0.385}` (eq. 3-28) | `villemonte` | J(1), p. 650-3.49 | yes |
| `Q = 3.33 H_w^{3/2}(L − 0.2 H_w)` | `contractedQ` | K(3)(ii), p. 650-3.51 | yes; equals eq. 3-26 with N = 2 (`contractedQ_eq`) |
| `Q_w = 3.33 L_w H_w^{3/2}` | `weirQ 3.33` | K(4)(iii), p. 650-3.52 | yes |
| `Q_w = 3.33 L_w ((H_w + h_v)^{3/2} − h_v^{3/2})` (eq. 3-29) | `weirQApproachFull` | K(4)(iv), p. 650-3.52 | yes; with general `C_w` |
| `Q_w = 2.52 H_w^{2.47}` (eq. 3-31) | `vnotchEFH` | K(4)(iii), p. 650-3.55 | yes |
| `Q = a √(2gH/(1 + K_m + K_p L))` (eq. 3-12); drop-inlet example "= 63 ft³/s" | `pipeQ`, `efh_drop_inlet` | 650.0304 H(4)–(5), pp. 650-3.20 to 3.21 | yes; 62.5 < Q < 62.7 |
| Weir and orifice columns combined by control | `control`, `twoStage` | NEH 630 Table 17-10 and text, pp. 17-19 to 17-20 | rule stated in Lean; checked row by row below |

The Cipolletti weir (eq. 3-30, `3.367 L H^{3/2}`) is eq. 3-25 with `C_w = 3.367`, so all of
Step 2's weir theorems apply to it unchanged; it has no separate declaration.

## 2. EFH gabion drop structure (pp. 650-3.52 to 650-3.54)

Inputs as printed: 10-ft crest, `C_w = 3.1`, upstream head 2 ft, downstream head 0.9 ft.

| Quantity | Lean | Lean value | EFH prints |
|---|---|---|---|
| Free flow `3.1 · 10 · 2^{3/2}` | `gabion_free_eq`, `gabion_free` | `62√2`, in (87.68, 87.69) | 88 ft³/s |
| Submergence ratio | `gabion_ratio` | 0.45 | 0.45 |
| Villemonte factor at 0.45 | `villemonte_045_bounds` | in (0.870, 0.871) | 0.875 (read from Fig. 3-48) |
| Submerged flow, 88 × factor | `gabion_submerged_printed` | in (76.56, 76.65) | 77 cfs |
| Submerged flow, `62√2` × factor | `gabion_submerged_exact` | in (76.28, 76.38) | (not printed) |

Both of the handbook's numbers are reproduced. Two points noted, not investigated further:

- The handbook rounds the free flow to 88 before multiplying. Without that rounding the
  submerged flow prints as 76, not 77.
- The graphical reading 0.875 is above the equation's 0.8708; it still gives 77.
- The graphical step reads "For H1/H2=0.45"; the ratio used is H₂/H₁ = 0.9/2.

## 3. NEH 630 Table 17-10 (p. 17-20), all 23 rows

Rule: stage 1 passes `min(weir #1, orifice #1)`; with stage 2 active the total is
`min(stage 1 + weir #2, orifice #2)`.

| Elevation (ft) | Weir #1 | Orifice #1 | Weir #2 | Orifice #2 | Rule gives | Printed total | Lean |
|---|---|---|---|---|---|---|---|
| 580.0–582.7 | 0.0–45.8 | | | | weir #1 | same | (only one column printed) |
| 583.2 | 60.3 | 0.0 | | | 60.3 | 60.3 | `t1710_onset` |
| 583.7 | 75.3 | 89.5 | | | 75.3 | 75.3 | `t1710_stage1` |
| 584.2 | 92.8 | 101.0 | | | 92.8 | 92.8 | `t1710_stage1`, `t1710_switch1` |
| 585.0 | 122.6 | 114.6 | | | 114.6 | 114.6 | `t1710_stage1`, `t1710_switch1` |
| 586.0 | 162.0 | 133.0 | | | 133.0 | 133.0 | `t1710_stage1` |
| 587.0 | 206.0 | 149.0 | 0.0 | 0.0 | 149.0 | 149.0 | `t1710_onset` |
| 587.5 | | 159.0 | 44.6 | 343.0 | 203.6 | 203.6 | `t1710_stage2` |
| 588.0 | | 163.0 | 126.0 | 347.0 | 289.0 | 289.0 | `t1710_stage2`, `t1710_switch2` |
| 588.5 | | 170.0 | 232.0 | 353.0 | 353.0 | 353.0 | `t1710_stage2`, `t1710_switch2` |
| 589.0 | | 176.0 | 357.0 | 357.0 | 357.0 | 357.0 | `t1710_stage2` |
| 589.5 | | 182.0 | 499.0 | 361.0 | 361.0 | 361.0 | `t1710_stage2` |
| 590.0 | | | 656.0 | 365.0 | 365.0 | 365.0 | `t1710_conduit` |
| 590.2 | | | 722.0 | 367.0 | 367.0 | 367.0 | `t1710_conduit` |
| 591.0–600.0 | | | | 374.0–432.0 | orifice #2 | same | (only one column printed) |

Every printed total is reproduced, and the two control changes fall where the text puts them
(585 and 588.5 ft). The total column is non-decreasing (`t1710_total_monotone`). One point noted:
the 0.0 at the first row of each orifice column (583.2 and 587.0 ft) marks where that column
starts; read as a capacity, the min rule would give a total of 0 (`t1710_onset`). The handbook
says the columns came from spillway capacity charts (Brater and King 1982), which were not
checked here. Taking the first-stage crest at 580.0 ft (where weir #1 is 0), weir #1 divided by
`(elevation − 580)^{3/2}` rises from 7.0 to 11.1 down the column, so that column is not a single
constant-coefficient weir equation.
