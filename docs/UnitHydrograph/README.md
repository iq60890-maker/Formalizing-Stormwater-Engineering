# Unit hydrograph in plain English

Author: Eswar Chandra Pudur Vrushailapathi.

Lean folder: `StormwaterLean/UnitHydrograph/`.
Source: USDA-NRCS, National Engineering Handbook Part 630, **Chapter 16, Hydrographs**
(210-VI-NEH, March 2007): sections 630.1602–630.1604, Example 16-1, Tables 16-1 to 16-5,
Eqs. 16-1, 16-2, and Appendix 16A, Eqs. 16A-1 to 16A-13. Page numbers are given in each
Lean docstring and in [VALIDATION.md](VALIDATION.md).

**Units (as in NEH 630):** time in hours, runoff depth in inches, drainage area in square
miles, discharge in ft³/s. Only the constants 645.33 and 484 are unit-specific; the volume,
shape, timing and convolution theorems hold in any consistent units.

A unit hydrograph is the outflow from a watershed for exactly 1 inch of runoff produced in a
short, fixed time `ΔD`. NRCS builds it from two numbers, the drainage area and the time of
concentration, by scaling a standard dimensionless shape. A storm's flood hydrograph is then
the sum of copies of the unit hydrograph, one per time step, each scaled by that step's
runoff depth (the "strip of paper" method of Example 16-1).

| File | Step | Content |
|---|---|---|
| `Triangular.lean` | 1 | The triangular unit hydrograph: volume by integration, the shape factor `K`, the conversion 645.33 and the peak rate factor 484 |
| `Timing.lean` | 2 | Time to peak, lag, unit duration: `Tp = ΔD/2 + L`, `ΔD = 0.133 Tc`, the 0.25 Tp limit, links to Module 2 |
| `Convolution.lean` | 3 | The flood hydrograph by convolution: superposition, invariance, volume conservation, links to Module 1 |
| `Dimensionless.lean` | 4 | The curvilinear table (Table 16-1), the peak rate factor from coordinates (Eq. 16-2), the gamma equation (Eq. 16-1) |
| `Example.lean` | check | NEH Example 16-1 and Figure 16-2 reproduced from the definitions |

No machine learning is used anywhere: every result is a proof checked by Lean.

## Symbols

| Symbol | Meaning | Lean name |
|---|---|---|
| `qp` | peak discharge of the unit hydrograph (ft³/s) | `qp`, `peak484` |
| `Tp` | time to peak, from start of runoff (h) | `Tp`, `timeToPeak`, `timeToPeakTc` |
| `Tr` | recession time, from peak to end of the triangle (h) | `Tr` |
| `Tb` | time base `Tp + Tr` (h) | `Tp + Tr` |
| `ΔD` | unit duration of the rainfall excess (h) | `ΔD` |
| `L` | watershed lag (h), `L = 0.6 Tc` | `L`, `Tc.lag` |
| `Tc` | time of concentration (h), Module 2 | `Tc`, `Tc.lagTc` |
| `K` | shape factor `2/(1 + Tr/Tp)` | `K` |
| `PRF` | peak rate factor, `645.33 · K` | `prf`, `prfOfArea` |
| `A` | drainage area (mi²) | `A` |
| `Q` | runoff depth (in), Module 1 | `Q`, `NRCS.Q` |
| `pₖ` | rainfall excess (runoff increment) in step `k` (in) | `p`, `excess` |
| `uⱼ` | unit hydrograph ordinate `j` steps after an excess (ft³/s per in) | `u` |
| `qₙ` | flood hydrograph ordinate at step `n` (ft³/s) | `conv p u n` |

## Step 1: the triangle, 645.33 and 484 (`Triangular.lean`)

Where the famous 484 comes from, derived rather than quoted. NRCS replaces its curved
dimensionless hydrograph by a triangle that holds the same share of the volume (3/8) under the
rising limb.

The derivation, as proved:
1. 1 inch over 1 mi² is `5280² × 1/12 = 2 323 200 ft³`. Drained in 1 hour, that is
   `2 323 200 / 3600 = 1936/3 = 645.33 ft³/s`.
2. The triangle's area is `qp Tp/2 + qp Tr/2 = qp (Tp + Tr)/2` (integrate the two limbs).
3. Set the area equal to the runoff: `qp = 2Q/(Tp + Tr) = K Q / Tp` with `K = 2/(1 + Tr/Tp)`.
4. In field units, `qp = 645.33 · K · A · Q / Tp`.
5. `K` is twice the share of the volume under the rising limb. With the share 3/8,
   `K = 3/4` and `645.33 × 3/4 = 1936/4 = 484` exactly.

| Theorem | Statement | Plain English |
|---|---|---|
| `convFactor_eq` | `645.33… = 1936/3` exactly | The conversion is exact arithmetic, not a fitted number |
| `convFactor_approx` | `645.33 < convFactor < 645.34` | Matches the value NEH prints |
| `convFactor_pos` | `0 < convFactor` | Sanity |
| `convFactor_volume` | `5280² · 1/12 = convFactor · 3600` | 1 in over 1 mi² is 645.33 ft³/s for one hour |
| `tri_continuous` | the triangle is continuous in time | No jumps at the start, the peak or the end |
| `tri_rising`, `tri_falling` | `q = qp t/Tp` on the rise, `qp (Tb − t)/Tr` on the fall | The two straight limbs of Figure 16A-1 |
| `tri_peak` | `q(Tp) = qp` | The peak is at `Tp` |
| `tri_eq_zero_of_nonpos`, `tri_eq_zero_of_ge` | `q = 0` before 0 and after `Tb` | No flow outside the time base |
| `tri_nonneg`, `tri_le_peak` | `0 ≤ q ≤ qp` | Flow is never negative and never above the peak |
| `rising_volume`, `falling_volume` | `∫₀^Tp q = qp Tp/2`, `∫_Tp^Tb q = qp Tr/2` | Volume under each limb, by integration |
| `tri_volume` | `∫₀^Tb q = qp (Tp + Tr)/2` | **Eq. 16A-1**: volume of the triangle |
| `peak_of_volume` | volume `Q` ⇒ `qp = 2Q/(Tp + Tr)` | **Eq. 16A-2**: the peak is fixed by volume and shape |
| `K_eq` | `K = 2Tp/(Tp + Tr)` | **Eq. 16A-3** rewritten |
| `peak_eq_K` | `2Q/(Tp + Tr) = K Q/Tp` | **Eq. 16A-4** |
| `risingFraction_eq_volumes` | share = rising volume / total volume | What "percent of volume in the rising side" means |
| `K_eq_two_mul_risingFraction` | `K = 2 × share` | The shape factor is the rising-limb share, doubled |
| `timeBase_of_fraction` | `Tb = Tp / share` | NEH's `Tb = 1/0.375 = 2.67` |
| `peak_rate_equation` | volume `645.33 A Q` ⇒ `qp = PRF · A · Q / Tp` | **Eq. 16A-5** in field units |
| `prf_eq_fraction` | `PRF = 2 · 645.33 · share` | The peak rate factor is the rising-limb share in disguise |
| `prf_484` | share 3/8 ⇒ `PRF = 484` exactly | **Where 484 comes from** |
| `fraction_38_iff` | share 3/8 ⇔ `Tr = (5/3) Tp` | The exact recession behind NEH's 1.67 |
| `K_of_five_thirds`, `prf_five_thirds` | `Tr = (5/3)Tp` ⇒ `K = 0.75`, `PRF = 484` | **Eq. 16A-6** |
| `prf_167` | `Tr = 1.67 Tp` ⇒ `483.39 < PRF < 483.40` | The "483.4" NEH mentions comes from rounding 5/3 to 1.67 |
| `prf_strictAnti_Tr` | longer recession ⇒ smaller PRF | Flat, swampy watersheds have low peak rate factors (down to 100) |
| `prf_lt` | `PRF < 2 × 645.33 = 1290.67` | No triangle can exceed this peak rate factor |
| `prf_pos` | `PRF > 0` | Sanity |
| `fraction_of_prf` | share = `PRF / 1290.67` | Read the rising-limb share off a peak rate factor (300 ↦ 0.232) |

Figures: [uh_triangle.png](figures/uh_triangle.png) (triangle vs. Table 16-1, the 3/8 share),
[uh_prf.png](figures/uh_prf.png) (peak rate factor against recession ratio).

## Step 2: time to peak, lag and unit duration (`Timing.lean`)

NEH ties the unit hydrograph to the time of concentration through three relations:
`Tp = ΔD/2 + L` (16A-7), `L = 0.6 Tc` (Chapter 15) and `Tc + ΔD = 1.7 Tp` (16A-10, the
inflection point of the recession). Solving them together:

1. Substitute `Tp = ΔD/2 + 0.6 Tc` into `Tc + ΔD = 1.7 Tp`: `Tc + ΔD = 0.85 ΔD + 1.02 Tc`.
2. Collect terms: `0.15 ΔD = 0.02 Tc`, so `ΔD = (2/15) Tc = 0.1333… Tc` (16A-13).
3. Then `Tp = (1/15 + 3/5) Tc = (2/3) Tc` and `ΔD = 0.2 Tp`.

| Theorem | Statement | Plain English |
|---|---|---|
| `timeToPeakTc_eq` | `Tp = ΔD/2 + 0.6 Tc` | **Eq. 16A-11** |
| `timeToPeak_pos` | `ΔD ≥ 0, L > 0 ⇒ Tp > 0` | Sanity |
| `peak484_lag`, `peak484_Tc` | `qp = 484AQ/(ΔD/2 + L)`, `= 484AQ/(ΔD/2 + 0.6Tc)` | **Eqs. 16A-8, 16A-9** |
| `peak484_eq_prf` | NRCS peak = triangle peak with `Tr = (5/3)Tp` | Step 2 uses exactly Step 1's triangle |
| `dD_of_inflection` | inflection at `r Tp` ⇒ `(1 − r/2) ΔD = (0.6r − 1) Tc` | General form of **Eq. 16A-12** |
| `dD_eq_of_17` | `Tc + ΔD = 1.7 Tp ⇔ ΔD = (2/15) Tc` | **Eq. 16A-13**, exact, and the only consistent value |
| `two_fifteenths_approx` | `0.133 Tc < (2/15) Tc < 0.134 Tc` | NEH's 0.133 is 2/15 rounded |
| `timeToPeak_std` | `ΔD = (2/15)Tc ⇒ Tp = (2/3)Tc` | Time to peak is two thirds of `Tc` |
| `dD_eq_02_Tp` | `ΔD = 0.2 Tp` | NEH p. 16A-3, "ΔD will be 0.2 Tp" |
| `lag_eq_09_Tp` | `L = 0.9 Tp` | The lag is 90 % of the time to peak |
| `peak484_std` | `qp = 726 A Q / Tc` | The peak equation in `Tc` alone |
| `dD_pos_iff` | `ΔD > 0 ⇔ r > 5/3` (for `r < 2`) | **The 1.7 is needed**: an inflection before 5/3 Tp would make ΔD negative |
| `dD_formula` | `ΔD = (0.6r − 1)/(1 − r/2) · Tc` | How strongly ΔD depends on the inflection ratio |
| `dD_limit_iff` | `ΔD ≤ 0.25 Tp ⇔ ΔD ≤ (6/35) Tc ≈ 0.171 Tc` | NEH's limit on the unit duration, in terms of `Tc` |
| `dD_limit_iff_lag` | `ΔD ≤ 0.25 Tp ⇔ ΔD ≤ (2/7) L` | The same limit in terms of lag ¹ |
| `dD_std_within_limit` | `(2/15) Tc` satisfies the limit | The standard choice is safe |
| `peak484_strictAnti_Tc` | longer `Tc` ⇒ lower peak | Slower watersheds peak lower |
| `peak484_strictAnti_dD` | longer `ΔD` ⇒ lower peak | Coarser time steps lower the computed peak |
| `peak484_mul` | peak is proportional to `Q` | Twice the runoff, twice the peak |
| `timeToPeakTc_lagTc` | with Module 2's lag `Tc`, `ΔD/2 + 0.6Tc = ΔD/2 + L` | Eq. 15-2 and Eq. 16A-7 agree |
| `peak484_strictMono_CN` | higher CN ⇒ higher peak (same `Q`) | **Link to Module 2**: higher CN shortens `Tc` and raises the peak |

Figure: [uh_inflection.png](figures/uh_inflection.png) (unit duration against the inflection
ratio).

## Step 3: the flood hydrograph by convolution (`Convolution.lean`)

The flood hydrograph at step `n` is `qₙ = Σₖ pₖ uₙ₋ₖ`: each step's runoff depth `pₖ` starts its
own copy of the unit hydrograph, and the copies are added. This is the "strip of paper" sum
of Example 16-1, Steps 8 and 9.

| Theorem | Statement | Plain English |
|---|---|---|
| `conv` (def) | `qₙ = Σ_{k ≤ n} pₖ uₙ₋ₖ` | The composite flood hydrograph |
| `conv_eq_antidiagonal` | the same sum over pairs `i + j = n` | Bookkeeping |
| `conv_add_left` | `q(p + p') = q(p) + q(p')` | **Superposition**: storm parts add up |
| `conv_smul_left` | `q(c·p) = c · q(p)` | **Proportionality**: twice the excess, twice the flow ² |
| `conv_add_right` | `q(u + u') = q(u) + q(u')` | Sub-area unit hydrographs add up (Figure 16-2, area C) |
| `conv_smul_right` | `q(c·u) = c · q(u)` | Scaling the unit hydrograph scales the flood |
| `conv_comm` | `Σ pₖ uₙ₋ₖ = Σ uₖ pₙ₋ₖ` | Rain and response play interchangeable roles |
| `pulse`, `conv_pulse` | one excess of `d` inches ⇒ `d × u` | The unit hydrograph is the response to 1 inch |
| `delay`, `conv_delay` | delay the excess by `m` ⇒ delay the flood by `m` | **Invariance**: the same rain later gives the same flood later |
| `conv_delay_early` | no flow before a delayed excess starts | Nothing happens before it rains |
| `conv_nonneg` | `p, u ≥ 0 ⇒ q ≥ 0` | No negative flow ² |
| `conv_mono_left` | more excess ⇒ more flow, at every step | Monotone in rainfall excess ² |
| `conv_le_peak` | `qₙ ≤ (excess so far) × max u` | Peak bound |
| `conv_le_total_mul_peak` | `qₙ ≤ (total excess) × max u` | No flood peak exceeds total runoff times the unit peak |
| `conv_eq_zero_of_ge` | `q` ends `M + R − 1` steps after it starts | The flood hydrograph has a finite length |
| `sum_conv` | `Σₙ qₙ = Σᵢ pᵢ · (Σ of the first N − i unit ordinates)` | How the volume is distributed |
| `sum_conv_eq_mul` | `Σ q = (Σ p)(Σ u)` | **Volume conservation** ² |
| `volume` (def), `HoldsOneInch` (def) | `ΔD · Σ ordinates`; `ΔD · Σ u = 645.33 A` | Volume of a sampled hydrograph; a true *unit* hydrograph |
| `volume_conv` | flood volume `= 645.33 · A · (total excess)` | **Volume in = volume out** ² |
| `excess` (def) | Module 1's runoff increments `ΔQₖ` for `k < M` | The rainfall excess from the curve number method |
| `sum_excess` | `Σ excess = Q(P_M)` | **Link to Module 1**: increments add up to the storm runoff |
| `excess_nonneg` | rising mass curve ⇒ excess ≥ 0 | From Module 1's `incQ_nonneg_of_monotone` |
| `volume_flood_eq_runoff` | flood volume `= 645.33 · A · Q(P_M)` | The flood carries exactly the NRCS runoff depth over the area |
| `flood_nonneg` | NRCS flood hydrograph ≥ 0 | Never a negative flow |

Figure: [uh_subareas.png](figures/uh_subareas.png) (unit hydrographs of sub-areas C2 and C1
and their sum).

## Step 4: the curvilinear shape and the gamma equation (`Dimensionless.lean`)

| Theorem | Statement | Plain English |
|---|---|---|
| `prfOfArea` (def) | `PRF = 645.33 / (Σ coordinates × ΔT)` | **Eq. 16-2** |
| `dimensionless_tri_area` | the dimensionless triangle has area `(1 + Tr/Tp)/2` | Step 1 in dimensionless form |
| `prfOfArea_tri` | Eq. 16-2 on a triangle = Step 1's `PRF` | Eq. 16-2 and Eq. 16A-5 are the same rule |
| `prfOfArea_four_thirds` | area 4/3 ⇒ `PRF = 484` | A 484 hydrograph has dimensionless area 4/3 |
| `duhRatios` (def), `duhRatios_length` | Table 16-1 at every 0.1 Tp (51 values, Table 16-2 col. 3) | The published shape |
| `duhRatios_sum` | the ratios add up to 13.3595 | |
| `duhRatios_peak` | peak 1 at `t = Tp`, nothing above 1 | The table is a valid dimensionless shape |
| `prf_table` | `483.05 < PRF(table) < 483.06` | Eq. 16-2 applied to the published table gives 483.05, not 484 |
| `table_rising_share` | the table's rising-limb share is 0.3742–0.3743 | Close to, but not exactly, NEH's 0.375 |
| `duhRatios_steepest` | the steepest drop is 0.12, from 1.5 to 1.6 Tp | The table's inflection is near 1.5–1.6 Tp |
| `gammaDUH` (def) | `q/qp = e^m x^m e^(−mx)` | **Eq. 16-1** |
| `gammaDUH_eq_rpow` | `= (x e^(1−x))^m` | A simpler form |
| `gammaDUH_one` | `q/qp = 1` at `t = Tp`, for every `m` | Every gamma hydrograph peaks at `Tp` with `qp` |
| `mul_exp_one_sub_le`, `mul_exp_one_sub_lt` | `x e^(1−x) ≤ 1`, strictly unless `x = 1` | The key inequality |
| `gammaDUH_le_one`, `gammaDUH_lt_one` | `q/qp ≤ 1`, strictly unless `t = Tp` | The peak is the unique maximum: `m` changes the spread, never the peak |
| `gammaDUH_nonneg` | `q/qp ≥ 0` | Sanity |

Figure: [uh_gamma.png](figures/uh_gamma.png) (gamma curves for m = 1, 2, 3.7, 5).

## Validation: NEH Example 16-1 and Figure 16-2 (`Example.lean`)

| Theorem | Result | Published |
|---|---|---|
| `example161_dD` | `0.133 × 2.3 = 0.3059`; `(2/15) × 2.3 = 0.3067` | 0.306, use 0.3 h |
| `example161_Tp` | `0.3/2 + 0.6 × 2.3 = 1.53` exactly | 1.53 h |
| `example161_qp` | `484 × 4.6 / 1.53` in (1455.1, 1455.2) | 1,455 ft³/s |
| `example161_uh_sum`, `example161_uh_volume` | Σ ordinates = 9914; `9914 × 0.3 = 2974.2`; `645.33 × 4.6` in (2968.5, 2968.6); difference < 0.2 % | 9,914; 2,974; 2,969; "less than 1 percent" |
| `example161_excess_sum` | excess adds up to 3.37 in | 3.37 in |
| `S_85`, `example161_runoff_table`, `example161_runoff_small` | Module 1's `Q` with CN 85 rounds to the published accumulated runoff in every row but one | Table 16-3, column 3 |
| `example161_runoff_408` | at 4.08 in, `Q` is 2.529–2.530 in | NEH prints 2.54 |
| `conv_example161`, `floodHundredths` | the Lean flood hydrograph is an exact rational | |
| `example161_ordinates_round` | 43 of 46 ordinates = exact value rounded | Table 16-4(d) |
| `example161_ordinates_three` | at 8.7, 9.0, 10.8 h exact 320.59, 232.60, 34.54 | NEH prints 320, 232, 34 (one lower) |
| `example161_ordinates` | all 46 within 1 ft³/s | |
| `example161_peak` | peak 2356.15 ft³/s at 6.3 h, the largest ordinate | 2,356 ft³/s at 6.3 h |
| `example161_volume` | `Σ q = 3.37 × 9914 = 33410.18` (by `sum_conv_eq_mul`); published sum 33,409; volume 10,023.054 ft³/s·h | 33,409; 10,022.7 |
| `fig162_B_C1` | `Tp = 4.0` h; peaks 556.6 and 314.6 ft³/s | 557 and 315 |
| `fig162_C2` | `Tp = 1.0` h; peak `484 × 2.0 / 1.0 = 968` ft³/s exactly | NEH prints 988 |

Figure: [uh_example161.png](figures/uh_example161.png) (exact convolution against the published
ordinates).

## Patterns noticed, with evidence

These are observations from the proofs and the published numbers, not a search for
discoveries.

1. **484 is exact, 483.4 is rounding of 5/3.** With exactly 3/8 of the volume under the rising
   limb the peak rate factor is exactly 484 (`prf_484`). NEH (p. 16A-2) says the curvilinear
   table has a factor of 483.4 "due to rounding of the discharge ratios". Eq. 16-2 applied to
   the table gives 483.05 (`prf_table`), while 483.4 is what the rounded recession `1.67 Tp`
   gives (`prf_167`).
2. **The 1.7 matters.** `ΔD = 0.133 Tc` needs the recession's inflection point beyond
   `5/3 Tp ≈ 1.667 Tp` (`dD_pos_iff`). The table's steepest drop is between 1.5 and 1.6 Tp
   (`duhRatios_steepest`), and the gamma curve with `m = 3.7` has its inflection at
   `1 + 1/√3.7 ≈ 1.52 Tp` (computed, not proved in Lean). With either of those values the three
   NEH relations would give a negative `ΔD`, so `1.7` is a convention rather than a measured
   property of the tabulated curve.
3. **Three printed numbers in Chapter 16 differ from their own formulas:** Table 16-3 at
   4.08 in (2.53 vs. printed 2.54, `example161_runoff_408`), three ordinates of Table 16-4(d)
   one ft³/s low (`example161_ordinates_three`), and Figure 16-2's sub-area C2 peak (968 vs.
   printed 988, `fig162_C2`). None changes the method; all are within normal hand-computation
   error, except the C2 peak, which is 2 % high.

## Related Lean work

¹ ² The `UnitHydrographSampling` suite of the floodproofs project
([domains/hechms](https://github.com/gpt-cmdr/floodproofs/blob/main/domains/hechms/README.md),
William M. Katzenmeyer, MIT licence, marked "HYPOTHESIS, local compile only") already formalizes
in Lean 4: convolution volume conservation, unit-volume preservation, non-negativity,
monotonicity in rainfall (² above), and the sampling rule `Δt ≤ (2/7) t_lag` for the SCS peak
model `tₚ = Δt/2 + lag` (¹ above). Those results were proved again here independently, in this
project's own notation, without using that code. Our `dD_limit_iff_lag` shows that their 2/7
rule is the same as NEH 630's "ΔD no greater than 0.25 Tp". Their pack is written for HEC-HMS;
this module follows NEH 630 Chapter 16 and adds the derivation of 645.33 and 484, the
`ΔD`–`Tc` relations, the dimensionless table and gamma equation, the links to Modules 1 and 2,
and the reproduction of Example 16-1.

## Theorem network

The full network is [network.md](network.md) and [network.png](network.png). One image per
step: [Triangular](network_Triangular.png), [Timing](network_Timing.png),
[Convolution](network_Convolution.png), [Dimensionless](network_Dimensionless.png),
[Example](network_Example.png). Figures and network images of this module are PNG only.
