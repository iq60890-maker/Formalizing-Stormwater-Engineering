# Reservoir and channel routing in plain English

Author: Eswar Chandra Pudur Vrushailapathi.

Lean folder: `StormwaterLean/Routing/`.
Source (USDA-NRCS National Engineering Handbook, downloaded from directives.nrcs.usda.gov and
read from the PDF):

- **NEH Part 630, Chapter 17, Flood Routing** (210-VI-NEH, Amend. 69, April 2014):
  §630.1701 (translation and storage, p. 17-2); §630.1702 storage-indication method
  (eqs. 17-1 to 17-4, the negative-outflow warning on pp. 17-10/11, Examples 17-1 and 17-2);
  §630.1703 Muskingum and Muskingum-Cunge (eqs. 17-5 to 17-36, Example 17-4).

Chapter 17 also names the Convex and Modified Att-Kin methods, but describes them in words only
(no equations), so they are not formalized. FHWA HEC-22 and HDS-5 were not reachable from the
build sandbox (www.fhwa.dot.gov is blocked there), so nothing here is cited from them.

**Units:** every theorem holds in any consistent units (NEH Table 17-2), for example ft³/s,
ft³/s-h and h. The handbook's factor 3,600 (hours to seconds) is left out by using one time unit
for `Δt` and `K`.

Routing answers one question: when a flood enters a pond or a stretch of channel, what comes out
the other end? Every method in Chapter 17 rests on the same continuity equation (water in minus
water out equals the change in storage) plus one more relation between storage and flow. This
module proves what those methods guarantee: each step has one answer, no water is lost, the
outflow peak is never higher than the inflow peak, and it occurs on the falling limb of the
inflow. It also proves when the methods can produce negative flows, and checks three worked
examples of the handbook line by line.

| File | Step | Content |
|---|---|---|
| `Continuity.lean` | 1 | Continuity (eqs. 17-1 to 17-3); mass balance over a storm; storage-indication function; one outflow per step; the negative-outflow rule |
| `LevelPool.lean` | 2 | Level-pool peak results: when outflow rises, peak attenuation, rising limb, peak on the inflow curve |
| `Muskingum.lean` | 3 | Muskingum: eq. 17-7 derived, coefficients, sign conditions, superposition, conservation, linear-reservoir and translation limits |
| `Cunge.lean` | 4 | Muskingum-Cunge: wave celerity, kinematic wave, X from equal diffusivities, Courant and grid Reynolds numbers, accuracy limit |
| `Example.lean` | check | NEH 630 Examples 17-1 (channel), 17-2 (reservoir), 17-4 (Muskingum-Cunge) |
| `Pond.lean` | 6 (Stage A) | The step solved for the water level; the Lean link from Modules 4 and 5 to routing; a solution exists exactly when the known side is between the bracket ends; named errors when it is not |
| `Table.lean` | 5 (Stage A) | Stage, storage and discharge tables: a check that names the first bad row, a lookup that refuses outside the data, and the properties of straight-line interpolation and its inverse |
| `Bisection.lean` | 7 (Stage A) | Bisection with a fixed number of passes: the answer stays in the bracket, the bracket halves each pass, level error and residual bounds |
| `Solver.lean` | 8 (Stage A) | The routing solver: per-step results with a reported residual bound, named failures with the step number, approximate mass balance, errors never amplified |
| `FloatModel.lean` | 9 (Stage A) | The standard rounding model: error bounds for table reading, ψ, the known side, a rounded bisection step and a rounded route |
| `FloatRun.lean` | 9 (Stage A) | Float helpers: the exact value of a Float, and a table check that rejects NaN and infinite entries |
| `Benchmark.lean` | Stage A check | NEH Examples 17-1 and 17-2 computed from the inflow alone (outflow form and the verified level-form solver), compared with the printed tables |

No machine learning is used anywhere: every result is a proof checked by Lean. Validation
against the printed numbers: [VALIDATION.md](VALIDATION.md).

## Symbols

| Symbol | Meaning | Lean name |
|---|---|---|
| `I₁, I₂` | inflow at the start and end of a routing interval | `I₁`, `I₂` |
| `O₁, O₂` | outflow at the start and end of the interval | `O₁`, `O₂` |
| `S₁, S₂`, `S(O)` | storage; storage as a function of outflow | `S₁`, `S₂`, `S` |
| `Δt` | routing interval | `Δt` |
| `ψ(O) = S(O)/Δt + O/2` | storage-indication function (the "working curve") | `indication S Δt O` |
| `φ(O) = S(O)/Δt − O/2` | the term carried from the start of the interval | `carry S Δt O` |
| `K`, `X` | Muskingum storage constant and weighting factor | `K`, `X` |
| `C₀ … C₃` | Muskingum coefficients (eqs. 17-8 to 17-11) | `mC0` … `mC3` |
| `Q = xA^m` | power-law relation of discharge and flow area | `x`, `m`, `A` |
| `c`, `V` | wave celerity, mean velocity `Q/A` | `c`, `V` |
| `T`, `S₀`, `Δx` | top width, slope, routing distance step | `T`, `S`, `Δx` |
| `Cg`, `Dg` | Courant number `cΔt/Δx`, grid Reynolds number `Q/(TScΔx)` | `courant`, `gridReynolds` |

## Step 1: continuity and the storage-indication step (`Continuity.lean`)

Every routing method starts here. Over one interval the average inflow minus the average
outflow, times the interval, is the change in storage. The handbook writes this three ways.
Lean shows they are one statement. It then proves the two facts the storage-indication method
needs: one outflow per step, and when that outflow can be negative.

| Theorem | Statement | Plain English |
|---|---|---|
| `Continuity` (def) | `Δt/2 (I₁ + I₂) − Δt/2 (O₁ + O₂) = S₂ − S₁` | Eq. 17-2: volume in minus volume out equals the change in storage |
| `continuity_iff_average` | eq. 17-1 with `Ī, Ō` ⇔ eq. 17-2 | Writing it with average rates changes nothing |
| `mass_balance` | `Σ inflow volumes − Σ outflow volumes = S_N − S_0` | Add up a whole storm and the books balance exactly; no water is created or lost by the method |
| `volume_in_eq_out` | if `S_N = S_0` then inflow volume = outflow volume | Once the pond drains back to where it started, everything that came in has gone out |
| `storage_le_of_outflow_le` | for increasing storage `V(h)` and outflow `Q(h)`, `Q(h₁) ≤ Q(h₂) ⇒ V(h₁) ≤ V(h₂)` | A stage–storage curve (Module 4) and a rating curve (Module 5) that both rise with stage give storage that rises with outflow: the `S(O)` this module needs |
| `indication` (def) | `ψ(O) = S(O)/Δt + O/2` | The quantity the working curve plots against outflow |
| `carry` (def) | `φ(O) = S(O)/Δt − O/2` | The known part brought forward from the start of the interval |
| `indication_eq_carry_add` | `ψ = φ + O` | The two differ by the outflow itself |
| `continuity_iff_indication` | eq. 17-2 ⇔ eq. 17-3 `ψ(O₂) = (I₁ + I₂)/2 + φ(O₁)` | The storage-indication equation is continuity rearranged, nothing more |
| `indication_strictMonoOn` | `S` non-decreasing ⇒ `ψ` strictly increasing | More outflow always means a larger working-curve value |
| `step_unique` | two outflows with the same `ψ` are equal | Each step has at most one answer |
| `step_existsUnique` | continuous, non-decreasing `S` and `ψ(0) ≤ r ≤ ψ(O_max)` ⇒ exactly one `O₂` | Each step has exactly one answer (intermediate value theorem) |
| `half_le_iff_dt_le` | `O/2 ≤ S/Δt ⇔ Δt ≤ 2S/O` | The handbook's two ways of writing the time-step condition agree |
| `le_indication_iff` | `O ≤ ψ(O) ⇔ O/2 ≤ S/Δt` | "The working curve is on or right of the line of equal values" is the same condition |
| `recession_nonneg_iff` | with no inflow, a non-negative `O₂` exists ⇔ `O₁/2 ≤ S(O₁)/Δt` | **The handbook's warning, proved**: negative outflows on the recession happen exactly when `Δt > 2S/O` |
| `outflow_nonneg` | non-negative inflow and `O₁/2 ≤ S(O₁)/Δt` ⇒ `O₂ ≥ 0` | Under that condition the method never produces negative flow |

Figure: [routing_working_curve.png](figures/routing_working_curve.png).

## Step 2: level-pool peak results (`LevelPool.lean`)

These are the properties engineers rely on when sizing a detention pond. They need storage to
rise with outflow, and (for the peak bound) the carried term `S/Δt − O/2` not to decrease with
outflow, that is `dS/dO ≥ Δt/2`. For a linear reservoir `S = KO` this is `Δt ≤ 2K`.

| Theorem | Statement | Plain English |
|---|---|---|
| `outflow_rises_iff` | `O₁ < O₂ ⇔ (O₁ + O₂)/2 < (I₁ + I₂)/2` | Outflow rises during a step exactly when, on average, more is coming in than going out (storage is filling) |
| `step_le_of_le` | `O₁ ≤ M` and `(I₁ + I₂)/2 ≤ M` ⇒ `O₂ ≤ M` | One step cannot push the outflow above a level that both the old outflow and the inflow stay under |
| `IsRouting` (def) | every step satisfies eq. 17-3 with `O ≥ 0` | A complete storage-indication routing |
| `IsRouting.continuity` | a routing satisfies eq. 17-2 at every step | So Step 1's mass balance applies to it |
| `outflow_le_inflow_peak` | inflow `≤ M` always, `O₀ ≤ M` ⇒ outflow `≤ M` always | **Peak attenuation**: a level pool never raises the peak |
| `step_rising` | `O₁ ≤ I₁ ≤ I₂` ⇒ `O₁ ≤ O₂ ≤ I₂` | On a rising inflow the outflow rises but stays below the inflow |
| `rising_limb` | inflow rising up to step `p` ⇒ outflow below inflow and rising up to `p` | So the outflow cannot peak while the inflow is still rising |
| `peak_on_inflow` | continuous form `dS/dt = I − O`; at a local max of `O`, `I = O` | **The outflow peak lies on the inflow curve**: the pond outflow peaks exactly when it meets the falling inflow |
| `peak_le_inflow_max` | hence `O_peak ≤ max I` | The continuous form of peak attenuation |

Figures: [routing_ex171_hydrographs.png](figures/routing_ex171_hydrographs.png),
[routing_ex172_reservoir.png](figures/routing_ex172_reservoir.png).

## Step 3: the Muskingum method (`Muskingum.lean`)

Muskingum replaces the storage–outflow curve with `S = K[XI + (1 − X)O]`, storage that depends
on inflow as well. Lean derives the handbook's routing equation from continuity, proves when
its coefficients are safe, and shows its two limits: the linear reservoir and pure translation.

| Theorem | Statement | Plain English |
|---|---|---|
| `muskStorage` (def) | `S = K(XI + (1 − X)O)` | Eq. 17-6, wedge plus prism storage |
| `mC0` … `mC3` (defs) | eqs. 17-11, 17-8, 17-9, 17-10 | The routing coefficients |
| `mC0_pos` | `Δt, K > 0`, `X ≤ 1` ⇒ `C₀ > 0` | The denominator is never zero for the handbook's `X` |
| `mC_sum` | `C₁ + C₂ + C₃ = 1` | The handbook's check, proved for all values |
| `musk_step_iff` | continuity + Muskingum storage ⇔ `O₂ = C₁I₁ + C₂I₂ + C₃O₁` | **Eq. 17-7 derived**: the routing equation is continuity, not an extra assumption, and its outflow is the only consistent one |
| `mC1_nonneg_iff` | `C₁ ≥ 0 ⇔ −2X ≤ Δt/K` | Always true for `X ≥ 0` |
| `mC2_nonneg_iff` | `C₂ ≥ 0 ⇔ 2X ≤ Δt/K` | The interval must not be too short |
| `mC3_nonneg_iff` | `C₃ ≥ 0 ⇔ Δt/K ≤ 2(1 − X)` | The interval must not be too long |
| `mC_nonneg_iff` | all `≥ 0 ⇔ 2|X| ≤ Δt/K ≤ 2(1 − X)` | The exact safe window for the time step |
| `muskRoute` (def) | eq. 17-7 at every interval | A complete Muskingum routing |
| `muskRoute_linear` | routing `aI + bJ` = `a`·routing `I` + `b`·routing `J` | Superposition: hydrographs can be routed separately and added |
| `muskRoute_nonneg` | coefficients, inflow, start `≥ 0` ⇒ outflow `≥ 0` | No negative flow inside the safe window |
| `muskRoute_le` | coefficients `≥ 0`, sum 1 ⇒ outflow never exceeds the inflow peak | Peak attenuation for Muskingum |
| `muskRoute_continuity` | the routing satisfies eq. 17-5 with Muskingum storage | Every step is a continuity step |
| `muskRoute_mass_balance` | inflow volume − outflow volume = change in Muskingum storage | Volume is conserved over the whole storm |
| `musk_X0_eq_indication` | `X = 0`: Muskingum step ⇔ storage-indication step with `S = KO` | The handbook's "S is KO (reservoir routing assumption)": Muskingum with `X = 0` is level-pool routing of a linear reservoir |
| `musk_X0_coeffs` | `X = 0`: `C₁ = C₂ = Δt/(Δt + 2K)`, `C₃ = (2K − Δt)/(Δt + 2K)` | The linear-reservoir coefficients |
| `musk_X0_C3_nonneg_iff` | `X = 0`: `C₃ ≥ 0 ⇔ Δt ≤ 2K` | The same as Step 1's `Δt ≤ 2S/O` with `S = KO` |
| `musk_translation` | `X = ½`, `Δt = K`: `C₁ = 1`, `C₂ = C₃ = 0` | The no-attenuation limit of §630.1701 |
| `muskRoute_translation` | then `O(n+1) = I(n)` | The hydrograph moves one interval downstream unchanged |

Figures: [routing_muskingum_coefficients.png](figures/routing_muskingum_coefficients.png),
[routing_muskingum_limits.png](figures/routing_muskingum_limits.png).

## Step 4: Muskingum-Cunge (`Cunge.lean`)

Muskingum-Cunge computes `K` and `X` from the channel instead of calibrating them: `X` is chosen
so the numerical scheme spreads the flood as much as physical diffusion would. Lean derives the
celerity, proves the equal-diffusivity choice, and shows what the handbook's dimensionless
numbers mean for the coefficients.

| Theorem | Statement | Plain English |
|---|---|---|
| `celerity_hasDerivAt` | `Q = xA^m` ⇒ `dQ/dA = mQ/A` | Eq. 17-25, by differentiation |
| `celerity_eq_mV` | `mQ/A = mV` | Eq. 17-26: the flood wave moves `m` times as fast as the water |
| `wide_channel_celerity` | Manning wide channel: `c = (5/3)V` | Eq. 17-28 |
| `velocity_lt_celerity_iff` | `V < mV ⇔ m > 1` | Why WinTR-20 does not allow `m < 1`: the wave would be slower than the water |
| `cungeK_eq` | `K = Δx/(mV) = (Δx/V)/m` | `K` is the water travel time divided by `m` |
| `cungeK_strictAntiOn` | `K` decreases as `m` increases | The handbook's "m is inversely related to the travel time" |
| `kinematic_wave` | `Q = g(A)`, `g' = c`, continuity ⇒ `∂Q/∂t = −c ∂Q/∂x` | The celerity is the speed at which discharge travels (eqs. 17-14, 17-24) |
| `travelling_wave` | `Q(x, t) = f(t − x/c)` solves `∂Q/∂t + c ∂Q/∂x = 0` | A pure kinematic wave translates the hydrograph without changing it |
| `mcX` (def) | `X = ½(1 − Q/(TScΔx))` | Eq. 17-20 |
| `gridReynolds` (def) | `Dg = Q/(TScΔx)` | Eq. 17-34 |
| `mcX_iff_diffusivity` | eq. 17-20 ⇔ `cΔx(½ − X) = Q/(2TS)` | **Eq. 17-20 is exactly "numerical diffusion = physical diffusion"** (eq. 17-19) |
| `gridReynolds_eq` | `Dg = 1 − 2X` | Eq. 17-35 |
| `mcX_eq_gridReynolds` | `X = (1 − Dg)/2` | The same, solved for `X` |
| `gridReynolds_pos` | `Dg > 0` for positive flow | |
| `mcX_lt_half` | `X < ½` | Muskingum-Cunge never reaches the pure-translation limit |
| `mcX_nonneg_iff` | `X ≥ 0 ⇔ Δx ≥ Q/(TSc)` | Why the handbook says X "may be positive or negative": short distance steps give negative `X` |
| `mcX_strictMonoOn` | `X` increases with `Δx` | |
| `courant` (def) | `Cg = cΔt/Δx` | Eq. 17-32 |
| `courant_eq_dt_div_K` | `Cg = Δt/K` with `K = Δx/c` | Eq. 17-33 |
| `mc_coeffs` | `C₀ = Cg + Dg + 1`, `C₁ = (Cg − Dg + 1)/C₀`, `C₂ = (Cg + Dg − 1)/C₀`, `C₃ = (1 + Dg − Cg)/C₀` | The coefficients depend only on the two dimensionless numbers |
| `mc_nonneg_iff` | all `≥ 0 ⇔ |1 − Dg| ≤ Cg ≤ 1 + Dg` | Step 3's safe window in Muskingum-Cunge terms |
| `criticalDg` (def) | `e^{2.3 Cg}` | Eq. 17-36, the accuracy limit |
| `criticalDg_strictMono` | increasing in `Cg` | A larger Courant number allows a larger `Dg` |
| `one_lt_criticalDg` | `> 1` for `Cg > 0` | |
| `le_criticalDg_of` | `Dg ≤ 1 + 2.3Cg + (2.3Cg)²/2 ⇒ Dg ≤ e^{2.3Cg}` | A check of the limit that needs no exponential table |

Figures: [routing_mc_weighting_factor.png](figures/routing_mc_weighting_factor.png),
[routing_mc_nonneg_region.png](figures/routing_mc_nonneg_region.png).

## Check: published examples (`Example.lean`)

The tables are entered exactly as printed, as rational numbers, and every check is exact
arithmetic on them. `interp` is straight-line interpolation in a table, the way the handbook
reads its working curves. Full results: [VALIDATION.md](VALIDATION.md).

| Theorem | Plain English |
|---|---|
| `interp`, `tab` (defs) | Interpolation in a table; the `n`-th entry of a table |
| `ex171_travel_time` | Eq. 17-4: `Tt = 0.8125` h, printed 0.813 |
| `ex171O`, `ex171S`, `ex171P`, `ex171I`, `ex171Avg`, `ex171W`, `ex171Out` (defs) | Tables 17-5 and 17-7 as printed |
| `ex171_working_curve` | Table 17-5 column 5 = column 4 + half of column 1 |
| `ex171_carry` | `S/Δt − O/2` starts at 0 and increases at every node: Steps 1 and 2 apply |
| `ex171_avg` | Column 3 is the rounded average inflow |
| `ex171_col4`, `ex171_col4_off_by_one` | Column 4 follows eq. 17-3 in 14 of 18 rows; 4 rows are off by exactly 1 |
| `ex171_outflow`, `ex171_outflow_two` | The printed outflow is the working-curve reading, rounded, in 16 of 18 rows; the other two are within 1 |
| `ex171_rises` | Every row obeys `outflow_rises_iff` |
| `ex171_peak` | Peak 3,827 at 3.0 h < 5,000 at 2.0 h; the inflow drops below the outflow just before the outflow peak |
| `ex172E` … `ex172Out`, `ex172Curve` (defs) | Tables 17-11 and 17-12 as printed; which working curve each row uses |
| `ex172_working_curves` | Table 17-11 columns agree within 1 (rounded separately) |
| `ex172_carry` | Both working curves (0.5 and 0.1 day) meet Steps 1 and 2's conditions |
| `ex172_avg` | Column 3 is the rounded average inflow |
| `ex172_col4`, `ex172_col4_close` | Column 4 follows eq. 17-3 in 28 of 32 rows; the others are within 2 |
| `ex172_outflow`, `ex172_outflow_two` | Outflow reading correct, rounded, in 33 of 35 rows; the other two within 1 |
| `ex172_switch_4_5`, `ex172_switch_6_0` | At each change of working curve the handbook carries the unrounded outflow |
| `ex172_rises` | Every routing row obeys `outflow_rises_iff` |
| `ex172_peak` | Peak 364 at 5.3 to 5.4 days < 2,002; the inflow crosses 364 between those rows |
| `ex172_peak_storage` | Peak storage 646.4 ft³/s-days, elevation 589.9 ft, 1,282 acre-ft |
| `ex174_celerity`, `ex174_dx`, `ex174_X`, `ex174_K` | `c = 4.297`, `Δx = 2,735`, `X = −0.254`, `K = 605.07` |
| `ex174_coeffs`, `ex174_sum` | `C₀ = 3.103`, `C₁ = 0.028`, `C₂ = 0.355`, `C₃ = 0.617`, sum 1 |
| `ex174_Cg_Dg`, `ex174_within_limit` | `Cg = 0.595`, `Dg = 1.508`, below `e^{2.3Cg}` |
| `ex174_nonneg` | All three coefficients non-negative, so `muskRoute_le` applies |
| `ex174I`, `ex174O` (defs) | Table 17-18 as printed |
| `ex174_table`, `ex174_table_round` | All 36 outflows within 0.0065 of eq. 17-7; 33 within 0.005 |
| `ex174_peak` | Peak 645.72 at 13.1 h < 684.18 at 12.9 h; the inflow crosses the outflow just before the outflow peak |

Figure: [routing_ex174_muskingum_cunge.png](figures/routing_ex174_muskingum_cunge.png).

## Step 5: reading stage, storage and discharge tables (`Table.lean`, Stage A)

NEH Examples 17-1 and 17-2 give the pond as tables, and every routing step reads them. This step
makes reading a table safe and proves what straight-line interpolation guarantees. Between rows
`(xᵢ, yᵢ)` and `(xᵢ₊₁, yᵢ₊₁)` the reading is `f(x) = yᵢ + (x − xᵢ)/(xᵢ₊₁ − xᵢ)·(yᵢ₊₁ − yᵢ)`.

Before this step the only table reader was `interp` (in `Example.lean`). It answers 0 above the
last row: on the `Δt = 0.5`-day working curve of Table 17-11, a value of 2,600 ft³/s (the curve
ends at 2,549) reads an outflow of 0, so a pond that overtops would show no outflow. The
published checks never read outside a table, so they are not affected, and `interp_eq_seg` shows
they read exactly what the new code reads.

The code is written once for any number type. Every theorem holds for real numbers and for exact
fractions `ℚ`. The same code also runs on `Float`, but **no theorem here applies to Float**:
Float rounding is not exact arithmetic. Float is measured instead, in `tests/TableFloat.lean`.

| Theorem | Statement | Plain English |
|---|---|---|
| `lerp` (def) | `y₀ + (x − x₀)/(x₁ − x₀)·(y₁ − y₀)` | The straight line between two rows |
| `seg` (def) | the reading on the first segment reaching `x`, or nothing | Reading a table (continues the first segment below the first row) |
| `lookup` (def) | reading, or `belowTable`, `aboveTable`, `tooFewRows`, `notANumber` | **Reading with explicit failure**: never a number outside the data |
| `validate` (def) | paired columns, or `lengthMismatch`, `tooFewRows`, `notIncreasing i`, `decreasing i` | **Table check** that names the first bad row instead of guessing |
| `validate_ok` | accepted ⇒ ≥ 2 rows, levels rise strictly, values never fall | What a passed check guarantees |
| `firstBreak_eq_none_iff` | no break found ⇔ every neighbouring pair passes | The row-by-row check is exact |
| `seg_isSome_iff`, `seg_eq_none_iff` | a reading exists ⇔ some later row is at or above `x` | When a table can be read at all |
| `lookup_eq_below_iff` | `belowTable` ⇔ `x < x₀` | Refuses exactly below the first row |
| `lookup_eq_above_iff` | `aboveTable` ⇔ `x` above every row | Refuses exactly above the last row (overtopping) |
| `lookup_eq_ok_iff`, `lookup_ok_iff_mem` | success ⇔ `x₀ ≤ x ≤` some row | Succeeds exactly inside the table |
| `lerp_left`, `lerp_right` | the line passes through both rows | |
| `lerp_mono`, `lerp_strictMono`, `lerp_le_right` | one segment rises when its right row is higher | |
| `lerp_lipschitz` | one segment changes at most `K·|x − x′|` | |
| `lerp_lerp` | the swapped line undoes the line | |
| `seg_head`, `seg_node` | `f(xᵢ) = yᵢ` for every row | **The curve passes through every row** |
| `seg_ge_head`, `seg_gt_head` | at or above the first row, the reading is at least (above) its value | |
| `seg_mono` | values never fall ⇒ `x ≤ x′` gives `f(x) ≤ f(x′)` | **Monotone**: a higher stage never reads less storage |
| `seg_strictMono` | values rise strictly ⇒ `x < x′` gives `f(x) < f(x′)` | Strictly rising |
| `seg_injective` | strictly rising ⇒ one level per value | |
| `seg_between` | the reading lies between the values of the rows around `x` | **No overshoot** between rows |
| `maxSlope` (def), `maxSlope_nonneg` | the steepest segment `max |Δy|/Δx` | A slope bound computed from the table itself |
| `slopeLE_maxSlope`, `slopeLE_of_maxSlope_le` | no segment is steeper than `maxSlope` | |
| `seg_lipschitz` | `|f(x) − f(x′)| ≤ maxSlope·|x − x′|` | **A level error of δ gives a storage (or discharge) error of at most `maxSlope·δ`**; used for the solver's error bounds |
| `lipschitzOnWith_seg`, `continuousOn_seg` | Lipschitz, hence continuous, where readable | **No jumps between segments** |
| `strictX_swap`, `strictY_swap` | swapping columns swaps the two conditions | |
| `seg_swap` | levels and values rise strictly ⇒ reading the swapped table at `f(x)` gives `x` | **Storage → stage undoes stage → storage**, exactly |
| `seg_swap_existsUnique` | each value in range comes from exactly one level | **Inversion is well defined and unique** |
| `lookup_swap` | round trip through the two lookups | |
| `interp_eq_seg`, `interp_eq_of_lookup` | `interp` is `seg` on the paired columns | The published checks read exactly what the new code reads |
| `neh_tables_valid` | Tables 17-5 and 17-11 pass `validate` (both directions) | The handbook's tables are proper tables |
| `neh_above_table` | `interp` reads 0 at 2,600; `lookup` says `aboveTable` | **The overtopping case is caught** |
| `neh_round_trip` | 364 ft³/s ↔ 7757/12 = 646.42 ft³/s-days | Example 17-2's peak storage, read both ways |
| `bad_tables`, `lookup_ends` | empty, one row, unequal lengths, repeated or falling level, falling value; queries at and beyond both ends | Edge cases give the named error |

**Bad tables.** A repeated level is rejected, not averaged: a real jump in a rating (an emergency
spillway starting, say) should be entered as two close levels. A falling value is rejected. A
value column with flat parts (no outflow below the lowest outlet) is accepted for reading but not
for inversion, which is not unique there (`seg_swap` needs values rising strictly).

**What is proven, numerical, and empirical.**

- Proven (real numbers and exact fractions): everything in the table above.
- Numerical (Float, measured in `tests/TableFloat.lean`, not proven): on Table 17-11 the Float
  reading differs from the exact one by at most about 6 × 10⁻¹² ft³/s-days at 3,001 levels; the
  Float curve never falls at 100,001 levels; the round trip storage → stage returns the stage to
  within 10⁻¹⁰ ft; NaN gives `notANumber`, +∞ gives `aboveTable`, and a NaN in either column of a
  table is rejected. An infinite table entry is rejected by `FloatRun.validateF` (Step 9).
- Empirical: whether straight lines between survey rows describe the real basin. Module 4's
  end-area and frustum error bounds quantify this for regular shapes.

Figure: [routing_table_lookup.png](figures/routing_table_lookup.png).

## Step 6: the pond step solved for the water level (`Pond.lean`, Stage A)

Eq. 17-3 with storage `S = V(h)` and outflow `O = Q(h)` read at the same water level:

  `ψ(h₂) = (I₁ + I₂)/2 + φ(h₁)`, with `ψ(h) = V(h)/Δt + Q(h)/2` and `φ(h) = V(h)/Δt − Q(h)/2`.

This is the handbook's equation unchanged; only the unknown is the level `h₂`. It connects the
stage–storage curve (Module 4) and the rating (Module 5) to routing with no `S(O)` in between.
That matters for a pond with a permanent pool below the lowest outlet: there `Q = 0` over a range
of levels, storage is not a function of outflow, and the outflow form does not exist. In the
level form the outflow is `Q(h) ≥ 0` by construction, so a negative outflow cannot appear;
instead the step reports `belowBottom`, which is the same condition (`recession_below_iff`).

| Theorem | Statement | Plain English |
|---|---|---|
| `psi`, `phi`, `rhs` (defs) | `ψ(h)`, `φ(h)`, `r = (I₁ + I₂)/2 + φ(h₁)` | The level form of eq. 17-3 |
| `psi_eq_phi_add` | `ψ = φ + Q` | |
| `step_iff_continuity` | `ψ(h₂) = r ⇔` eq. 17-2 with `V(h₁), V(h₂), Q(h₁), Q(h₂)` | **The level step is the handbook's continuity equation** |
| `IsRoutingH` (def), `IsRoutingH.mass_balance` | inflow volume − outflow volume = `V(h_N) − V(h_0)` | Step 1's exact mass balance applies to the level form |
| `psi_strictMonoOn` | storage rises strictly, rating never falls ⇒ `ψ` rises strictly | One level per step |
| `psi_continuousOn` | storage and rating continuous ⇒ `ψ` continuous | |
| `storage_strictMono'` | area continuous and positive ⇒ `V` rises strictly at every level | Module 4 |
| `riserPond_psi`, `riserBarrelPond_psi` | area curve + riser (with or without barrel): `ψ` strictly rising and continuous everywhere | **The Lean link from Modules 4 and 5 to Module 6** |
| `riserPond_psi_bottom`, `psi_bottom` | `ψ(h₀) = 0` at the pond bottom | |
| `tableDomain` (def), `tablePond_psi` | tables (storage strictly rising, discharge never falling): `ψ` strictly rising and continuous where both can be read | The same for NEH-style tables (Step 5) |
| `rhs_nonneg` | inflows ≥ 0 and `Q(h₁)/2 ≤ V(h₁)/Δt` ⇒ `r ≥ 0` | Under the handbook's `Δt ≤ 2S/O`, a step never falls below the bottom |
| `recession_below_iff` | no inflow: `r < ψ(h₀) ⇔ V(h₁)/Δt < Q(h₁)/2` | **The handbook's negative-outflow warning is the `belowBottom` case** |
| `root_exists_iff` | a level in `[lo, hi]` solves the step `⇔ ψ(lo) ≤ r ≤ ψ(hi)` | **Exactly when a step has a solution**: both directions |
| `root_existsUnique` | …and then exactly one | |
| `StepError` (def) | `invalidInput`, `belowBottom r ψ(lo)`, `aboveTop r ψ(hi)` | Why a step cannot be solved |
| `checkBracket` (def) | `ok` or the reason | **Never returns a number when there is no solution** |
| `checkBracket_eq_ok_iff` | `ok ⇔ Δt > 0, lo < hi, ψ(lo) ≤ r ≤ ψ(hi)` | |
| `existsUnique_of_checkBracket` | `ok ⇒` exactly one solving level | |
| `no_root_of_belowBottom`, `no_root_of_aboveTop` | the error ⇒ no level in `[lo, hi]` solves the step | **The errors are sound** |
| `checkBracket_eq_invalid_iff` | `invalidInput ⇔ Δt ≤ 0` or `lo ≥ hi` (real numbers) | |
| `ex172V`, `ex172Q` (defs), `ex172_psi_ends` | Example 17-2 tables: `ψ(580) = 0`, `ψ(595) = 2,549.5` | Matches the last value of the handbook's working curve (2,549) |
| `ex172_checkBracket` | the printed step at 4.5 days passes; both ends pass; `r = 2,600` is `aboveTop`; `r = −1` is `belowBottom`; `Δt = 0` and an empty bracket are invalid | Every outcome on the handbook's pond |

**What is proven, numerical, and empirical.**

- Proven (real numbers and exact fractions): everything in the table above.
- Numerical (Float, measured in `tests/PondFloat.lean`, not proven): the same outcomes on
  Example 17-2 in Float; a NaN `Δt` and a NaN inflow give `invalidInput` (the self-comparisons in
  `checkBracket` catch them); an infinite right-hand side gives `aboveTop`; `ψ` rises at all
  15,001 levels tested. When `r` is within a few units in the last place of `ψ(lo)` or `ψ(hi)`,
  Float rounding can move it across the end; this is the Float question of gap 1.
- Empirical: whether the top of the bracket (the last table row, or the top of the dam) is the
  real top of the structure is a data question.

Figure: [routing_pond_bracket.png](figures/routing_pond_bracket.png).

## Step 7: bisection for one step (`Bisection.lean`, Stage A)

Bisection solves `f(x) = r` for a function that never falls, starting from a bracket with
`f(a) ≤ r ≤ f(b)` (which Step 6's check guarantees). Each pass halves the bracket and keeps the
half that still brackets `r`. The number of passes `n` is part of the definition, so the loop
always ends. It also stops early when `f(b) − f(a) ≤ ε` (a tolerance in flow units), or when the
midpoint is not strictly inside the bracket, which happens on a computer once the bracket is one
Float spacing wide (about 1.1 × 10⁻¹³ ft near 584 ft, after 47 passes on a 15-ft bracket).

| Theorem | Statement | Plain English |
|---|---|---|
| `bisect`, `mid` (defs) | `n` passes; keep `[m, b]` if `f(m) ≤ r`, else `[a, m]`; stop if `f(b) − f(a) ≤ ε` or the midpoint is not strictly inside | The solver for one step |
| `mid_mem`, `mid_mem_Icc` | the midpoint lies inside the bracket | |
| `bisect_invariant` | `a ≤ a′ ≤ b′ ≤ b` and `f(a′) ≤ r ≤ f(b′)` | **The answer is never lost**: the final bracket still contains it |
| `bisect_width` | `f(b′) − f(a′) ≤ ε` or `b′ − a′ ≤ (b − a)/2ⁿ` | Each pass halves the bracket |
| `root_mem_bisect` | `f` rising strictly, `f(x) = r` ⇒ `a′ ≤ x ≤ b′` | The exact level is in the final bracket |
| `mid_bisect_error` | `|mid − x| ≤ (b′ − a′)/2` | **Level error** of the returned answer |
| `resid_bisect` | `|f(mid) − r| ≤ f(b′) − f(a′)` | **Residual bound**: the solver can compute it and report it |
| `resid_bisect_of_slope` | slope of `f` at most `K` ⇒ `|f(mid) − r| ≤ max(ε, K(b − a)/2ⁿ)` | With Step 5's `maxSlope` or Module 5's `riserQ_lipschitz`, a bound before running |
| `width_le_of_pow` | `2ⁿ ≥ (b − a)/δ` ⇒ `(b − a)/2ⁿ ≤ δ` | **How many passes**: 34 for a 10-ft bracket and 10⁻⁹ ft |

## Step 8: the routing solver (`Solver.lean`, Stage A)

Each step checks the bracket (Step 6), runs `n` bisection passes, and reports the level, the
final bracket and the residual bound `ρ = ψ(b′) − ψ(a′)`. The route runs the steps in order and
stops at the first step that cannot be solved, returning the step number and the reason
(`invalidInput`, `belowBottom`, `aboveTop`); it never returns a made-up number.

| Theorem | Statement | Plain English |
|---|---|---|
| `StepResult`, `solveStep`, `routeFrom`, `route`, `levels`, `resids` (defs) | | The executable solver |
| `solveStep_ok` | result ⇒ level in the bracket, `|ψ(level) − r| ≤ ρ`, `ρ ≤ ε` or width `≤ (hi − lo)/2ⁿ` | What one solved step guarantees |
| `solveStep_error` | an error is the bracket check's error | **Failures are sound** (Step 6's `no_root_of_…`) |
| `solveStep_level_error` | `|level − exact| ≤ (b′ − a′)/2` | |
| `routeFrom_ok`, `route_ok` | route succeeds ⇒ `N` results, every level in `[lo, hi]`, step `j` misses eq. 17-3 by at most `ρ_j` | What a whole route guarantees |
| `step_mass_error` | `Δt (ψ(h₂) − r)` = that step's volume error | A residual is a volume error |
| `approx_mass_balance` | `|inflow vol − outflow vol − ΔV| ≤ Δt Σ ρ_j` | **Approximate mass balance**: the solver's mass error is bounded by numbers it reports |
| `abs_sub_le_of_sameSign`, `sameSign_of_monotone`, `psi_sub`, `phi_sub` | | Helpers |
| `phi_sub_le` | storage and outflow never fall ⇒ `|φ(x) − φ(y)| ≤ |ψ(x) − ψ(y)|` | **The carried term never enlarges a difference** |
| `Q_sub_le`, `V_sub_le`, `level_sub_le` | `|ΔQ| ≤ 2|Δψ|`, `|ΔV| ≤ Δt|Δψ|`, `|Δh| ≤ (Δt/A)|Δψ|` (surface area `≥ A`) | Outflow, storage and level errors from a `ψ` error |
| `psi_diff_le` | two routings: `|Δψ_N| ≤ |Δψ_0| + Σ (|ΔI_j + ΔI_{j+1}|/2 + ρ_j + σ_j)` | **Errors do not grow faster than they are made**, for every `Δt > 0`; covers inflow errors too |
| `route_error` | computed vs exact routing: `|Δψ_N| ≤ Σ ρ_j`, `|ΔQ_N| ≤ 2 Σ ρ_j` | **The solver's error against the exact answer**, from reported numbers |
| `ex172In`, `ex172Run`, `ex172RunCheck` (defs), `ex172_run` | Ex. 17-2, 0–4.5 days, from the inflow alone (30 passes): every `ρ ≤ 0.001` ft³/s, every outflow within 1 ft³/s of the printed column | **The solver reproduces the handbook** (exact fractions, kernel-checked) |
| `ex172_run_errors` | 20× inflow ⇒ `aboveTop` in step 2; 5-day step from 590 ft with no inflow ⇒ `belowBottom` in step 0; `Δt = 0` ⇒ `invalidInput` | Named failures with the step number |

**What is proven, numerical, and empirical.**

- Proven (real numbers and exact fractions): everything in the two tables above. The non-growth
  result needs storage and outflow that never fall with level (true for Module 4's storage and
  Module 5's riser, `riserPond_psi`, and for checked tables, `tablePond_psi`); it holds for every
  `Δt > 0`, so errors are never amplified whatever the time step (accuracy still depends on
  `Δt`; that is not proven here). The handbook's `Δt ≤ 2S/O` condition is about the bracket
  bottom (Step 6).
- Numerical (Float, measured in `tests/SolverFloat.lean`, not proven): on Ex. 17-2 to 4.5 days,
  Float levels agree with the exact-fraction run to 1.1 × 10⁻¹³ ft and every Float residual bound
  is below 1.9 × 10⁻¹¹ ft³/s; the Float loop stops by itself after 47 passes (200 passes give the
  same result); a NaN inflow is reported as `invalidInput` and an infinite inflow as `aboveTop`, at
  the step that first uses it. A five-acre riser pond with a 400 ft³/s triangular inflow routes
  144 steps with outflow never negative, peak outflow 161.5 ft³/s, and a volume error of about
  1.6 × 10⁻⁸ ft³ out of 4.3 million ft³, inside `Δt Σ ρ ≈ 4.6 × 10⁻⁷` ft³.
- Empirical: none added here. The solver reproduces the equations; whether the equations
  describe a real pond is Modules 4 and 5's question.

Figure: [routing_bisection.png](figures/routing_bisection.png).

## Step 9: what rounding can do (`FloatModel.lean`, `FloatRun.lean`, Stage A)

Lean cannot prove anything about its `Float` type, so a real-number proof is never a proof about
the Float run. This step does the next best thing. It proves bounds for real numbers that obey
the **standard rounding model** of numerical analysis (Higham 2002, §2.2): every `+ − × ÷`
returns the exact result times `(1 + δ)` with `|δ| ≤ u`, and `u = 2⁻⁵³` for IEEE-754 double
precision. That the hardware obeys the model (no overflow, no subnormal numbers) is an
assumption. The tests then check the bounds against actual Float runs, reading every Float's
exact value from its bits.

| Theorem | Statement | Plain English |
|---|---|---|
| `Rounded` (def), `Rounded.abs_sub_le`, `Rounded.exact` | `x̃ = x(1 + δ)`, `|δ| ≤ u` | The rounding model |
| `round_err`, `div_err` | rounding an inexact result: `|s − z| ≤ (1 + u) e + u|z|` | How errors pass through one operation |
| `psi_eval_err`, `phi_eval_err` | `|ψ̃ − ψ| ≤ (1 + u)²(η_V/Δt + η_Q/2) + 3u(|V|/Δt + |Q|/2)` | Error in `ψ` and `φ` from errors in storage and outflow |
| `rhs_eval_err` | error in the known side `r` | |
| `mul_near_one`, `five_factor` | products of `(1 + δ)` factors stay within `6u` of 1 | Helpers |
| `lerp_eval_err` | computed table reading within `8u(|y₀| + |y₁ − y₀|)` of the exact one | **Rounding error of a table lookup** |
| `bisect_invariant` (Step 7) | holds for any ordered numbers and any arithmetic | **Rounding cannot make bisection lose the answer** |
| `rounded_step_resid`, `rounded_step_resid'` | `|ψ(m) − r| ≤ ρ̃/(1 − u) + η + η_r` | **A rounded step is still certified**, by the number it reports plus evaluation error |
| `rounded_step_level` | `|m − x| ≤ (b′ − a′) + (η + η_r)/s` when `ψ` rises at least `s` per foot | Level error of a rounded step |
| `rounded_route_error` | `|ψ(h_N) − ψ(x_N)| ≤ Σ(ρ̃_j/(1 − u) + η + η_{r,j})`, outflow twice that | **Error of a whole rounded route** (Step 8's non-growth theorem) |
| `FloatRun.toRat`, `unitRoundoff` (defs) | the exact fraction a Float stores; `u = 2⁻⁵³` | For tests: compare with exact answers for the same stored numbers |
| `FloatRun.validateF` (def) | rejects the first NaN or infinite row, then `Table.validate` | Float table check |

**What is proven, numerical, and empirical.**

- Proven (real numbers under the rounding model): everything in the table above. Not proven:
  that Lean's `Float` follows the model; that no intermediate value overflows or goes subnormal.
- Numerical (measured in `tests/FloatModelCheck.lean`): on Example 17-2's tables as stored in
  double precision, the Float `ψ` is within the proven bound at all 3,001 levels tested (largest
  error 3.4 × 10⁻¹³ ft³/s, at most 0.15 of the bound; 102 levels exact). Over 9 routing steps,
  the difference between the Float route and the exact route stays below 1.2 × 10⁻¹¹ ft³/s; the
  proven bound grows from 1.9 × 10⁻¹¹ to 1.9 × 10⁻¹⁰ ft³/s. `toRat` decodes known values
  exactly (0.1, 2⁸⁰, the smallest subnormal); `validateF` rejects NaN and ∞ rows by number.
- Input error is separate: most decimal table entries cannot be stored exactly (581.2 ft is
  stored as 581.2000000000000455 ft). The tests above compare with exact answers for the stored
  numbers; Step 8's tests compare with the decimal table and found 1.1 × 10⁻¹³ ft.
- Empirical: none.

Figure: [routing_float_model.png](figures/routing_float_model.png).

## Benchmark: NEH Examples 17-1 and 17-2 from the inflow alone (`Benchmark.lean`, Stage A)

`Example.lean` checks each printed row from the printed row before it. This benchmark uses
nothing printed except the inflow column and the reach or reservoir tables, and computes every
outflow from the start, as design software would. The handbook rounds to whole ft³/s and carries
the rounded values forward; these runs do not round.

| Theorem | Statement | Plain English |
|---|---|---|
| `oStep`, `oRun` (defs) | `O₂ = P⁻¹((I₁ + I₂)/2 + P(O₁) − O₁)` through checked table lookups | The handbook's outflow form, with the inverse read exactly from the swapped table |
| `maxDev` (def) | largest `|computed − printed|` | |
| `ex171Run` (def), `ex171_bench` | Ex. 17-1: all 19 outflows within 0.85 ft³/s of Table 17-7; peak 3,826.2 at 3.0 h (printed 3,827 at 3.0 h) | **Example 17-1 reproduced** |
| `ex172P`, `ex172ORun` (defs), `ex172_bench_O` | Ex. 17-2, outflow form with both curve changes: all 35 outflows within 0.52 ft³/s of Table 17-12 | **Example 17-2 reproduced (handbook's method)** |
| `ex172HRun` (def), `ex172_bench_H` | Ex. 17-2, level form (Step 8's bisection solver on Table 17-11's columns): all 35 outflows within 0.51 ft³/s; peak outflow 364.1–364.2 (printed 364); peak level 589.89–589.90 ft (printed 589.9); peak storage 647.9–648.0 ft³/s-days (printed 646.4) | **Example 17-2 reproduced by the verified solver** |

The one larger difference, peak storage 647.9 against the printed 646.4 ft³/s-days, is the
handbook's rounding: it reads peak storage from the rounded peak outflow 364 ft³/s (589.875 ft,
646.42 ft³/s-days; `neh_round_trip`). Between 588.5 and 590 ft the outflow rises only 8 ft³/s per
foot while storage rises 77.5 ft³/s-days per foot, so dropping 0.16 ft³/s of outflow moves the
level 0.02 ft and the storage 1.5 ft³/s-days.

**What is proven, numerical, and empirical.**

- Proven (exact fractions, kernel-checked): the three runs and the stated deviations. These are
  checks of computations on fixed data, not theorems for all ponds; the general guarantees are
  Steps 5 to 8.
- Numerical (Float, `tests/BenchmarkFloat.lean`): the same code on Float agrees with the exact
  runs to below 10⁻⁹ ft³/s (outflow form) and 10⁻⁶ ft (level form, where the exact run stops
  after 30 passes), and meets the same tolerances against the printed tables.
- Empirical: whether Table 17-11 describes the real reservoir is outside this check.

Figure: [routing_benchmark_ex172.png](figures/routing_benchmark_ex172.png).

## Theorem network

The network (Mermaid diagram and table) is in [network.md](network.md); one picture per step:
`network_Continuity.png`, `network_LevelPool.png`, `network_Muskingum.png`,
`network_Cunge.png`, `network_Example.png`, `network_Table.png`, `network_Pond.png`,
`network_Bisection.png`, `network_Solver.png`, `network_FloatModel.png`, `network_FloatRun.png`, `network_Benchmark.png`.
