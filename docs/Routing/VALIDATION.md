# Validation of the routing formulas

Author: Eswar Chandra Pudur Vrushailapathi.

Edition checked, downloaded from directives.nrcs.usda.gov and read from the PDF (equations read
from the rendered pages, since text extraction drops them):

- NEH Part 630, Chapter 17, Flood Routing (210-VI-NEH, Amend. 69, April 2014).

FHWA sources were not reachable from the build sandbox (www.fhwa.dot.gov is blocked there).
The Convex and Modified Att-Kin methods are named in Chapter 17 without equations and are not
formalized.

## 1. Formulas

| Formula | Lean | Source, page | Matches |
|---|---|---|---|
| `Δt(Ī − Ō) = ΔS` (eq. 17-1) | `continuity_iff_average` | p. 17-9 | yes |
| `Δt/2 (I₁ + I₂) − Δt/2 (O₁ + O₂) = S₂ − S₁` (eq. 17-2) | `Continuity` | p. 17-9 | yes |
| `(I₁ + I₂)/2 + (S₁/Δt − O₁/2) = S₂/Δt + O₂/2` (eq. 17-3) | `continuity_iff_indication` | p. 17-9 | yes; proved equivalent to eq. 17-2 |
| Negative outflows when `Δt > 2S₂/O₂` | `recession_nonneg_iff`, `half_le_iff_dt_le` | pp. 17-10/11 | yes; the handbook's empirical rule, proved for the recession with no inflow |
| Working curve left of the line of equal values ⇒ smaller `Δt` | `le_indication_iff` | p. 17-11 | yes; same condition as the line above |
| `Tt = LA/(3600Q)` (eq. 17-4) | `ex171_travel_time` | p. 17-11 | yes |
| `S = K[XI + (1 − X)O]` (eq. 17-6); "When X equals zero … S is KO" | `muskStorage`, `musk_X0_eq_indication` | p. 17-27 | yes |
| `O₂ = C₁I₁ + C₂I₂ + C₃O₁` (eq. 17-7) | `musk_step_iff` | p. 17-27 | yes; derived from eqs. 17-5 and 17-6 |
| `C₁, C₂, C₃, C₀` (eqs. 17-8 to 17-11); sum 1.0 | `mC0`–`mC3`, `mC_sum` | p. 17-27 | yes |
| `μ = Q/(2TS₀)` (17-16), `μₙ = cΔx(½ − X)` (17-18), equal (17-19) | `mcX_iff_diffusivity` | p. 17-28 | yes |
| `X = ½(1 − Q/(TS₀cΔx))` (eq. 17-20) | `mcX` | p. 17-28 | yes |
| `Δx = 0.5(cΔt + Q/(TS₀c))` (eq. 17-21) | `ex174_dx` | p. 17-29 | used in the check |
| `K = Δx/c` (eq. 17-22); X "may be positive or negative" | `courant_eq_dt_div_K`, `mcX_nonneg_iff` | p. 17-29 | yes |
| `Q = xA^m`, `c = dQ/dA = mQ/A = mV` (eqs. 17-23 to 17-26) | `celerity_hasDerivAt`, `celerity_eq_mV` | pp. 17-29/30 | yes |
| `m < 1` unrealistic, wave slower than water | `velocity_lt_celerity_iff` | p. 17-30 | yes |
| "m is inversely related to the travel time" | `cungeK_strictAntiOn` | p. 17-30 | yes |
| Wide channel `m = 5/3` (eq. 17-28) | `wide_channel_celerity` | p. 17-30 | yes |
| `(1/T)∂Q/∂x + ∂d/∂t = 0` (eq. 17-14) with `c = dQ/dA` | `kinematic_wave` | p. 17-28 | yes |
| `Cg = cΔt/Δx = Δt/K` (eqs. 17-32, 17-33) | `courant`, `courant_eq_dt_div_K` | p. 17-33 | yes; factor 3,600 dropped (one time unit) |
| `Dg = Q/(TScΔx)` (17-34), `Dg = 1 − 2X` (17-35) | `gridReynolds`, `gridReynolds_eq` | p. 17-33 | yes |
| `Dg(critical) = e^{2.3Cg}` (eq. 17-36) | `criticalDg` | p. 17-33 | yes |

## 2. Example 17-1: channel reach, storage-indication (pp. 17-11 to 17-17)

| Quantity | Lean | Result | NEH prints |
|---|---|---|---|
| Travel time `10000·234/(3600·800)` | `ex171_travel_time` | 0.8125 h | 0.813 h |
| Table 17-5 column 5 = column 4 + column 2 | `ex171_working_curve` | all 10 rows exact | |
| `S/Δt − O/2` at the nodes | `ex171_carry` | 0, 118.6, 198.9, …, 9,263.9: increasing | |
| Column 3 = average inflow, rounded | `ex171_avg` | all 18 rows (halves rounded up) | |
| Column 4 by eq. 17-3 | `ex171_col4`, `ex171_col4_off_by_one` | exact in 14 rows | off by 1 at 3.0, 3.5, 4.0, 9.0 h (e.g. "4,063 + 8,614 − 3,620 = 9,056"; the sum is 9,057) |
| Column 5 by interpolation in Table 17-5 | `ex171_outflow`, `ex171_outflow_two` | rounds to the printed value in 16 rows | 3.0 h: 3,826.3 vs 3,827; 3.5 h: 3,645.6 vs 3,645 |
| Rising rule (`outflow_rises_iff`) | `ex171_rises` | all 18 rows | |
| Peaks | `ex171_peak` | outflow 3,827 at 3.0 h, inflow 5,000 at 2.0 h | |

## 3. Example 17-2: reservoir, storage-indication (pp. 17-17 to 17-25)

| Quantity | Lean | Result | NEH prints |
|---|---|---|---|
| Table 17-11 working curves = `S/Δt` + `O/2` | `ex172_working_curves` | within 1 in every row | columns rounded separately (e.g. 848 + 75 vs 922) |
| `S/Δt − O/2`, both curves | `ex172_carry` | starts at 0, increasing | "the line of equal values is well to the left of the working curves" |
| Column 3 = average inflow, rounded | `ex172_avg` | all 32 rows (halves to the even neighbour) | |
| Column 4 by eq. 17-3 | `ex172_col4`, `ex172_col4_close` | exact in 28 of 32 rows | 2.0 d: 245 vs 246; 5.1 d: 6,085 vs 6,083; 5.6 d: 6,454 vs 6,455; 8.0 d: 860 vs 861 |
| Column 5 by interpolation | `ex172_outflow`, `ex172_outflow_two` | rounds to the printed value in 33 of 35 rows | 1.5 d: 19.51 vs 19; 7.5 d: 147.53 vs 147 |
| Curve change at 4.5 d | `ex172_switch_4_5` | 2,784 from the unrounded outflow 115.44; 2,764 from the printed 115 | 2,784 |
| Curve change at 6.0 d | `ex172_switch_6_0` | 1,295 from the unrounded outflow 354.93; 1,296 from the printed 355 | 1,295 |
| Rising rule | `ex172_rises` | all 32 routing rows | |
| Peaks | `ex172_peak` | outflow 364 at 5.3 and 5.4 d; inflow 2,002 at 5.0 d; inflow 393 → 312 across them | 364 |
| Peak storage, elevation, volume | `ex172_peak_storage` | 646.42 ft³/s-d, 589.875 ft, 1,281.8 acre-ft | 646.4, 589.9, 1,282 |

## 3b. Examples 17-1 and 17-2 from the inflow alone (Stage A, `Benchmark.lean`)

Sections 2 and 3 check each printed row from the printed row before it. Here every outflow is
computed from the start using only the inflow column and the reach or reservoir tables. The
handbook rounds to whole ft³/s and carries its rounded values forward; these runs do not round.

| Run | Lean | Largest difference from the printed outflow | Peaks: computed vs printed |
|---|---|---|---|
| Ex. 17-1, outflow form, Table 17-5 | `ex171_bench` | 0.85 ft³/s (19 rows; 0.845 at 3.0 h) | 3,826.2 vs 3,827 ft³/s, both at 3.0 h |
| Ex. 17-2, outflow form, both curve changes | `ex172_bench_O` | 0.52 ft³/s (35 rows; 0.519 at 8.0 d) | |
| Ex. 17-2, level form, bisection solver on Table 17-11 | `ex172_bench_H` | 0.51 ft³/s (35 rows) | outflow 364.16 vs 364; level 589.894 vs 589.9 ft; storage 647.9 vs 646.4 ft³/s-d |

The storage difference comes from the handbook reading peak storage at the rounded peak outflow
364 (see the Routing README, Benchmark section).

## 4. Example 17-4: Muskingum-Cunge (pp. 17-37 to 17-42)

| Quantity | Lean | Result | NEH prints |
|---|---|---|---|
| `c = 1.3873 · 684.18/220.9` | `ex174_celerity` | 4.2968 | 4.297 ft/s |
| `Δx` (eq. 17-21) | `ex174_dx` | 2,735.0 | 2,735 ft (formula printed with "684.118" for 684.18) |
| `X` with `Δx = 2,600` | `ex174_X` | −0.2545 to −0.2535 | −0.254 |
| `K = 2600/4.297` | `ex174_K` | 605.07 to 605.08 s | 605.07 s |
| `C₀, C₁, C₂, C₃` from `X = −0.254`, `K = 605.07` | `ex174_coeffs` | each within 0.0005 | 3.103, 0.028, 0.355, 0.617 |
| Sum | `ex174_sum` | 1 exactly (and 0.028 + 0.355 + 0.617 = 1) | 1.00 |
| `Cg`, `Dg` | `ex174_Cg_Dg` | 0.5950, 1.508 | 0.595, 1.508 |
| `Dg` below `e^{2.3Cg}` | `ex174_within_limit` | `e^{2.3Cg} > 3.3 > 1.508` | 3.93 |
| Coefficients non-negative | `ex174_nonneg` | `0.508 ≤ 0.595 ≤ 2.508` | |
| Table 17-18 by eq. 17-7 with the printed coefficients | `ex174_table`, `ex174_table_round` | all 36 rows within 0.0065; 33 within 0.005 | rows at 11.2, 11.4, 11.5 h differ by 0.0051 to 0.0065 |
| Peaks | `ex174_peak` | outflow 645.72 at 13.1 h; inflow 684.18 at 12.9 h | HEC-RAS: 647 at 13.1 h (not checked) |

## 5. What the checks show

- All three examples satisfy the conditions of the theorems (`S/Δt − O/2` increasing and
  non-negative; Muskingum-Cunge coefficients non-negative), and in all three the outflow peak is
  lower than the inflow peak and occurs where the falling inflow crosses the outflow, as
  `outflow_le_inflow_peak`, `muskRoute_le` and `peak_on_inflow` say.
- Every differing printed value is a rounding difference of at most 2 ft³/s (storage-indication)
  or 0.0065 ft³/s (Muskingum-Cunge).
