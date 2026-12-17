# Time of concentration in plain English

Author: Eswar Chandra Pudur Vrushailapathi.

Lean folder: `StormwaterLean/TimeOfConcentration/`.
Sources: TR-55 (1986) Chapter 3, Eqs. 3-1 to 3-4, Example 3-1, Appendix F; NEH Part 630
Chapter 15 (draft, October 2008), Eqs. 15-2, 15-3a, 15-3b. Page numbers: [VALIDATION.md](VALIDATION.md).

**Units (as in TR-55):** lengths in feet, velocities in ft/s, times in hours, slopes in ft/ft
(the lag method's slope `Y` is in percent), rainfall and retention in inches. The constants
3600, 0.007, 16.1345, 20.3282, 1.49, 1900 are specific to these units.

The time of concentration `Tc` is the time for runoff to travel from the hydraulically most
distant point of the watershed to the outlet. TR-55 computes it as the sum of travel times
along a flow path made of sheet flow, shallow concentrated flow and channel flow segments.
NEH 630 Chapter 15 also offers a one-line alternative, the watershed lag method, driven by the
curve number. This module formalizes both and compares them.

| File | Step | Content |
|---|---|---|
| `Basic.lean` | 1 | Travel time `Tt = L/(3600 V)` and `Tc = ΣTt` |
| `SheetFlow.lean` | 2 | Sheet flow, TR-55 Eq. 3-3 |
| `Kinematic.lean` | 2b | Derivation of the kinematic-wave sheet flow time from Manning + continuity |
| `Manning.lean` | 3 | Manning's equation, shallow concentrated flow, a whole flow path |
| `Lag.lean` | 4 | NEH 630 lag method, linked to Module 1's `S = 1000/CN − 10` |
| `Compare.lean` | 5 | Lag method against the segment method |
| `Example.lean` | check | TR-55 Example 3-1 reproduced from the definitions |

## Symbols

| Symbol | Meaning | Lean name |
|---|---|---|
| L, ℓ | flow length (ft) | `L`, `ℓ` |
| V | average velocity (ft/s) | `V` |
| Tt | travel time of one segment (h) | `Tt`, `sheetTt`, `shallowTt`, `channelTt` |
| Tc | time of concentration (h) | `TcSum`, `pathTc`, `lagTc` |
| n | Manning's roughness | `n` |
| s | slope (ft/ft) | `s` |
| P₂ | 2-year 24-hour rainfall (in) | `P2` |
| R | hydraulic radius (ft) | `R` |
| Y | average watershed slope (%) | `Y` |
| S | potential maximum retention (in), from Module 1 | `S`, `NRCS.S CN` |

## Step 1: travel time and Tc as a sum (TR-55 Eqs. 3-1, 3-2)

| Theorem | What it says | Why a hydrologist cares |
|---|---|---|
| `Tt` (def) | `Tt = L / (3600 V)` | Time = distance / speed, in hours |
| `Tt_pos`, `Tt_nonneg` | Positive length at positive speed takes positive time | Sanity |
| `Tt_strictMono_L` | Longer reach, longer time | Sanity |
| `Tt_strictAnti_V` | Faster flow, shorter time | Sanity |
| `Tt_add_L` | Two pieces at the same speed: times add | Splitting a uniform reach changes nothing |
| `Tt_scale_V`, `Tt_scale_L` | Speed ×k gives time ÷k; length ×k gives time ×k | Exact proportionality |
| `TcSum` (def) | `Tc = Tt₁ + ⋯ + Ttₘ` | TR-55 Eq. 3-2 |
| `TcSum_nil`, `TcSum_cons` | An empty path takes 0 h; adding a segment adds its time | The sum, one segment at a time |
| `TcSum_append` | Joining two paths adds their Tc | Additivity of segments |
| `TcSum_perm` | Listing order does not matter | Sanity |
| `TcSum_nonneg`, `TcSum_pos` | Tc ≥ 0, and > 0 for a real path | Sanity |
| `le_TcSum_of_mem` | No segment takes longer than the whole path | Sanity |
| `TcSum_map_le` | If every segment gets slower, Tc does not decrease | Monotonicity |
| `TcSum_map_mul` | Scaling every segment time scales Tc | Linearity |
| `reachTc`, `totalLength` (defs) | Tc of a path of (length, velocity) reaches; its total length | A worksheet as a list |
| `reachTc_bounds` | With all speeds in [Vmin, Vmax], Tc is between L/(3600 Vmax) and L/(3600 Vmin) | A quick bracket on any Tc |
| `reachTc_scale_V` | All speeds ×k gives Tc ÷k | Uniform speed-up |

Network: [network_Basic.png](network_Basic.png)

## Step 2: sheet flow (TR-55 Eq. 3-3)

`Tt = 0.007 (nL)^0.8 / (P₂^0.5 s^0.4)`. TR-55 (1986) limits sheet flow to 300 ft; later NRCS
guidance uses 100 ft. No theorem below depends on that limit.

| Theorem | What it says | Why a hydrologist cares |
|---|---|---|
| `sheetTt` (def) | TR-55 Eq. 3-3 | The formula |
| `sheetTt_pos` | Sheet flow time is positive | Sanity |
| `sheetTt_strictMono_n` | Rougher surface, longer time | Sanity |
| `sheetTt_strictMono_L` | Longer sheet flow, longer time | Sanity |
| `sheetTt_strictAnti_P2` | Wetter climate (larger P₂), shorter time | More rain, deeper faster flow |
| `sheetTt_strictAnti_s` | Steeper, shorter time | Sanity |
| `sheetTt_scale_n`, `sheetTt_scale_L` | n ×k or L ×k gives time ×k^0.8 | Doubling length gives ×1.74, not ×2 |
| `sheetTt_scale_P2` | P₂ ×k gives time ÷k^0.5 | Exact rainfall sensitivity |
| `sheetTt_scale_s` | s ×k gives time ÷k^0.4 | Exact slope sensitivity |
| `sheetTt_eq_manning_ratio` | `Tt = 0.007 (nL/√s)^0.8 / √P₂` | n and s enter only as n/√s, as in Manning |
| `sheetTt_roughness_slope_tradeoff` | n ×k with s ×k² leaves the time unchanged | Twice as rough on a slope 4× steeper: same time |
| `rpow_add_lt_add_rpow_of_lt_one` | `(a+b)^p < a^p + b^p` for 0 < p < 1 | Helper |
| `sheetTt_subadditive` | One reach of L₁+L₂ takes less than two separate reaches L₁ and L₂ | Splitting sheet flow inflates Tc |
| `sheetTt_split_equal` | k equal pieces give exactly k^0.2 times the time | +15% for 2 pieces, +32% for 4 |
| `sheetV` (def) | Implied velocity L/(3600 Tt) | Average sheet flow speed |
| `sheetTt_eq_Tt` | Eq. 3-3 is Eq. 3-1 with that velocity | Consistency |
| `sheetV_eq` | `V = L^0.2 √P₂ s^0.4 / (25.2 n^0.8)` | Closed form |
| `sheetV_strictMono_L` | Implied speed grows with length | Sheet flow accelerates downslope |

Network: [network_SheetFlow.png](network_SheetFlow.png).
Figures: [tc_sheet_length](figures/tc_sheet_length.png), [tc_sheet_split](figures/tc_sheet_split.png).

## Step 2b: where the sheet flow formula comes from (kinematic wave)

Assumptions: a plane of unit width under constant rainfall excess `i`; Manning friction
`q = α y^(5/3)` with `α = 1.49 √s / n`; at equilibrium continuity gives `q(x) = i x`;
disturbances travel at `c = dq/dy`.

| Theorem | What it says | Why a hydrologist cares |
|---|---|---|
| `kwDepth` (def) | Equilibrium depth `y(x) = (ix/α)^(3/5)` | Depth profile down the plane |
| `kwDepth_discharge` | `α y(x)^(5/3) = i x` | Continuity + Manning hold at every point |
| `kwCelerity` (def) | `c = (5/3) α y^(2/3)` | Kinematic wave speed |
| `hasDerivAt_manning_discharge` | `c` is exactly `dq/dy` | Celerity is not assumed, it is derived |
| `kwCelerity_kwDepth` | `c(x) = (5/3) α^(3/5) i^(2/5) x^(2/5)` | Speed along the plane |
| `kwTravelTime` (def) | `tₑ = ∫₀ᴸ dx / c(x)` | Travel time from top to outlet |
| `kwTravelTime_eq` | **`tₑ = (L/α)^0.6 / i^0.4`** | The classical time of equilibrium, derived by integration |
| `kwTe` (def), `kwTe_eq` | `tₑ = (nL/(1.49√s))^0.6 / i^0.4` | In TR-55 units; n and s again only as n/√s |
| `kwTe_strictMono_n`, `kwTe_strictAnti_s` | Rougher slower, steeper faster | Same directions as Eq. 3-3 |
| `kwTe_scale_L` | Length ×k gives time ×k^0.6 | TR-55's 0.8 exponent is not the kinematic 0.6 |

TR-55 then replaces the intensity `i` by an empirical relation with P₂ (Overton and Meadows);
that fitting step is not a derivation and is not formalized.
Network: [network_Kinematic.png](network_Kinematic.png). Figure: [tc_kinematic_vs_tr55](figures/tc_kinematic_vs_tr55.png).

## Step 3: shallow concentrated and channel flow (TR-55 Eq. 3-4, Figure 3-1, Appendix F)

| Theorem | What it says | Why a hydrologist cares |
|---|---|---|
| `manningV` (def) | `V = 1.49 R^(2/3) √s / n` | TR-55 Eq. 3-4 |
| `manningV_pos` | Velocity is positive | Sanity |
| `manningV_strictMono_R` | Bigger hydraulic radius, faster | Sanity |
| `manningV_strictAnti_n` | Rougher, slower | Sanity |
| `manningV_strictMono_s` | Steeper, faster | Sanity |
| `manningV_scale_s` | Slope ×k gives velocity ×√k | Exact |
| `channelTt` (def), `channelTt_pos`, `channelTt_scale_s` | Channel travel time; positive; slope ×k gives time ÷√k | Channel segment |
| `shallowVUnpaved`, `shallowVPaved`, `shallowV`, `shallowK` (defs) | `V = 16.1345 √s`, `V = 20.3282 √s` | Figure 3-1 / Appendix F |
| `shallowV_eq`, `shallowK_pos`, `shallowV_pos` | Form `K √s`, K > 0, V > 0 | Sanity |
| `shallowV_strictMono_s` | Steeper, faster | Sanity |
| `shallowV_paved_gt_unpaved` | Paved is faster than unpaved at the same slope | Sanity |
| `shallowV_paved_ratio` | Paved = 1.26 × unpaved at every slope | A fixed ratio |
| `shallowTt` (def), `shallowTt_pos`, `shallowTt_scale_s` | Shallow flow travel time; positive; slope ×k gives time ÷√k | Shallow segment |
| `rpow_two_thirds_cube`, `rpow_04_bounds`, `rpow_02_bounds` | Numerical brackets for 0.4^(2/3), 0.2^(2/3) | Helpers |
| `manningVk` (def), `manningV_eq_k` | Manning with a general unit constant k | Helper |
| `unpaved_coeff_eq_manning_1486` | 16.1345 = Manning with k = 1.486, n = 0.05, R = 0.4 ft (within 0.0001) | Where the constant comes from |
| `paved_coeff_eq_manning_1486` | 20.3282 = Manning with k = 1.486, n = 0.025, R = 0.2 ft (within 0.0001) | Same |
| `unpaved_coeff_with_149`, `paved_coeff_with_149` | With 1.49 the constants would be > 0.04 ft/s higher | Appendix F used 1.486, Eq. 3-4 prints 1.49 |
| `Segment` (type), `Segment.time`, `Segment.Valid`, `Segment.scaleSlope` | A flow path segment: sheet, shallow or channel | The TR-55 worksheet row |
| `Segment.time_pos` | Every valid segment takes positive time | Sanity |
| `Segment.time_scaleSlope_bounds` | Slope ×k (k ≥ 1) divides a segment's time by between k^0.4 and k^0.5 | Exact slope sensitivity per segment |
| `pathTc` (def) | Tc of a list of segments | Worksheet 3 total |
| `pathTc_append` | Joining paths adds Tc | Additivity |
| `pathTc_pos` | Tc > 0 for a real path | Sanity |
| `pathTc_scaleSlope_bounds` | Every slope ×k (k ≥ 1): Tc ÷ between k^0.4 and k^0.5 | Slope elasticity of Tc is between −0.5 and −0.4 |
| `pathTc_scaleSlope_le` | Steeper everywhere, Tc never longer | Monotonicity for a whole path |

Network: [network_Manning.png](network_Manning.png). Figures: [tc_shallow_velocity](figures/tc_shallow_velocity.png), [tc_slope_elasticity](figures/tc_slope_elasticity.png).

## Step 4: the watershed lag method (NEH 630 Eqs. 15-2, 15-3a, 15-3b)

`L = ℓ^0.8 (S+1)^0.7 / (1900 √Y)`, `Tc = L / 0.6`, with `S = 1000/CN − 10` from Module 1.

NEH 630 says not to use these equations with CN below 50 or above 95. The theorems hold for
every valid CN, so they cover that range.

| Theorem | What it says | Why a hydrologist cares |
|---|---|---|
| `lag`, `lagTc`, `lagTcCN` (defs) | Eq. 15-3a, Eq. 15-2, and the CN form | The method |
| `lag_eq_mul_lagTc` | Lag = 0.6 Tc | Eq. 15-2 |
| `lagTc_eq` | `Tc = ℓ^0.8 (S+1)^0.7 / (1140 √Y)` | Eq. 15-3b follows from 15-3a and 15-2 |
| `lagTc_pos`, `lagTcCN_pos` | Tc > 0 for every valid CN | Sanity |
| `lagTc_strictMono_ℓ` | Longer watershed, longer Tc | Sanity |
| `lagTc_strictMono_S` | More retention, longer Tc | Sanity |
| `lagTc_strictAnti_Y` | Steeper, shorter Tc | Sanity |
| `lagTc_scale_ℓ`, `lagTc_scale_Y` | ℓ ×k gives ×k^0.8; Y ×k gives ÷k^0.5 | Exact sensitivities |
| `S_add_one_eq` | `S + 1 = (1000 − 9 CN)/CN` | The quantity raised to 0.7 |
| `one_le_S_add_one` | S + 1 ≥ 1 for valid CN | Helper |
| `lagTcCN_strictAnti` | **Higher CN, shorter Tc** (uses Module 1's `S_strictAnti`) | The link to Module 1 |
| `lagTcCN_100`, `lagTcCN_ge_100` | At CN = 100, Tc = ℓ^0.8/(1140√Y), and that is the minimum | An impervious floor |

Network: [network_Lag.png](network_Lag.png). Figure: [tc_lag_vs_CN](figures/tc_lag_vs_CN.png).

## Step 5: lag method against the segment method

To compare, the lag method's land slope `Y` (percent) is taken equal to the flow path slope
`s` (ft/ft): `Y = 100 s`. That identification is an assumption, stated in every theorem.

| Theorem | What it says | Why a hydrologist cares |
|---|---|---|
| `lagTc_slope_ftft` | With Y = 100 s: `Tc = ℓ^0.8 (S+1)^0.7 / (11400 √s)` | Same units as TR-55 |
| `lagTc_div_Tt_manningType` | Against any reach with `V = K√s`: ratio = `(6K/19)(S+1)^0.7 / ℓ^0.2` | **Slope cancels exactly** |
| `agreementLength` (def) | `ℓ* = (6K/19)^5 (S+1)^3.5` | Length at which the two methods agree |
| `rpow_02_lt_iff`, `rpow_02_eq_iff`, `agreementLength_eq_pow`, `lagTc_sub_Tt_manningType` | Algebra helpers | Helpers |
| `Tt_lt_lagTc_iff` | Lag Tc is longer exactly when ℓ < ℓ* | Which method is longer, for any slope |
| `lagTc_eq_Tt_iff` | They are equal exactly at ℓ = ℓ* | Unique agreement |
| `lagTc_lt_Tt_iff` | Lag Tc is shorter exactly when ℓ > ℓ* | |
| `agreementLength_strictMono_S`, `agreementLength_ge` | ℓ* falls as CN rises; its floor is (6K/19)^5 | |
| `shallowTt_eq_manningType`, `channelTt_eq_manningType` | Shallow flow and channels are reaches of the form V = K√s | The comparison covers both |
| `shallowTt_unpaved_lt_lagTcCN` | Unpaved shallow flow under 3,433 ft: lag Tc is longer for every CN and slope | Universal threshold |
| `shallowTt_paved_lt_lagTcCN` | Paved shallow flow under 10,901 ft: same | Universal threshold |
| `lagTc_div_sheetTt` | Against pure sheet flow: ratio = `(S+1)^0.7 √P₂ / (79.8 n^0.8 s^0.1)` | **Length cancels exactly** |
| `agreeS`, `agreeCN` (defs) | The S and CN at which lag Tc equals a given T | |
| `lagTc_eq_iff_agreeS` | Lag Tc = T exactly at S = S* | Unique |
| `agreeS_nonneg_iff` | S* ≥ 0 exactly when T is at least the CN = 100 floor | When an agreeing CN exists |
| `agreeCN_spec` | If T ≥ floor, CN* is a valid curve number, reproduces T, and is the only one | Exactly one CN makes the methods agree |

Network: [network_Compare.png](network_Compare.png). Figures: [tc_slope_free_ratio](figures/tc_slope_free_ratio.png), [tc_agreement_length](figures/tc_agreement_length.png).

## Validation: TR-55 Example 3-1 (Worksheet 3)

Full validation table (formulas, constants, Example 3-1, a real report): [VALIDATION.md](VALIDATION.md).

| Theorem | Lean value | TR-55 prints |
|---|---|---|
| `example31_sheet` | 0.2958 < Tt < 0.2959 h | 0.30 h |
| `example31_shallow` | V = 1.61345 ft/s, 0.2410 < Tt < 0.2411 h | 1.6 ft/s, 0.24 h |
| `example31_channel_V` | 2.0469 < V < 2.0471 ft/s | 2.05 ft/s |
| `example31_channel` | 0.9905 < Tt < 0.9908 h | 0.99 h |
| `example31_Tc` | 1.527 < Tc < 1.529 h | 1.53 h |
| `rpow_frac_bounds`, `sqrt_bounds`, `sqrt_001`, `example31Path` | Helpers and the path itself | |

Network: [network_Example.png](network_Example.png). Figure: [tc_example31](figures/tc_example31.png).

## Patterns noticed while proving

Observations, not claims of novelty. Each is a proved theorem.

1. **Sheet flow and the lag method share the length exponent 0.8; shallow and channel flow share
   the lag method's slope exponent 0.5.** Consequence: against sheet flow the length cancels
   (`lagTc_div_sheetTt`), and against shallow or channel flow the slope cancels
   (`lagTc_div_Tt_manningType`).
2. **Sheet flow is not additive in length** (`sheetTt_subadditive`, `sheetTt_split_equal`):
   entering one sheet flow reach as k segments multiplies its time by k^0.2.
3. **Eq. 3-3 depends on n and s only through n/√s** (`sheetTt_eq_manning_ratio`), the same as
   the kinematic wave (`kwTe_eq`). The two differ only in the length exponent (0.8 vs 0.6).
4. **Appendix F's shallow flow constants use Manning's 1.486, while Eq. 3-4 prints 1.49**
   (`unpaved_coeff_eq_manning_1486`, `unpaved_coeff_with_149`).
5. **The slope elasticity of any TR-55 path is between −0.5 and −0.4** (`pathTc_scaleSlope_bounds`).
6. **Exactly one CN reconciles the two methods** for any path whose Tc is above the lag
   method's CN = 100 floor (`agreeCN_spec`).
