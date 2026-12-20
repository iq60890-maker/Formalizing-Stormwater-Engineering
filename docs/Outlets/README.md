# Weirs and orifices in plain English

Author: Eswar Chandra Pudur Vrushailapathi.

Lean folder: `StormwaterLean/Outlets/`.
Sources (USDA-NRCS National Engineering Handbook, downloaded from directives.nrcs.usda.gov and
read from the PDF):

- **NEH Part 650 (Engineering Field Handbook), Chapter 3, Hydraulics** (210-650-H, 2nd Ed.,
  July 2022): §650.0306 Weir Flow, pp. 650-3.46 to 650-3.55 (eqs. 3-25 to 3-31, Fig. 3-47, the
  gabion drop structure example); §650.0307 Orifice Flow, pp. 650-3.56 to 650-3.58 (Bernoulli
  derivation, eqs. 3-32 and 3-33, submerged orifices).
- **NEH Part 630, Chapter 17, Flood Routing** (210-VI-NEH, Amend. 69, April 2014), Example 17-2,
  Table 17-10 and text, pp. 17-19 to 17-20: a two-stage principal spillway.

FHWA HEC-22 and HDS-5 were not reachable from the build sandbox (www.fhwa.dot.gov is blocked
there), so nothing here is cited from them.

**Units:** the derivations hold in any consistent units. The printed coefficients (3.33, 3.1,
2.52) are for ft and ft³/s with g = 32.2 ft/s².

An outlet's rating curve tells a routing model how much water leaves a pond at each water
level. Pond outlets are built from two kinds of openings: **weirs** (water spills over a crest)
and **orifices** (water flows through a submerged opening). This module derives both equations
from Bernoulli's equation, proves the sanity properties a rating curve needs (zero at zero head,
increasing, continuous, one head per discharge), shows what the handbook's coefficients and
corrections mean, and checks the rule "the smaller capacity governs" against every row of the
NEH 630 two-stage spillway table.

| File | Step | Content |
|---|---|---|
| `Orifice.lean` | 1 | Bernoulli to Torricelli; the orifice equation `Q = C_d a √(2gh)`; monotone, continuous, square-root law, unique head; submerged orifice |
| `Weir.lean` | 2 | Weir equation by integrating orifice strips; meaning of 3.33 and 3.1; contracted weir; velocity of approach; V-notch |
| `Submergence.lean` | 3 | Villemonte submergence factor: bounds, monotonicity, the 10 % ratio |
| `Stages.lean` | 4 | Weir or orifice control; the riser's single transition head; multi-stage outlets |
| `Riser.lean` | 5 (Stage A) | The riser rating routing uses: no flow below the crest, a bound on its slope, dimensional consistency, the barrel cap (EFH eq. 3-12), and an executable form |
| `Example.lean` | check | EFH gabion drop structure; NEH 630 Table 17-10 |

No machine learning is used anywhere: every result is a proof checked by Lean. Validation
against the printed numbers: [VALIDATION.md](VALIDATION.md).

## Symbols

| Symbol | Meaning | Lean name |
|---|---|---|
| `h`, `H` | head on an orifice, head over a weir crest | `h`, `H` |
| `g` | acceleration of gravity | `g` |
| `v`, `v_t` | jet velocity, theoretical velocity `√(2gh)` | `v`, `theoryVel g h` |
| `C_c`, `C_v`, `C_d` | contraction, velocity and discharge coefficients, `C_d = C_c C_v` | `Cc`, `Cv`, `Cd` |
| `a` | orifice area | `a` |
| `C_w`, `L` | weir coefficient, crest length | `Cw`, `L` |
| `N` | number of end contractions | `N` |
| `h_v` | velocity head of the approach flow, `v²/2g` | `hv` |
| `θ`, `t` | V-notch angle, `tan(θ/2)` | `θ`, `t` |
| `r` | submergence ratio `H₂/H₁` (downstream over upstream head) | `r` |
| `W(h)`, `O(h)` | weir and orifice capacity of an inlet at water level `h` | `W`, `O` |

## Step 1: the orifice equation from Bernoulli (`Orifice.lean`)

EFH Ch. 3 derives the orifice equation in four lines from Bernoulli's equation between the
reservoir and the vena contracta, then adds two coefficients. Lean checks each line.

| Theorem | Statement | Plain English |
|---|---|---|
| `bernoulli_velocity` | Bernoulli and `v₂ ≥ 0` ⇒ `v₂ = √(2g(p₁/γ − p₂/γ + v₁²/2g − h₁))` | EFH D(2): the jet velocity is forced by the energy balance; the non-negative root is the only one |
| `velocity_free_discharge` | free outlet, still reservoir ⇒ `v = √(2g(h − h₁))` | EFH D(3) |
| `theoryVel` (def) | `v_t = √(2gh)` | Theoretical (Torricelli) velocity |
| `torricelli` | `h₁ = 0` ⇒ `v = √(2gh)` | EFH D(4): the jet falls as if dropped from the water surface |
| `theoryVel_velocity_head` | `v_t²/2g = h` | Converse: the head is all turned into velocity head |
| `orificeQ` (def) | `Q = C_d a √(2gh)` | Orifice equation, EFH eq. 3-33 |
| `orificeQ_of_coefficients` | `(C_c a)(C_v √(2gh)) = orificeQ (C_c C_v) a g h` | EFH E(3)–(4): contracted area × actual velocity; this is why `C_d = C_c C_v` |
| `orificeQ_zero` | `Q(0) = 0` | No head, no flow |
| `orificeQ_nonneg`, `orificeQ_pos` | `Q ≥ 0`; `Q > 0` for `h > 0` | Sanity |
| `orificeQ_strictMonoOn` | strictly increasing in `h ≥ 0` | More head, more flow |
| `orificeQ_continuous` | continuous in `h` | No jumps in the rating curve |
| `orificeQ_mul_area` | linear in area | Twice the opening, twice the flow |
| `orificeQ_four_mul` | `Q(4h) = 2 Q(h)` | Square-root law: four times the head only doubles the flow |
| `orificeQ_scale` | `Q(kh) = √k Q(h)` | General scaling |
| `orificeQ_sq` | `Q² = C_d² a² 2gh` | Squared form |
| `orificeHead` (def) | `h = Q²/(2g C_d² a²)` | Head needed to pass a given flow |
| `orificeQ_orificeHead` | `Q(orificeHead Q) = Q` | The head formula inverts the orifice equation |
| `orifice_head_unique` | exactly one `h ≥ 0` passes a given `Q ≥ 0` | Stage can be read from outflow, as routing needs (Module 6) |
| `submergedQ` (def) | `Q = C_d a √(2g(h_up − h_down))` | EFH F(2): a submerged orifice uses the difference of the two water levels |
| `submergedQ_lt_of_tail` | higher tailwater ⇒ less flow | Sanity |
| `submergedQ_self` | equal levels ⇒ no flow | Sanity |

The derivation, as Lean checks it:
1. Bernoulli: `v₁²/2g + p₁/γ = v₂²/2g + p₂/γ + h₁`.
2. Solve for `v₂²` and take the non-negative root.
3. Free discharge `p₂ = 0`, large tank `v₁ = 0`, `p₁/γ = h`, `h₁ = 0`: `v = √(2gh)`.
4. Actual velocity `C_v √(2gh)` (eq. 3-32) times contracted area `C_c a` gives eq. 3-33.

## Step 2: weirs, by integrating orifice strips (`Weir.lean`)

The handbook states the weir equations without deriving them. The classical derivation treats
every thin horizontal strip of the overflow as an orifice with velocity `√(2gz)`, where `z` is
the depth of the strip below the water surface, and adds up the strips. Lean carries out the
integration.

| Theorem | Statement | Plain English |
|---|---|---|
| `integral_sqrt_mul` | `∫₀ᴴ √(cz) dz = (2/3)√c H^{3/2}` | Helper: adds up strip velocities |
| `integral_sqrt_mul_add` | `∫₀ᴴ √(c(z+h_v)) dz = (2/3)√c ((H+h_v)^{3/2} − h_v^{3/2})` | Helper: the same with approach velocity |
| `weirQ` (def) | `Q = C_w L H^{3/2}` | Weir equation, EFH eq. 3-25 |
| `weirCoeff` (def) | `C_w = (2/3) C_d √(2g)` | Weir coefficient from a strip discharge coefficient |
| `weir_by_integration` | `∫₀ᴴ C_d L √(2gz) dz = weirQ (weirCoeff C_d g) L H` | Where the exponent 3/2 comes from |
| `weirQ_zero`, `weirQ_nonneg` | `Q(0) = 0`; `Q ≥ 0` | Sanity |
| `weirQ_strictMonoOn` | strictly increasing in `H ≥ 0` | More head, more flow |
| `weirQ_continuousOn` | continuous in `H ≥ 0` | No jumps |
| `weirQ_mul_length` | linear in crest length | Twice the crest, twice the flow |
| `weirQ_scale` | `Q(kH) = k^{3/2} Q(H)` | Weir flow grows faster than head |
| `weirQ_two_mul` | `Q(2H) = 2√2 Q(H)` | Double the head: about 2.83 times the flow |
| `sqrt_644_bounds` | `8.0249 < √64.4 < 8.025` | Helper: `√(2g)` at g = 32.2 ft/s² |
| `weirCoeff_eq_333_iff` | `C_w = 3.33 ⇔ C_d = 4.995/√64.4` | The sharp-crested 3.33 is the strip derivation with one specific `C_d` |
| `Cd_of_333_bounds` | that `C_d` is in `(0.6224, 0.6225)` | 3.33 means a strip discharge coefficient of about 0.622 |
| `Cd_of_31_bounds` | `C_w = 3.1 ⇔ C_d ∈ (0.5794, 0.5795)` | The soil-conservation broad-crested 3.1, read the same way |
| `effLength` (def) | `L_e = L − 0.1 N H` | End contractions, EFH eq. 3-26 |
| `contractedQ` (def) | `3.33 H^{3/2}(L − 0.2H)` | Contracted sharp-crested weir, EFH K(3)(ii) |
| `contractedQ_eq` | `contractedQ = weirQ 3.33 (effLength L 2 H) H` | The contracted formula is eq. 3-26 with two contractions |
| `contractedQ_lt_weirQ` | contracted < uncontracted | Contractions only remove flow |
| `contractedQ_hasDerivAt` | `dQ/dH = 3.33 √H (1.5L − 0.5H)` | Helper |
| `contractedQ_strictMonoOn` | increasing on `[0, 3L]` | The contracted formula behaves only while `H ≤ 3L` |
| `contractedQ_strictAntiOn` | decreasing on `[3L, ∞)` | Beyond `H = 3L` it predicts less flow for more head |
| `contractedQ_pos_iff` | `Q > 0 ⇔ H < 5L` | …and zero flow at `H = 5L`. Measuring weirs are built far inside this range |
| `weirQApproach` (def) | `C_w L (H + h_v)^{3/2}` | Velocity of approach, simple form, EFH eq. 3-27 |
| `weirQApproachFull` (def) | `C_w L ((H + h_v)^{3/2} − h_v^{3/2})` | Velocity of approach, full form, EFH eq. 3-29 |
| `weirApproach_by_integration` | strips with velocity `√(2g(z + h_v))` give eq. 3-29 | Eq. 3-29 is the exact strip integral; eq. 3-27 is a simplification |
| `weirQApproach_zero` | `h_v = 0` ⇒ both forms = eq. 3-25 | Sanity |
| `weirQ_le_approachFull_le_approach` | eq. 3-25 ≤ eq. 3-29 ≤ eq. 3-27 | Approach velocity always adds flow, and the simple form adds the most |
| `vnotch_by_integration` | `∫₀ᴴ C_d 2t(H − z)√(2gz) dz = (8/15) C_d √(2g) t H^{5/2}` | V-notch equation by integration |
| `vnotchQ` (def) | `(8/15) C_d √(2g) tan(θ/2) H^{5/2}` | Theoretical V-notch equation |
| `vnotchQ_ninety` | `θ = 90°` ⇒ `tan(θ/2) = 1` | EFH Fig. 3-57's notch |
| `vnotchEFH` (def) | `Q = 2.52 H^{2.47}` | EFH eq. 3-31 |
| `vnotch_Cd_of_252` | 2.52 as the `H^{5/2}` coefficient means `C_d ∈ (0.5887, 0.5888)` | What 2.52 corresponds to |
| `vnotchEFH_lt_iff` | `2.52 H^{2.47} < 2.52 H^{5/2} ⇔ H > 1` ft | The empirical exponent 2.47 gives less flow than the 5/2 law above 1 ft and more below |

Figures: [outlets_contracted.png](figures/outlets_contracted.png),
[outlets_vnotch.png](figures/outlets_vnotch.png).

## Step 3: submerged weirs (`Submergence.lean`)

When the tailwater rises above the crest, the weir passes less than in free flow. EFH eq. 3-28
(Villemonte) multiplies the free-flow discharge by `(1 − r^{3/2})^{0.385}`, `r = H₂/H₁`.

| Theorem | Statement | Plain English |
|---|---|---|
| `villemonte` (def) | `(1 − r^{3/2})^{0.385}` | Submergence factor, EFH eq. 3-28 |
| `submergedWeirQ` (def) | `Q_free · villemonte r` | Submerged weir discharge |
| `villemonte_zero` | factor 1 at `r = 0` | No tailwater above the crest: free flow |
| `villemonte_one` | factor 0 at `r = 1` | Tailwater level with headwater: no flow |
| `villemonte_base_mem`, `villemonte_nonneg`, `villemonte_le_one` | factor in `[0, 1]` | Sanity |
| `submergedWeirQ_le` | `0 ≤ Q_sub ≤ Q_free` | Submergence only removes flow |
| `villemonte_strictAntiOn` | strictly decreasing on `[0, 1]` | More tailwater, less flow |
| `villemonte_continuousOn` | continuous on `[0, 1]` | No jumps |
| `rpow_0385_lt_iff`, `lt_rpow_0385_iff` | `x^{0.385} < c ⇔ x^77 < c^200` | Helper: turns the exponent 0.385 = 77/200 into exact arithmetic |
| `rpow_three_halves` | `r^{3/2} = r√r` | Helper |
| `villemonte_04_lt` | factor at 0.4 is below 0.9 | At `r = 0.4` eq. 3-28 removes more than 10 % (about 10.6 %) |
| `villemonte_038_gt` | factor at 0.38 is above 0.9 | At `r = 0.38` it removes less than 10 % |
| `villemonte_ten_percent` | exactly one `r*` with factor 0.9, and `0.38 < r* < 0.40` | The 10 % ratio of eq. 3-28 is about 0.386 |

EFH J(2) says the reduction for broad-crested weirs is under 10 % when `r < 0.4`. That sentence
is about broad-crested weirs, while eq. 3-28 gives a 10 % reduction at `r ≈ 0.386`. The two are
noted side by side here, not reconciled.

Figure: [outlets_villemonte.png](figures/outlets_villemonte.png).

## Step 4: weir or orifice control, multi-stage outlets (`Stages.lean`)

A riser inlet acts as a weir at low heads and as an orifice once the water covers it. NEH 630
Table 17-10 shows that the total is not the sum of every column. The rule used here, stated
explicitly because the handbook does not write it as a formula: an inlet passes the **smaller**
of its weir and orifice capacities, and the conduit (orifice #2) caps what the stages deliver.

| Theorem | Statement | Plain English |
|---|---|---|
| `control` (def) | `min (W h) (O h)` | The smaller capacity governs |
| `control_le_weir`, `control_le_orifice` | governing ≤ each capacity | Sanity |
| `control_nonneg` | both ≥ 0 ⇒ governing ≥ 0 | Sanity |
| `control_monotoneOn` | both non-decreasing ⇒ governing non-decreasing | A valid rating curve |
| `control_strictMonoOn` | both strictly increasing ⇒ governing strictly increasing | One water level per discharge |
| `control_continuousOn` | both continuous ⇒ governing continuous | No jump where control changes, unlike switching formulas at a fixed elevation |
| `transitionHead` (def) | `h* = C_d a √(2g)/(C_w L)` | Head where a riser changes from weir to orifice control (both heads from the crest) |
| `weir_sub_orifice` | `W − O = √h (C_w L h − C_d a √(2g))` | Helper |
| `weir_le_orifice_iff` | `W ≤ O ⇔ h ≤ h*` | Below `h*` the weir is the smaller capacity |
| `control_riser` | weir governs for `h ≤ h*`, orifice for `h ≥ h*` | The riser rating in two pieces |
| `weir_eq_orifice_iff` | `W = O ⇔ h = h*` | Control changes exactly once |
| `control_riser_strictMonoOn`, `control_riser_continuousOn` | riser rating increasing and continuous | Ready for routing |
| `stages_sum_monotoneOn` | sum of non-decreasing stages is non-decreasing | Adding stages keeps a valid rating |
| `twoStage` (def) | `min (c₁ h + W₂ h) (O₂ h)` | Two-stage outlet with a conduit cap |
| `twoStage_le_conduit`, `twoStage_le_inlets` | total ≤ conduit; total ≤ inlets | Sanity |
| `twoStage_monotoneOn`, `twoStage_continuousOn` | inherits monotonicity and continuity | A two-stage rating is still valid for routing |

Figure: [outlets_riser_control.png](figures/outlets_riser_control.png) (an illustrative riser,
not a published example).

## Step 5: the riser rating used by routing (`Riser.lean`, Stage A)

Step 4 proved the riser rule `Q = min(C_w L H^{3/2}, C_d a √(2gH))`. This step makes it the rating
a routing solver can use, and records which parts are proven and which remain engineering
assumptions.

**Why the min rule is justified.** The crest and the riser throat are restrictions in series on
one flow path. Each formula is the most that restriction can pass on its own at that level, so
the actual flow cannot exceed either: `Q ≤ min`. The rule takes the more restrictive one as
exact. NEH 630 Example 17-2 uses the same rule, and Step 4's `t1710_stage1` and `t1710_stage2`
reproduce every printed total of Table 17-10 with it.

| Theorem | Statement | Plain English |
|---|---|---|
| `headAbove` (def) | `H = max(h − crest, 0)` | Head above the crest, never negative |
| `headAbove_nonneg`, `headAbove_of_le`, `headAbove_of_ge`, `headAbove_monotone`, `headAbove_continuous`, `abs_headAbove_sub_le` | | The clamp behaves as expected and never magnifies a level change |
| `riserQ` (def) | `min(weir, orifice)` under `H = max(h − crest, 0)` | The riser rating at any water level |
| `riserQ_of_le` | `h ≤ crest ⇒ Q = 0` | **No flow at or below the crest**, stated explicitly rather than left to Mathlib's conventions (Mathlib gives `√(−1) = 0`; a computer gives NaN) |
| `riserQ_nonneg`, `riserQ_monotone`, `riserQ_continuous` | `Q ≥ 0`, rises with `h`, no jumps, at every level | The properties the routing step needs (gap 3) |
| `transitionHead_pos`, `orifice_const_eq` | `h* > 0`; `C_d a √(2g) = C_w L h*` | |
| `weirQ_eq_sqrt`, `orificeQ_eq_sqrt` | `H^{3/2} = H√H`; `√(2gh) = √(2g)√h` | |
| `control_eq_weir` | `0 ≤ h ≤ h* ⇒` the weir governs | Including at zero head |
| `weirQ_sub_le` | on `[0, h*]` the weir rises at most `(3/2) C_w L √h*` per foot | |
| `orificeQ_sub_le` | above `h*` the orifice rises at most `(1/2) C_w L √h*` per foot | |
| `control_riser_sub_le` | the governing flow rises at most `(3/2) C_w L √h*` per foot | |
| `riserQ_lipschitz` | `|Q(h) − Q(h′)| ≤ (3/2) C_w L √h* · |h − h′|` | **A level error δ gives an outflow error of at most `(3/2) C_w L √h* δ`.** An orifice alone has infinite slope at the crest; under the min rule the weir governs there, so the bound is finite. The solver's error bounds use this constant (gap 2) |
| `orificeQ_units`, `weirQ_units`, `pipeQ_units` | lengths × λ, time × τ ⇒ discharge × λ³/τ | **Dimensionally consistent**, provided `C_d` and `K_m` are unitless, `K_p` is per unit length, and `C_w` is length^½ per time |
| `weirCoeff_units` | `(2/3) C_d √(2g)` scales by `√λ/τ` | Why `C_w` carries units |
| `weirCoeff_333_SI` | `3.33 ft^½/s` is between 1.838 and 1.839 `m^½/s` | 3.33 is a US-unit number |
| `pipeQ` (def) | `Q = a √(2gH / (1 + K_m + K_p L))` | Full pipe flow, EFH eq. 3-12 (p. 650-3.20) |
| `pipeQ_zero`, `pipeQ_nonneg`, `pipeQ_monotone`, `pipeQ_continuous` | | |
| `efh_drop_inlet` | `62.5 < Q < 62.7` ft³/s | EFH drop-inlet spillway example (24-in barrel, 20 ft head), printed 63 |
| `riserBarrelQ` (def) | `min(riser, pipe)` | **Barrel cap**: at high levels the barrel flowing full can control, as the conduit does in Table 17-10 |
| `riserBarrelQ_of_le`, `riserBarrelQ_nonneg`, `riserBarrelQ_le`, `riserBarrelQ_monotone`, `riserBarrelQ_continuous` | | The capped rating keeps every property routing needs |
| `SqrtOp` (class), `riserRate`, `pipeRate` (defs) | the same formulas for any number type with a square root | One source for the theory (`ℝ`) and for fast runs (`Float`) |
| `riserRate_eq`, `pipeRate_eq` | the executable formulas equal `riserQ`, `pipeQ` over `ℝ` | The code that runs is the formula that is proven |

**What is proven, numerical, and empirical.**

- Proven (real numbers): everything in the table above.
- Numerical (Float, measured in `tests/RiserFloat.lean`, not proven): for a 48-inch riser the
  Float rating is exactly 0 below the crest (the unclamped orifice formula gives NaN there), never
  negative and never falls at 110,001 levels, the two capacities agree to 10⁻¹² at `h*`, the slope
  bound holds between all neighbouring levels, and the EFH example gives 62.6 ft³/s. A NaN level
  gives NaN, which the routing step must reject (gap 3).
- Empirical, and stated as assumptions: the sharp switch at `h*` (real risers have a transition
  band where flow is below both formulas, so the min rule overestimates there); a free outfall
  (no tailwater); constant `C_w`, `C_d`, `K_m`, `K_p`; heads measured from the crest, which fits a
  horizontal opening at the riser top (a vertical side orifice needs the head to its centroid and
  acts as a weir until submerged). The slope bound does not cover the barrel term: full pipe flow
  has the same `√H` behaviour as an orifice near zero barrel head.

Figure: [outlets_riser_slope.png](figures/outlets_riser_slope.png).

## Check: published examples (`Example.lean`)

| Theorem | Statement | Plain English |
|---|---|---|
| `roundsToWhole` (def) | `|x − p| < 0.5` | Prints as the whole number `p` |
| `gabion_free_eq` | `3.1 · 10 · 2^{3/2} = 62√2` | The EFH free-flow computation, exactly |
| `gabion_free` | `87.68 < Q < 87.69`, prints 88 | Matches the handbook's 88 ft³/s |
| `villemonte_045_bounds` | factor at 0.45 in `(0.870, 0.871)` | Eq. 3-28 at the example's ratio |
| `gabion_ratio` | `0.9/2 = 0.45` | The example's submergence ratio |
| `gabion_submerged_printed` | `88 × factor ∈ (76.56, 76.65)`, prints 77 | Matches the handbook's 77 cfs |
| `gabion_submerged_exact` | `62√2 × factor ∈ (76.28, 76.38)`, prints 76 | Without first rounding the free flow to 88, the answer prints as 76 |
| `gabion_figure_reading` | factor < 0.875; `88 × 0.875` prints 77 | The handbook's graph reading 0.875 is above the equation's 0.8708; both give 77 |
| `t1710_stage1` | rows 583.7–586.0: total = min(weir #1, orifice #1) | Stage 1 alone follows the rule |
| `t1710_switch1` | weir governs at 584.2, orifice at 585.0 | The handbook's "control shifts at 585" |
| `t1710_stage2` | rows 587.5–589.5: total = min(orifice #1 + weir #2, orifice #2) | Both stages follow the rule |
| `t1710_switch2` | inlets < conduit at 588.0, > at 588.5 | The handbook's "control shifts at 588.5" |
| `t1710_conduit` | rows 590.0 and 590.2: total = orifice #2 whatever stage 1 gives | The blank orifice #1 entries do not matter there |
| `t1710_sum_cols34` | the handbook's sums of columns 3 and 4 | As stated on p. 17-19 |
| `t1710_onset` | the 0.0 at the top of each orifice column is not a capacity | Taking it as one would give a total of 0 |
| `t1710_total_monotone` | total column non-decreasing, all 23 rows | A valid rating curve |

Figure: [outlets_table1710.png](figures/outlets_table1710.png).

## Theorem network

The network (Mermaid diagram and table) is in [network.md](network.md); one picture per step:
`network_Orifice.png`, `network_Weir.png`, `network_Submergence.png`, `network_Stages.png`,
`network_Riser.png`, `network_Example.png`.
