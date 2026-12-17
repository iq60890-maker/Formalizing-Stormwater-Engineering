# NRCS Curve Number method in plain English

Lean files: `StormwaterLean/NRCS/Basic.lean` (Steps 1–4), `StormwaterLean/NRCS/Monotonicity.lean` (Step 5),
`StormwaterLean/NRCS/TimeSeries.lean` (Step 6), `StormwaterLean/NRCS/Lambda.lean` (Step 7), `StormwaterLean/NRCS/Composite.lean` (Step 7b)
Sources: TR-55 (1986) Chapter 2, Eqs. 2-1 to 2-4; NEH Part 630 Chapter 10; for Step 7, Hawkins et al. (2002) and Woodward et al. (2003).

**Units (provisional):** depths in inches, as in TR-55. The constants 1000 and 10 in
`S = 1000/CN − 10` are inch-specific. Whether to add SI versions is still your decision.

## Symbols

| Symbol | Meaning | Lean name |
|---|---|---|
| CN | Curve number (0 < CN ≤ 100) | `CN` |
| S | Potential maximum retention, in | `S CN` |
| λ | Initial abstraction ratio (0.20 standard, 0.05 updated) | `lam` |
| Iₐ | Initial abstraction, in | `Ia lam S` |
| P | Rainfall depth, in | `P` |
| Pₑ | Effective rainfall P − Iₐ, in | `Pe P lam S` |
| Q | Runoff depth, in | `Q P lam S` |
| F | Retention after runoff begins, in | `F P lam S` |

## Step 1 — From curve number to retention: S = 1000/CN − 10

| Theorem | What it says | Why a hydrologist cares |
|---|---|---|
| `S_nonneg` | If 0 < CN ≤ 100, then S ≥ 0 | A valid CN never gives "negative storage" |
| `S_pos` | If CN < 100, then S > 0 | Any surface that isn't fully impervious retains some water |
| `S_eq_zero_iff` | S = 0 exactly when CN = 100 | CN 100 is the "no retention" limit |
| `S_strictAnti` | Larger CN gives strictly smaller S | Higher CN means a wetter, less absorbent watershed |
| `CN_eq_of_S` | CN = 1000/(S + 10) | The relation can be inverted, so S and CN carry the same information |

## Step 2 — Initial abstraction and the runoff formula

Iₐ = λS. Runoff Q = (P − Iₐ)² / (P − Iₐ + S) when P > Iₐ, and Q = 0 otherwise.

| Theorem | What it says |
|---|---|
| `Ia_nonneg` | Iₐ ≥ 0 when λ ≥ 0 and S ≥ 0 |
| `Ia_le_S` | Iₐ ≤ S when λ ≤ 1 |
| `Q_eq_zero_of_le` | No runoff while P ≤ Iₐ |
| `Q_pos_of_gt` | Runoff is strictly positive once P > Iₐ |
| `Q_nonneg` | Runoff is never negative |

## Step 3 — Water balance: P = Iₐ + F + Q

| Theorem | What it says |
|---|---|
| `water_balance` | Rainfall splits exactly into Iₐ, F and Q. No water is created or lost |
| `F_eq` | After runoff begins, F = Pₑ·S / (Pₑ + S) |
| `F_nonneg` | Retention is never negative |
| `F_lt_S` | Retention stays below its maximum S, however large the storm |
| `Q_lt_Pe` | Runoff is always less than effective rainfall, because some water is retained |
| `Q_le_P` | Runoff never exceeds rainfall |

## Step 4 — Deriving the runoff equation (the headline result)

The NRCS assumption (Mockus): **actual retention / potential retention = actual runoff / potential runoff**, that is F/S = Q/Pₑ, with F = Pₑ − Q.

| Theorem | What it says |
|---|---|
| `runoff_of_proportionality` | From the assumption alone, Q **must** equal Pₑ²/(Pₑ + S). It is the only possible answer |
| `proportionality_of_runoff` | Conversely, that formula satisfies the assumption |
| `Q_satisfies_hypothesis` | The `Q` defined in Step 2 obeys the assumption |

The algebra, step by step:

1. F/S = Q/Pₑ and F = Pₑ − Q
2. Cross-multiply: (Pₑ − Q)·Pₑ = Q·S
3. Expand: Pₑ² − Q·Pₑ = Q·S
4. Collect the Q terms: Pₑ² = Q·(Pₑ + S)
5. Divide: **Q = Pₑ² / (Pₑ + S)**

Lean checks every step. In particular it checks the conditions we usually leave unstated: S > 0 and Pₑ > 0, so we never divide by zero.

## Step 5 — How runoff responds to rain and to the curve number

File `StormwaterLean/NRCS/Monotonicity.lean`. These are the sanity properties every engineer
assumes when reading a TR-55 runoff table. Lean confirms each one and states exactly which
conditions it needs.

**Linking Step 4 to Step 2.** The derivation in Step 4 was stated for abstract numbers. This
lemma ties it to the actual runoff formula.

| Theorem | What it says | Why a hydrologist cares |
|---|---|---|
| `Q_eq_of_proportionality` | If a runoff depth satisfies Mockus' hypothesis F/S = Q/Pₑ for a storm, it is the TR-55 runoff Q | The TR-55 equation is the *only* runoff consistent with the NRCS assumption, for every real storm |

**Small building blocks.**

| Theorem | What it says |
|---|---|
| `Pe_pos` | Once P > Iₐ, effective rainfall Pₑ is positive |
| `Q_eq_of_gt` | Once P > Iₐ, Q = Pₑ²/(Pₑ + S) |
| `Q_eq_of_ge` | The same formula also holds at P = Iₐ exactly, where both sides are 0 |
| `sq_div_add_mono` | The runoff curve x²/(x + S) never decreases as effective rainfall x grows |
| `sq_div_add_strictMono` | …and in fact strictly increases |
| `sq_div_add_anti_S` | For a fixed effective rainfall, more storage S never gives more runoff |
| `sq_div_add_strictAnti_S` | …and strictly less runoff when the effective rainfall is positive |
| `Ia_mono_S` | More storage S means a larger initial abstraction Iₐ = λS (for λ ≥ 0) |
| `S_anti` | A higher CN never gives a larger S |

**Runoff and rainfall.**

| Theorem | What it says | Why a hydrologist cares |
|---|---|---|
| `Q_mono_P` | P₁ ≤ P₂ ⇒ Q(P₁) ≤ Q(P₂), for any λ and S ≥ 0 | More rain never means less runoff |
| `Q_strictMonoOn_P` | Q strictly increases with P from P = Iₐ on | Once rain reaches Iₐ, every extra inch adds some runoff |
| `runoffCurve_hasDerivAt` | d/dP [Pₑ²/(Pₑ + S)] = Pₑ(Pₑ + 2S)/(Pₑ + S)² | The calculus step behind the next lemma |
| `Q_hasDerivAt_P` | Once P > Iₐ, dQ/dP = Pₑ(Pₑ + 2S)/(Pₑ + S)² | The marginal runoff rate, which the incremental (time-step) method uses |
| `Q_hasDerivAt_of_lt` | Before P reaches Iₐ, dQ/dP = 0 | Rain that falls before Iₐ is satisfied produces no runoff |
| `Q_hasDerivAt_Ia` | At P = Iₐ exactly, dQ/dP = 0 (for S > 0) | Runoff starts smoothly: the TR-55 curve has no kink at the threshold |
| `Q_differentiable` | For S > 0, Q has a slope at every rainfall depth | The runoff curve is smooth everywhere, so rate-based methods are well defined |
| `marginal_pos`, `marginal_lt_one` | 0 < Pₑ(Pₑ + 2S)/(Pₑ + S)² < 1, because (Pₑ + S)² − Pₑ(Pₑ + 2S) = S² | The algebra behind the next lemma |
| `dQdP_pos_lt_one` | Once P > Iₐ and S > 0: 0 < dQ/dP < 1 | Each extra inch of rain adds some runoff, but less than an inch |

**Runoff and the curve number.**

| Theorem | What it says | Why a hydrologist cares |
|---|---|---|
| `Q_anti_S` | 0 ≤ S₁ ≤ S₂ ⇒ Q(S₂) ≤ Q(S₁), for λ ≥ 0 | A more absorbent watershed yields less runoff, even though its Iₐ also changes |
| `Q_strictAnti_S` | Strictly less, once runoff has begun on the less absorbent watershed | |
| `runoff_mono_CN` | 0 < CN₁ ≤ CN₂ ≤ 100 ⇒ runoff(CN₁) ≤ runoff(CN₂), for λ ≥ 0 | Higher CN, more runoff |
| `runoff_strictMono_CN` | Strictly more, once P exceeds Iₐ of the higher-CN watershed | Raising CN always matters once runoff has begun |

Lean makes the hidden conditions visible: the CN results need **CN ≤ 100** (above 100, S is
negative and the formula is meaningless) and **λ ≥ 0**.

**Retention and very large storms.**

| Theorem | What it says | Why a hydrologist cares |
|---|---|---|
| `S_sub_F_eq` | Once P > Iₐ: S − F = S²/(Pₑ + S) | The unused retention capacity, in closed form |
| `F_le_S` | F ≤ S (for S ≥ 0, including S = 0) | Retention never exceeds its potential maximum |
| `S_sub_F_le` | S − F ≤ S²/Pₑ | How fast the soil fills: the unused capacity shrinks at least like 1/Pₑ |
| `F_mono_P` | P₁ ≤ P₂ ⇒ F(P₁) ≤ F(P₂) | Retention only fills up during a storm, never empties |
| `S_sub_F_tendsto_zero` | S − F → 0 as P → ∞ | |
| `F_tendsto_S` | F → S as P → ∞ | In a huge storm the soil reaches its potential retention S |
| `Q_asymptote` | Q − (P − Iₐ − S) → 0 as P → ∞ | For big storms the runoff curve becomes the straight line Q ≈ P − (1 + λ)S |
| `losses_le` | P − Q ≤ Iₐ + S, for every storm | Total losses can never exceed (1 + λ)S |
| `losses_ge` | Once P > Iₐ: P − Q ≥ Iₐ | Once runoff starts, at least Iₐ has been lost |
| `runoffCoeff_tendsto_one` | Q/P → 1 as P → ∞ | In a huge storm nearly all rain runs off |

How the large-storm limit is proved, step by step:

1. Water balance: F = Pₑ − Q, and from Step 3, F = Pₑ·S/(Pₑ + S).
2. Subtract from S: S − F = S − Pₑ·S/(Pₑ + S) = S²/(Pₑ + S).
3. Since Pₑ + S ≥ Pₑ: 0 ≤ S − F ≤ S²/Pₑ.
4. As P → ∞, Pₑ = P − Iₐ → ∞, so S²/Pₑ → 0, and S − F is squeezed to 0.
5. Because Q = Pₑ − F, the same quantity S − F is exactly Q − (P − Iₐ − S): this gives the asymptote.
6. Losses P − Q lie between Iₐ and Iₐ + S, so (P − Q)/P → 0 and Q/P → 1.

**A note on F before runoff begins.** In the Step 3 definition, F = Pₑ − Q. Before rain reaches
Iₐ, Q = 0 and Pₑ = P − Iₐ is negative, so F is negative there. The water balance P = Iₐ + F + Q
still holds, but its terms then mean "the full Iₐ, less the part of Iₐ not yet satisfied".
None of the Step 5 results depend on this, and `F_mono_P` holds for every P. Whether to redefine
F (for example as 0 before Iₐ, with actual initial abstraction min(P, Iₐ)) is your decision for a
later step.

![dQ/dP](figures/nrcs_dQdP.png)

![Q versus CN](figures/nrcs_Q_vs_CN.png)

![Very large storms: F fills up towards S](figures/nrcs_large_storms_F.png)

![Very large storms: Q hugs a line of slope 1](figures/nrcs_large_storms_Q.png)

## Step 6 — Runoff from a storm time series

File `StormwaterLean/NRCS/TimeSeries.lean`. Sources: NEH 630 Ch. 10 and Ch. 16 (rainfall excess
for each time increment of a design storm), as computed by TR-20.

A storm is given as **cumulative** rainfall P₀, P₁, …, Pₙ at the ends of n time steps (the mass
curve; for a design storm, the NRCS Type I/IA/II/III distribution times the 24-hour depth). The
NRCS method applies the runoff equation to cumulative rainfall and takes differences:

ΔQᵢ = Q(Pᵢ₊₁) − Q(Pᵢ),

never the runoff equation applied to the rain of each step on its own. These increments are what
the unit hydrograph (a later module) turns into a flow hydrograph. Nothing in this step is
inch-specific.

**Definitions.**

| Lean name | Meaning |
|---|---|
| `incP` | Rain that fell during the step, ΔPᵢ = Pᵢ₊₁ − Pᵢ |
| `incQ` | Runoff produced during the step, ΔQᵢ = Q(Pᵢ₊₁) − Q(Pᵢ) |
| `incF` | Retention gained during the step, ΔFᵢ = F(Pᵢ₊₁) − F(Pᵢ) |

**The increments add up.**

| Theorem | What it says | Why a hydrologist cares |
|---|---|---|
| `sum_inc` | For any quantity f of cumulative rain: Σ (f(Pᵢ₊₁) − f(Pᵢ)) = f(Pₙ) − f(P₀) | The general telescoping fact; the next three are instances |
| `sum_incP` | Σ ΔPᵢ = Pₙ − P₀ | The hyetograph adds up to the mass curve |
| `sum_incQ` | Σ ΔQᵢ = Q(Pₙ) − Q(P₀) | Step-by-step runoff adds up to the cumulative runoff, at every time n, not only at the end |
| `sum_incF` | Σ ΔFᵢ = F(Pₙ) − F(P₀) | The same for retention |
| `sum_incQ_eq_Q` | If P₀ ≤ Iₐ: Σ ΔQᵢ = Q(Pₙ) | The incremental method reproduces the TR-55 runoff depth exactly |
| `sum_incQ_of_dry` | If P₀ = 0 (and λ, S ≥ 0): Σ ΔQᵢ = Q(Pₙ) | The usual case: a storm that starts dry |

**Signs of the increments.**

| Theorem | What it says | Why a hydrologist cares |
|---|---|---|
| `incQ_nonneg` | If Pᵢ ≤ Pᵢ₊₁ then ΔQᵢ ≥ 0 (uses `Q_mono_P`) | No negative runoff increments |
| `incQ_nonneg_of_monotone` | For a mass curve (never decreasing), every ΔQᵢ ≥ 0 | The same for a whole storm |
| `cumQ_monotone` | For a mass curve, cumulative runoff never decreases | The runoff mass curve is a valid mass curve too |
| `incQ_eq_zero_of_le` | A step that ends with Pᵢ₊₁ ≤ Iₐ produces no runoff | Early rain only fills the initial abstraction |
| `incQ_pos` | If rain falls in a step and Pᵢ₊₁ > Iₐ, then ΔQᵢ > 0 | After the threshold, every step with rain produces runoff |

**Water balance in every step.**

| Theorem | What it says | Why a hydrologist cares |
|---|---|---|
| `inc_water_balance` | ΔPᵢ = ΔFᵢ + ΔQᵢ | No water is created or lost in any time step |
| `sum_water_balance` | Σ ΔPᵢ = Σ ΔFᵢ + Σ ΔQᵢ | The same over any stretch of the storm |
| `incF_nonneg` | If Pᵢ ≤ Pᵢ₊₁ then ΔFᵢ ≥ 0 (uses `F_mono_P`) | Retention never gives water back |
| `incQ_le_incP` | If Pᵢ ≤ Pᵢ₊₁ then ΔQᵢ ≤ ΔPᵢ | No time step yields more runoff than the rain that fell in it |
| `sum_incQ_le_sum_incP` | For a mass curve: Σ ΔQᵢ ≤ Σ ΔPᵢ | The same over any stretch of the storm |

The planned statement was ΔPᵢ = ΔIₐᵢ + ΔFᵢ + ΔQᵢ. With the current definitions Iₐ = λS is a
fixed depth, so ΔIₐᵢ = 0 and it drops out. Before rain reaches Iₐ, the rain of a step is booked
as ΔF (this is the "F is negative before Iₐ" convention noted in Step 5). If you later choose to
redefine F as 0 before Iₐ, with actual initial abstraction min(P, Iₐ), the balance becomes
ΔPᵢ = ΔIₐᵢ + ΔFᵢ + ΔQᵢ with a non-zero ΔIₐ in the early steps. The theorems above about Q do not
change either way.

**Timing and the "separate storms" shortcut.** These two go slightly beyond the plan; they came
out of the same algebra and answer questions engineers ask.

| Theorem | What it says | Why a hydrologist cares |
|---|---|---|
| `total_runoff_indep` | Two storms that start below Iₐ and end with the same total rain give the same total runoff, whatever the timing or number of steps | The CN method ignores rainfall intensity: a known limitation, now a theorem. Timing only shapes the hydrograph |
| `superadd_identity` | (x+y)²(x+S)(y+S) − (x²(y+S) + y²(x+S))(x+y+S) = xyS(x+y+2S) | The algebra behind the next lemma |
| `sq_div_add_superadditive` | x²/(x+S) + y²/(y+S) ≤ (x+y)²/(x+y+S) for x, y, S ≥ 0 | The runoff curve is superadditive |
| `excess_superadditive` | max(a−Iₐ, 0) + max(b−Iₐ, 0) ≤ max(a+b−Iₐ, 0) | Splitting a storm makes you pay the initial abstraction twice |
| `Q_eq_max` | Q = x²/(x+S) with x = max(P − Iₐ, 0), for every P | One formula for both branches of the runoff equation |
| `Q_superadditive` | Q(a) + Q(b) ≤ Q(a + b) for a, b ≥ 0 (λ, S ≥ 0) | Two separate storms never give more runoff than the same rain as one storm |
| `sum_Q_incP_le` | For a mass curve: Σ Q(ΔPᵢ) ≤ Q(Pₙ − P₀) | Applying the runoff equation to each step's own rain underestimates runoff |
| `sum_Q_incP_le_sum_incQ` | For a storm that starts dry: Σ Q(ΔPᵢ) ≤ Σ ΔQᵢ | …compared with the correct NRCS incremental method |

How the telescoping proof works, step by step:

1. ΔQ₀ + ΔQ₁ + … + ΔQₙ₋₁ = (Q(P₁) − Q(P₀)) + (Q(P₂) − Q(P₁)) + … + (Q(Pₙ) − Q(Pₙ₋₁)).
2. Every middle term appears once with + and once with −, so only Q(Pₙ) − Q(P₀) is left.
3. If P₀ ≤ Iₐ, then Q(P₀) = 0 (Step 2), so the sum is Q(Pₙ).
4. Each ΔQᵢ ≥ 0 because Q never decreases with P (Step 5, `Q_mono_P`) and Pᵢ ≤ Pᵢ₊₁.
5. The water balance P = Iₐ + F + Q holds at both ends of each step; subtracting the two gives
   ΔP = ΔF + ΔQ. Since F never decreases with P (Step 5, `F_mono_P`), ΔF ≥ 0, so ΔQ ≤ ΔP.

How the "separate storms" proof works:

1. With x = max(a − Iₐ, 0) and y = max(b − Iₐ, 0), Q(a) = x²/(x+S) and Q(b) = y²/(y+S).
2. The identity above shows x²/(x+S) + y²/(y+S) ≤ (x+y)²/(x+y+S): the difference is
   xyS(x+y+2S) divided by positive terms.
3. Because Iₐ ≥ 0 is paid once for a + b but twice for a and b separately, x + y ≤ max(a+b−Iₐ, 0).
4. The runoff curve increases (Step 5), so (x+y)²/(x+y+S) ≤ Q(a + b).
5. By induction over the time steps, Σ Q(ΔPᵢ) ≤ Q(Pₙ − P₀).

![Each hour: 0 ≤ ΔQ ≤ ΔP](figures/nrcs_time_series_hourly.png)

![Increments add up to Q(P)](figures/nrcs_time_series_cumulative.png)

![Treating each hour as its own storm underestimates runoff](figures/nrcs_time_series_shortcut.png)

In the example (CN 75, 5 in in 24 hours, hourly steps, a storm shaped like the NRCS Type II
distribution), the incremental runoff adds up to 2.45 in, the same as a uniform 5 in storm, while
the "each hour alone" shortcut gives only 0.45 in.

## Step 7 — The initial abstraction ratio: λ = 0.20 versus λ = 0.05

File `StormwaterLean/NRCS/Lambda.lean`. Sources: TR-55 (1986) Ch. 2 (λ = 0.20); NEH 630 Ch. 10
(Iₐ = λS); Hawkins et al. (2002) and Woodward et al. (2003), "Runoff curve number method:
examination of the initial abstraction ratio", who recommend λ = 0.05 and convert retentions
with the fitted relation **S₀.₀₅ = 1.33 · S₀.₂₀^1.15** (S in inches).

Sections 1–4 hold in any depth unit. Only the Hawkins fit (Section 5) is inch-specific, because
1.33 and 1.15 were fitted in inches.

**1. A smaller λ gives more runoff.**

| Theorem | What it says | Why a hydrologist cares |
|---|---|---|
| `Ia_mono_lam` | λ₁ ≤ λ₂ ⇒ λ₁S ≤ λ₂S | A smaller ratio means a smaller initial abstraction |
| `Q_anti_lam` | λ₁ ≤ λ₂ ⇒ Q(P, λ₂, S) ≤ Q(P, λ₁, S), for S ≥ 0 | Keeping S and switching to a smaller λ never lowers runoff |
| `Q_strictAnti_lam` | …strictly, once P > λ₁S and S > 0 | Once runoff has started, the difference is real |
| `Q_020_le_Q_005` | Q(P, 0.20, S) ≤ Q(P, 0.05, S) | So switching to λ = 0.05 **requires** a new S (or CN), or runoff goes up everywhere |

**2. For one storm, exactly one equivalent retention.**

| Theorem | What it says | Why a hydrologist cares |
|---|---|---|
| `Ia_lt_of_Q_pos` | Runoff > 0 ⇒ P > Iₐ | Small helper |
| `Q_S_zero` | With S = 0, Q = P | A fully impervious surface sheds all its rain |
| `Q_continuousOn_S` | For P > 0, Q changes continuously with S ≥ 0 | No jumps, so the intermediate value theorem applies |
| `Q_le_of_S_large` | With S = P²/q, Q ≤ q (λ ≥ 0) | A big enough retention brings runoff below any target |
| `S_exists_unique_of_Q` | For 0 < q ≤ P there is exactly one S ≥ 0 with Q(P, λ, S) = q | Back-calculating S from an observed storm's runoff has one answer |
| `S_conversion_exists_unique` | For a storm with runoff under (λ₂, S₂) there is exactly one S₁ ≥ 0 with the same runoff under λ₁ | "The λ = 0.05 retention equivalent to this λ = 0.20 retention, for this storm" is well defined |
| `S_conversion_exists_unique_005` | The same, for λ₂ = 0.20 and λ₁ = 0.05 | |

**3. The equivalent retention always lies in a fixed band, but it depends on the storm.**

| Theorem | What it says | Why a hydrologist cares |
|---|---|---|
| `lower_identity`, `lower_core` | (x + dS)²(x + S) − x²(x + (1+2d)S) = dS²((2+d)x + dS) > 0 | The algebra behind the lower edge |
| `Q_lt_at_lower` | Under λ₁, the retention (1+λ₂)/(1+λ₁)·S gives **more** runoff than S under λ₂, in every storm from P = λ₂S on | The equivalent S must be larger than this |
| `Q_gt_at_upper` | Under λ₁, the retention (λ₂/λ₁)·S has the same Iₐ as S under λ₂ and gives **less** runoff once runoff starts | The equivalent S must be smaller than this |
| `S_conversion_bounds` | (1+λ₂)/(1+λ₁)·S₂ < S₁ < (λ₂/λ₁)·S₂ | The band, for any pair of ratios 0 < λ₁ < λ₂ |
| `S_conversion_bounds_005` | **(8/7)·S₀.₂₀ < S₀.₀₅ < 4·S₀.₂₀**, for every storm with runoff | Any λ = 0.05 conversion that ever matches λ = 0.20 must stay in this band |

Where the edges come from: near the threshold (P just above 0.2·S₀.₂₀) runoff is matched by
matching Iₐ, which needs 0.05·S₀.₀₅ = 0.20·S₀.₂₀, so S₀.₀₅ → 4·S₀.₂₀. In very large storms
runoff is matched by matching the total loss Iₐ + S (Step 5, `Q_asymptote`), which needs
1.05·S₀.₀₅ = 1.20·S₀.₂₀, so S₀.₀₅ → (8/7)·S₀.₂₀. The equivalent retention slides between these
two values as the storm grows. **No single conversion S₀.₀₅ = f(S₀.₂₀) can be exact for every
storm.** Any published conversion, Hawkins' included, is a compromise over a range of storms.

**4. A fixed conversion: always over, always under, or exactly one crossover storm.**

Fix S under λ₂ and a converted S′ under λ₁. Write x = P − λ₂S, e = λ₂S − λ₁S′ (the difference in
initial abstractions) and A = (1+λ₂)S − (1+λ₁)S′ (the difference in total losses).

| Theorem | What it says | Why a hydrologist cares |
|---|---|---|
| `crossPoly` (definition) | g(x) = A·x² + e(e + 2S)·x + e²·S | The sign of this quadratic decides which λ gives more runoff |
| `cross_identity` | (x+e)²(x+S) − x²(x+e+S′) = g(x) | The algebra |
| `Q_diff_eq` | Q(P, λ₁, S′) − Q(P, λ₂, S) = g(x) / (positive) | Runoff difference in closed form |
| `crossPoly_pos` | A ≥ 0 and e > 0 ⇒ g(x) > 0 for x ≥ 0 | |
| `quadratic_pos_root` | A·x² + B·x + C with A < 0 and B, C > 0 has a positive root x₀ = (B + √(B² − 4AC))/(−2A) | The quadratic formula, checked |
| `crossPoly_root` | A < 0 and e, S > 0 ⇒ g has a positive root | So the crossover storm exists |
| `crossPoly_sign` | Then g > 0 before x₀ and g < 0 after it | Only one sign change |
| `conversion_overpredicts` | If (1+λ₁)S′ ≤ (1+λ₂)S and λ₁S′ < λ₂S: λ₁ with S′ gives **more** runoff in every storm | |
| `conversion_underpredicts` | If λ₁S′ ≥ λ₂S: λ₁ with S′ gives **less** runoff in every storm with runoff | |
| `single_crossover` | If S′ is inside the band: there is one storm depth P₀ where the two agree; smaller storms get more runoff from λ₁, larger storms less | The error of a conversion changes sign exactly once |
| `Q_diff_tendsto` | As P → ∞, the runoff difference tends to (1+λ₂)S − (1+λ₁)S′ | The size of the error in very large storms |

**5. Hawkins' conversion S₀.₀₅ = 1.33 · S₀.₂₀^1.15.**

| Theorem | What it says | Why a hydrologist cares |
|---|---|---|
| `hawkinsS` (definition) | 1.33 · S^1.15 | The published fit |
| `hawkinsS_eq`, `hawkinsS_nonneg` | 1.33·S^1.15 = 1.33·S·S^0.15, and it is ≥ 0 | Helpers |
| `rpow_015_pow_20` | (a^0.15)^20 = a³ | How Lean checks the decimal powers exactly: compare 20th powers, which are whole-number powers |
| `rpow_015_lt_of_le`, `rpow_015_gt_of_ge`, `rpow_015_lt_three` | S ≤ 0.35 ⇒ S^0.15 < 800/931; S ≥ 0.4 ⇒ S^0.15 > 800/931; S ≤ 1000 ⇒ S^0.15 < 3 | The numerical facts, proved exactly, not by floating point |
| `hawkins_below_band` | 0 < S ≤ 0.35 in ⇒ 1.33·S^1.15 < (8/7)·S | For very low retention the fit is **below** the band |
| `hawkins_in_band` | 0.4 ≤ S ≤ 1000 in ⇒ (8/7)·S < 1.33·S^1.15 < 4·S | For ordinary watersheds the fit is inside the band |
| `hawkins_overpredicts` | 0 < S ≤ 0.35 in: λ = 0.05 with Hawkins' S gives **more** runoff than λ = 0.20, in every storm from P = 0.2·S | |
| `hawkins_single_crossover` | 0.4 ≤ S ≤ 1000 in: one crossover storm P₀; more runoff below it, less above it | |
| `hawkins_large_storm_error` | As P → ∞ the runoff difference tends to 1.2·S − 1.05·(1.33·S^1.15) | E.g. about −1.0 in for CN 80 and −0.25 in for CN 90 |
| `S_le_of_CN_ge_97`, `S_mem_of_CN` | CN ≥ 97 ⇒ S ≤ 0.35 in; 1 ≤ CN ≤ 96 ⇒ 0.4 ≤ S ≤ 1000 in | From S to CN |
| `hawkins_overpredicts_CN` | **97 ≤ CN < 100**: Hawkins' conversion predicts more runoff than λ = 0.20 in **every** storm | |
| `hawkins_single_crossover_CN` | **1 ≤ CN ≤ 96**: exactly one crossover storm; more runoff in smaller storms, less in larger | |

What this means in practice. Hawkins' fit was made from rainfall–runoff data, not to reproduce the
λ = 0.20 model, so differences from λ = 0.20 are expected and are not errors in themselves. The
theorems say exactly what kind of differences they are. For the curve numbers used for most
pervious land (CN ≤ 96), the converted method gives slightly more runoff in small storms and less
in large storms. The switch happens at one storm depth (about 3.1 in for CN 70, 2.3 in for CN 80,
1.7 in for CN 90; formula in `scripts/plots/nrcs.py`, `crossover_P`). For CN ≥ 97 (nearly
impervious), the converted method gives more runoff in every storm. The threshold between the two
regimes is at S ≈ 0.364 in (CN ≈ 96.5). Lean proves the two sides with clean bounds 96 and 97.

How the band is proved, step by step:

1. Q never increases with S (Step 5, `Q_anti_S`), and it decreases strictly once runoff starts.
2. Upper edge: with S₁ = 4·S₂, both λ give the same Iₐ = 0.2·S₂, so both see the same effective
   rainfall x. Then x²/(x + 4S₂) < x²/(x + S₂): the λ = 0.05 runoff is smaller.
3. Lower edge: with S₁ = (8/7)·S₂, the λ = 0.05 effective rainfall is x + S₂/7. The identity in
   `lower_identity` shows (x + S₂/7)²/(x + 9S₂/7) − x²/(x + S₂) has a positive numerator.
4. So if S₁ matched the λ = 0.20 runoff and were outside the band, step 1 would make its runoff
   strictly too large or too small. It must be inside.

![Smaller λ, more runoff](figures/nrcs_lambda_runoff.png)

![Equivalent S between 8/7 and 4 times S₀.₂₀](figures/nrcs_lambda_equivalent_S.png)

![Hawkins' conversion: more runoff, then less](figures/nrcs_lambda_hawkins_error.png)

## Step 7b — Composite CN versus area-weighted runoff

File `StormwaterLean/NRCS/Composite.lean`. Source: TR-55 (1986) Ch. 2 (composite CN,
Worksheet 2) and NEH 630 Ch. 10. TR-55 area-weights the curve numbers of the sub-areas and then
computes one runoff depth. The alternative is to compute runoff on each sub-area and
area-weight the runoff depths. The question was whether the composite CN always gives less
runoff.

**The answer (proved).** Write λ for the initial abstraction ratio (0 ≤ λ < 1) and P for the
storm depth in inches.

* If **P ≤ 10/(1 + λ)** inches (**8.33 in** for λ = 0.20, **9.52 in** for λ = 0.05), the
  composite CN never gives more runoff than area-weighting the runoff. This holds for any
  number of sub-areas, any area fractions and any curve numbers from 0 to 100.
* The bound is **sharp**. For every storm above it, some pair of curve numbers makes the
  composite CN give **more** runoff.
* **Every watershed with unequal curve numbers flips eventually.** In a large enough storm the
  composite CN overestimates. The overestimate approaches (1 + λ)·(area-weighted S − S of the
  composite CN), which is always positive.
* If the watershed's highest CN is below 100, the guarantee holds for somewhat larger storms
  (8.36 in for a highest CN of 98, about 8.45 in for 90, at λ = 0.20). See `composite_CN_le_of_cond`.

**Why.** Area-weighting CN first gives less runoff exactly when runoff, as a function of CN,
curves upward (it is *convex*). That is Jensen's inequality. Written in CN, the runoff formula
becomes one fraction (for P above the initial abstraction):

Q = ((P + 10λ)·CN − 1000λ)² / (CN · ((P + 10λ − 10)·CN + 1000(1 − λ)))

Its curvature (second derivative in CN) has the sign of
**λ²·(P + (1 − λ)S)³ − P²·(P − 10(1 − λ))**, where S = S(CN). This is largest at low CN and
smallest at CN = 100, where S = 0. At CN = 100 it is non-negative exactly when P(1 + λ) ≤ 10.
Below the initial abstraction runoff is 0, and the curve joins the runoff branch with zero
slope, so it stays convex across the threshold.

The number 10 in the bound is the 10 in S = 1000/CN − 10, so the bound is in inches. In SI
units it would be 254/(1 + λ) mm.

**Worked examples (λ = 0.20, equal areas).**

| Storm | Sub-areas | Composite CN runoff | Area-weighted runoff | Composite CN |
|---|---|---|---|---|
| 3 in | CN 60 lawn + CN 98 pavement | 1.19 in (CN 79) | 1.55 in | 23 % low (guaranteed by `composite_CN_le`) |
| 12 in | CN 60 + CN 98 | 9.31 in | 9.16 in | 1.6 % high (`composite_CN_counterexample_12`) |
| 20 in | CN 40 + CN 100 | 15.64 in (CN 70) | 14.52 in | 7.7 % high (`composite_CN_counterexample`) |

**Numerical study (not a proof).** For every pair of whole curve numbers from 20 to 100, with
area fractions 0.1, 0.5 and 0.9, and both λ = 0.20 and λ = 0.05, the difference changes sign
exactly once as P grows, and never below 10/(1 + λ). For equal halves the switch happens
between 8.34 in (CN 99 + 100) and about 10.4 in (for example CN 39 + 61). That each pair flips
*exactly once* is observed, not yet proved.

**1. Runoff written in CN.**

| Theorem | What it says | Why a hydrologist cares |
|---|---|---|
| `cnD` (definition) | (P + 10λ − 10)·CN + 1000(1 − λ) | The denominator of the CN form |
| `cnD_eq` | cnD = CN·(P + (1 − λ)S), that is CN·(Pₑ + S) | Links it to the TR-55 denominator |
| `cnD_pos` | cnD > 0 for P > 0 and 0 < CN ≤ 100 | No division by zero |
| `Ia_S_eq` | Iₐ = 1000λ/CN − 10λ | Initial abstraction in CN |
| `le_Ia_iff_CN` | No runoff (P ≤ Iₐ) exactly when (P + 10λ)·CN ≤ 1000λ | The runoff threshold as a CN value |
| `rCN` (definition), `runoff_eq_rCN` | Above the threshold, runoff = ((P + 10λ)CN − 1000λ)² / (CN · cnD) | The formula whose shape decides the question |
| `runoff_eq_zero_CN` | Below the threshold, runoff = 0 | |

**2. Slope and curvature in CN.**

| Theorem | What it says | Why a hydrologist cares |
|---|---|---|
| `rCN'` (definition), `rCN'_eq` | The slope, as −(1000λ²/(1−λ))/CN² + 1000P²/((1−λ)·cnD²), and in factored form | Partial fractions make the next derivative easy |
| `rCN_hasDerivAt` | d rCN/dCN = rCN′ | Checked calculus |
| `rCN''` (definition), `rCN'_hasDerivAt` | The curvature d²Q/dCN² | |
| `rCN''_eq` | The curvature has the sign of λ²·cnD³ − P²(P − 10(1 − λ))·CN³ | The key formula |
| `rCN''_nonneg` | If P²(P − 10(1 − λ)) ≤ λ²(P + (1 − λ)S)³, runoff curves upward at that CN | Where composite CN underestimates |
| `rCN''_neg` | If the reverse strict inequality holds, runoff curves downward | Where it can overestimate |
| `cond_mono` | If the upward test passes at a CN, it passes at every lower CN | Only the highest CN in the watershed matters |
| `cond_neg_mono` | If the downward test passes at a CN, it passes at every higher CN | |
| `cond_at_100_iff` | At CN = 100 the upward test is exactly P(1 + λ) ≤ 10 | **The 10/(1 + λ) bound** |
| `cond_neg_at_100_iff` | At CN = 100 the downward test is exactly P(1 + λ) > 10 | |
| `dRunoffCN` (definition) | The slope of runoff in CN: 0 below the threshold, rCN′ above it | |
| `rCN_eq_zero_of_eq`, `rCN'_eq_zero_of_eq` | At the threshold CN, runoff and its slope are both 0 | No kink where runoff starts, now in CN |
| `runoff_hasDerivAt_CN` | Runoff has slope `dRunoffCN` at every CN, including the threshold | The curve is smooth in CN |

**3. Convexity and Jensen's inequality.**

| Theorem | What it says | Why a hydrologist cares |
|---|---|---|
| `rCN'_monotoneOn` | Under the test at the highest CN b, the slope rCN′ never decreases on (0, b] | |
| `dRunoffCN_monotoneOn` | The slope of runoff in CN never decreases on (0, b] | |
| `runoff_convexOn_CN` | Runoff is convex in CN on (0, b] when the test passes at b | |
| `runoff_convexOn_CN_of_le` | For P ≤ 10/(1 + λ), runoff is convex in CN on all of (0, 100] | |
| `composite_CN_le_of_cond` | Any number of sub-areas with CN ≤ b: composite CN runoff ≤ area-weighted runoff, when the test passes at b | Use when the watershed has no fully impervious part |
| **`composite_CN_le`** | **For P ≤ 10/(1 + λ) in: composite CN runoff ≤ area-weighted runoff, for any sub-areas with 0 < CN ≤ 100** | **The headline result** |
| `composite_CN_le_two` | The same, written out for two sub-areas with fractions w and 1 − w | |

**4. Above the bound.**

| Theorem | What it says | Why a hydrologist cares |
|---|---|---|
| `runoff_strictConcaveOn_CN` | If runoff has started at CN c and the downward test passes there, runoff is strictly concave in CN on [c, 100] | Near-impervious mixes overestimate in big storms |
| `composite_CN_gt_exists` | **For every P > 10/(1 + λ)** there are CN₁ < CN₂ ≤ 100 with equal areas for which composite CN gives strictly more runoff | The bound cannot be raised |
| `runoff_asymptote_CN` | As P → ∞, runoff from CN approaches P − (1 + λ)S(CN) | The large-storm line from Step 5, in CN |
| `composite_bias_tendsto` | As P → ∞, (composite − weighted) → (1 + λ)(Σ wᵢ S(CNᵢ) − S(Σ wᵢ CNᵢ)) | The size of the overestimate in very large storms |
| `S_lt_weighted` | S of an average CN is strictly less than the average of the S values (for different CNs) | Why that limit is positive |
| `composite_CN_gt_large_storm` | Any two different CNs, any fractions: beyond some storm depth the composite CN overestimates | Every non-uniform watershed flips |
| `runoff_20_70`, `runoff_20_40`, `runoff_20_100`, `composite_CN_counterexample` | P = 20 in, CN 40 + CN 100: 15.64 in versus 14.52 in | The counterexample, exact fractions |
| `runoff_12_60`, `runoff_12_98`, `runoff_12_79`, `composite_CN_counterexample_12` | P = 12 in, CN 60 + CN 98: 9.31 in versus 9.16 in | A lawn-and-pavement site in a large design storm |

**What this means in practice.** For the storms most stormwater designs use (P under about
8 in), TR-55's composite CN is on the low side, and in small storms on mixed pervious and
impervious land the relative error can be large (23 % low in the 3-inch example). Above about 8.3 in (λ = 0.20) the error can change sign. In very large storms
(PMP-scale) the composite CN gives slightly more runoff than the per-sub-area method.

![Composite-CN error versus storm depth](figures/nrcs_composite_bias.png)

![Where runoff curves up or down in CN](figures/nrcs_composite_regions.png)

![Storm depth where the error changes sign](figures/nrcs_composite_flip.png)

## Figures (Steps 1–4)

Generated by `scripts/plots/nrcs.py` from the same formulas as the Lean definitions.

![S versus CN](figures/nrcs_S_vs_CN.png)

![Q versus P](figures/nrcs_Q_vs_P.png)

![Water balance](figures/nrcs_water_balance.png)

![Proportionality](figures/nrcs_proportionality.png)

## Theorem network

The full dependency graph of every definition and lemma, generated from the compiled
Lean code, is in [network.md](network.md). Each step has its own picture, with the results it
uses from earlier steps shown as grey boxes:

- Steps 1–4: [network_Basic.png](network_Basic.png)
- Step 5: [network_Monotonicity.png](network_Monotonicity.png)
- Step 6: [network_TimeSeries.png](network_TimeSeries.png)
- Step 7: [network_Lambda.png](network_Lambda.png)
- Step 7b: [network_Composite.png](network_Composite.png)

Step 5 closed the two gaps the setup session found: `Q_eq_of_proportionality` now links the
derivation `runoff_of_proportionality` to the Step 2 `Q`, and `Ia_nonneg` has its docstring.
