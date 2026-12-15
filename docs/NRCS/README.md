# NRCS Curve Number method in plain English

Lean files: `StormwaterLean/NRCS/Basic.lean` (Steps 1–4), `StormwaterLean/NRCS/Monotonicity.lean` (Step 5),
`StormwaterLean/NRCS/TimeSeries.lean` (Step 6)
Sources: TR-55 (1986) Chapter 2, Eqs. 2-1 to 2-4; NEH Part 630 Chapter 10.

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

![Very large storms](figures/nrcs_large_storms.png)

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

![Storm time series](figures/nrcs_time_series.png)

In the example (CN 75, 5 in in 24 hours, hourly steps, a storm shaped like the NRCS Type II
distribution), the incremental runoff adds up to 2.45 in, the same as a uniform 5 in storm, while
the "each hour alone" shortcut gives only 0.45 in.

## Figures (Steps 1–4)

Generated by `scripts/plots/nrcs.py` from the same formulas as the Lean definitions.

![S versus CN](figures/nrcs_S_vs_CN.png)

![Q versus P](figures/nrcs_Q_vs_P.png)

![Water balance](figures/nrcs_water_balance.png)

![Proportionality](figures/nrcs_proportionality.png)

## Theorem network

The full dependency graph of every definition and lemma, generated from the compiled
Lean code, is in [network.md](network.md) ([SVG](network.svg)).

![Theorem network](network.png)

Step 5 closed the two gaps the setup session found: `Q_eq_of_proportionality` now links the
derivation `runoff_of_proportionality` to the Step 2 `Q`, and `Ia_nonneg` has its docstring.

## Planned: Step 7 (intermediate results)

Names are provisional; each item will be proved as its own lemma so the network stays fine-grained.

**Step 7: the initial abstraction ratio λ**

| Planned lemma | Statement | Plain English |
|---|---|---|
| `Q_anti_lam` | `λ₁ ≤ λ₂ → Q P λ₂ S ≤ Q P λ₁ S` | A smaller Ia (λ = 0.05) gives more runoff for the same S |
| `S_conversion_exists_unique` | for given `P`, `S₀.₂₀` there is exactly one `S₀.₀₅` with equal runoff | Matching λ = 0.05 to λ = 0.20 runoff is well defined |
| `hawkins_fit_bounds` | bounds on the error of `S₀.₀₅ ≈ 1.33·S₀.₂₀^1.15` over a stated range | How good the published empirical conversion is |

**Step 7b: open research question**

Is `Q(Σ wᵢ CNᵢ) ≤ Σ wᵢ Q(CNᵢ)` always (area-weighting CN underestimates runoff)? This would follow
from convexity of `CN ↦ Q` (Jensen's inequality). Convexity is not obvious: `Q` decreases in `S`,
and `S = 1000/CN − 10` is itself convex in `CN`, so the composition need not be convex everywhere.
Plan: study the second derivative of `CN ↦ Q` numerically, prove convexity where it holds, and
look for a counterexample where it fails (for example near the threshold `P ≈ Ia`).

*Preliminary numerical observation (setup session, not a proof):* with λ = 0.20 and two equal
sub-areas, a grid search over CN 30–100 and P up to 8 in found no case where area-weighting CN
gave more runoff than area-weighting Q, so the conjecture holds there. For very large storms it
fails: at P = 20 in with sub-areas of CN 40 and CN 100, weighting CN gives Q = 15.64 in while
weighting runoff gives 14.52 in. So the right theorem is probably "weighting CN underestimates
runoff whenever P is below a bound depending on the CNs", and finding that bound is the research
result.

```mermaid
graph TD
  classDef done fill:#fde3d5,stroke:#f47230
  classDef plan fill:#ffffff,stroke:#999,stroke-dasharray:4 3
  Q_anti_lam:::plan --> S_conversion_exists_unique:::plan --> hawkins_fit_bounds:::plan
  runoff_mono_CN:::done --> weighting_question:::plan
```
Solid orange: proved. Dashed white: planned.
