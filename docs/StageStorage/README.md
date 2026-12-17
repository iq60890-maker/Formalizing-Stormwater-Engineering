# Stage–storage in plain English

Author: Eswar Chandra Pudur Vrushailapathi.

Lean folder: `StormwaterLean/StageStorage/`.
Sources (all USDA-NRCS National Engineering Handbook, downloaded from directives.nrcs.usda.gov):

- **NEH Part 630, Chapter 17, Flood Routing** (210-VI-NEH, Amend. 69, April 2014),
  §630.1702(a), Steps 1–6 and Table 17-1, p. 17-5 (repeated as Table 17-9, p. 17-18):
  the elevation–storage table by the average-end-area method.
- **NEH Part 650 (Engineering Field Handbook), Chapter 11, Ponds and Reservoirs**
  (210-650-H, 2nd Ed., Feb 2021): §650.1103 E, p. 650-11.20, the 0.4 rule; §650.1117 C,
  pp. 650-11.82 to 650-11.83, the prismoidal formula and the excavated-pond example.
- **NEH Part 631 (Geology), Subpart X, Sediment Deposition** (August 2024), §631X.5(B)(6)–(7),
  p. 35: the "modified prismoidal equation", which is the frustum (conic) formula.

**Units:** every theorem holds in any consistent units (ft, acres, acre-ft as in NEH 630;
ft, ft², ft³ as in NEH 650). Only the worked examples use specific units.

The stage–storage relation tells a routing model how much water a pond holds at each water
level. It is built from the water surface area at a few contour elevations. The exact
relation is the integral of area over stage; the average-end-area, prismoidal and frustum
(conic) formulas are three ways of estimating that integral from a few areas. This module proves
when each method is exact, how far apart they can be, which way the errors go, and reproduces
the published NRCS examples from the definitions.

| File | Step | Content |
|---|---|---|
| `Basic.lean` | 1 | Storage as accumulated area: layers add up, storage grows with stage, `dV/dh = A`, one stage per storage; the power-law pond and the 0.4 rule |
| `EndArea.lean` | 2 | The average-end-area method and the NEH 630 storage table: exact for linear area, never low for convex area, never high for concave area |
| `Prismoidal.lean` | 3 | The prismoidal formula: exact for any cubic area; the sloped rectangular pond in closed form; how much average end area overestimates it |
| `Frustum.lean` | 4 | The frustum (conic) formula: exact for uniform side slopes; average end area minus frustum; the 50 % bound; refining contours |
| `Example.lean` | check | NEH 630 Table 17-1 and the NEH 650 excavated pond reproduced from the definitions |

No machine learning is used anywhere: every result is a proof checked by Lean. Validation
against the printed numbers: [VALIDATION.md](VALIDATION.md).

## Symbols

| Symbol | Meaning | Lean name |
|---|---|---|
| `h`, `z` | stage (water surface elevation, or height above the pond bottom) | `h`, `z` |
| `A(z)` | water surface area at stage `z` | `A` |
| `V` | storage (volume) | `storage A h₁ h₂` |
| `A₁`, `A₂` | areas of the lower and upper contours of a layer | `A₁`, `A₂` |
| `Aₘ` | area at mid-depth of a layer | `Am` |
| `d`, `D` | depth of a layer, full depth of a pond | `d`, `D` |
| `s` | linear size of the water surface, `√A` | `s₁`, `s₂` |
| `eᵢ`, `aᵢ` | elevation and area of contour `i` in a table | `e i`, `a i` |
| `L`, `W` | bottom length and width of a rectangular pond | `L`, `W` |
| `p`, `q` | sum of the two end slopes, sum of the two side slopes (horizontal : vertical) | `p`, `q` |

## Step 1: storage is accumulated area (`Basic.lean`)

The storage between two stages is `V = ∫ A(z) dz`. Every method in this module is a way of
estimating this one integral, so the properties proved here hold whichever method is used,
provided it is applied to the true area.

| Theorem | Statement | Plain English |
|---|---|---|
| `storage` (def) | `V(h₁, h₂) = ∫_{h₁}^{h₂} A(z) dz` | Storage between two stages is the area accumulated over depth |
| `storage_self` | `V(h, h) = 0` | No depth, no storage |
| `storage_add` | `V(h₀, h₁) + V(h₁, h₂) = V(h₀, h₂)` | Layers add up, so a table may accumulate increments (Table 17-1, column 6) |
| `storage_sum` | `Σ V(eᵢ, eᵢ₊₁) = V(e₀, eₙ)` | Any number of layers add up to the whole |
| `storage_nonneg` | `A ≥ 0` ⇒ `V ≥ 0` | Storage is never negative |
| `storage_pos` | `A > 0` inside a layer ⇒ `V > 0` | A layer with water surface holds water |
| `storage_mono` | `A ≥ 0` ⇒ `V` non-decreasing in stage | A higher water level never holds less |
| `storage_strictMono` | `A > 0` ⇒ `V` strictly increasing | A higher water level always holds more |
| `storage_hasDerivAt` | `dV/dh = A(h)` | One more foot of stage adds (about) the current surface area times one foot |
| `storage_continuous` | `V` is continuous in `h` | No jumps in the stage–storage curve |
| `storage_const` | `∫ c dz = (h₂ − h₁) c` | A vertical-walled layer holds area × depth |
| `bottom_le_storage`, `storage_le_top` | pond widening upward ⇒ `d·A_bottom ≤ V ≤ d·A_top` | True storage of a layer lies between the bottom-area and top-area estimates |
| `stage_of_storage_existsUnique` | `A > 0` ⇒ for every `V` in range, exactly one stage `h` | Stage can be read from storage, as routing needs (Module 6) |
| `stage_injective` | equal storage ⇒ equal stage | The inverse is single-valued |
| `powerLawArea` (def) | `A(z) = A_top (z/D)^k` | A family of pond shapes: area grows like a power of depth |
| `storage_powerLaw` | `V = A_top D / (k + 1)` | Capacity of such a pond, by integration |
| `powerLaw_factor` | `V = 1/(k+1) · A_top D` | The rule-of-thumb factor is `1/(k+1)` |
| `factor_eq_04_iff` | `1/(k+1) = 0.4 ⇔ k = 3/2` | NEH 650's "0.4 × area × depth" is exact for exactly one shape: area growing like depth^1.5 |
| `factor_cone` | `k = 2` ⇒ factor `1/3` | A cone or pyramid holds a third of area × depth |
| `factor_strictAnti` | larger `k` ⇒ smaller factor | Ponds whose area builds up faster near the top hold less for the same top area and depth |

The 0.4 rule, as derived:
1. Let the area grow as `A(z) = A_top (z/D)^k` from the deepest point (`z = 0`) to full depth.
2. Substitute `x = z/D`: `V = A_top D ∫₀¹ x^k dx = A_top D / (k + 1)`.
3. `1/(k+1) = 0.4` exactly when `k = 1.5`, between area growing linearly with depth
   (`k = 1`, factor 1/2) and a cone (`k = 2`, factor 1/3).

Figure: [ss_powerlaw.png](figures/ss_powerlaw.png).

## Step 2: average end area and the storage table (`EndArea.lean`)

NEH 630 builds the stage–storage table in six steps: list the elevations, read the area at each,
average consecutive areas (column 3), multiply by the depth increment (columns 4–5), and
accumulate (column 6).

| Theorem | Statement | Plain English |
|---|---|---|
| `avgEndArea` (def) | `(A₁ + A₂)/2 · d` | The average-end-area volume of one layer (columns 3–5) |
| `avgEndArea_nonneg` | non-negative inputs ⇒ non-negative volume | Sanity |
| `avgEndArea_comm` | order of the two contours does not matter | Sanity |
| `avgEndArea_mono` | larger areas ⇒ larger volume | Sanity |
| `integral_linear` | `∫ (α + β z) dz` in closed form | Helper |
| `avgEndArea_exact_of_linear` | `A` linear in the layer ⇒ average end area is exact | The method's hidden assumption: area changes in a straight line between contours |
| `convex_le_chord` | convex `A` lies below its chord | Helper: a convex area sags below the straight line |
| `storage_le_avgEndArea_of_convex` | `A` convex ⇒ `V ≤ avgEndArea` | For ponds whose area grows faster and faster with stage (every pond with straight side slopes), the method never underestimates |
| `avgEndArea_le_storage_of_concave` | `A` concave ⇒ `avgEndArea ≤ V` | For layers whose area grows more and more slowly (e.g. flat floodplain benches filling up), it never overestimates |
| `increment` (def) | column 5 of Table 17-1 | Storage increment of layer `i` |
| `accumulated` (def) | column 6 = running sum of column 5 | Accumulated storage at contour `n` |
| `accumulated_zero`, `accumulated_succ` | starts at 0; each row = previous + increment | Step 6 of NEH 630 |
| `increment_nonneg` | rising elevations, `A ≥ 0` ⇒ increment ≥ 0 | Sanity |
| `accumulated_mono` | column 6 never decreases | The table is a valid stage–storage curve |
| `accumulated_eq_storage_of_linear` | area linear between contours ⇒ table = true storage | The table is the exact storage of the pond whose area is interpolated linearly between contours |
| `storage_le_accumulated_of_convex` | area convex between contours ⇒ table ≥ true storage | Whole-table version: never low for convex ponds |

## Step 3: the prismoidal formula (`Prismoidal.lean`)

NEH 650 Ch. 11 estimates the volume of an excavated pond from three areas: at the ground
surface `A`, at mid-depth `B`, at the bottom `C`: `V = (A + 4B + C)/6 · D`. This is Simpson's
rule. A rectangular pond with straight side slopes has surface area `(L + p z)(W + q z)`, a
quadratic in depth, so the formula is exact for it.

| Theorem | Statement | Plain English |
|---|---|---|
| `prismoidal` (def) | `d/6 · (A₁ + 4 Aₘ + A₂)` | The prismoidal formula |
| `cubic` (def) | `c₀ + c₁ z + c₂ z² + c₃ z³` | Area laws up to cubic |
| `cubic_hasDerivAt`, `integral_cubic` | antiderivative and integral of a cubic | Helpers |
| `prismoidal_exact_cubic` | exact for every cubic area | Simpson's rule is exact up to cubics |
| `prismoidal_exact` | exact for any area equal to a cubic on the layer | The form used in Step 4 |
| `prismoidal_mean_mid` | `Aₘ = (A₁ + A₂)/2` turns it into average end area | Average end area is the prismoidal formula with a guessed middle area |
| `avgEndArea_sub_prismoidal` | difference `= (2/3) d ((A₁+A₂)/2 − Aₘ)` | Average end area is too high exactly when the measured middle area is below the mean of the end areas |
| `avgEndArea_sub_storage_quadratic` | quadratic area ⇒ error `c₂ d³/6` | Size of the average-end-area error for any quadratic area |
| `basinArea` (def) | `(L + p z)(W + q z)` | Rectangular pond with straight side slopes |
| `basinVolume` (def) | `L W D + (L q + W p) D²/2 + p q D³/3` | Its volume in closed form |
| `basinArea_eq_cubic` | the area is a quadratic | Helper |
| `basin_storage` | `∫₀ᴰ basinArea = basinVolume` | Closed form proved by integration |
| `basin_prismoidal` | prismoidal formula = `basinVolume` | NEH 650's formula is exact for this pond, not an approximation |
| `basinVolume_equal_slopes` | `Z:1` on all sides ⇒ `L W D + (L+W) Z D² + (4/3) Z² D³` | The familiar trapezoidal-basin formula |
| `basin_avgEndArea_sub` | average end area − true `= p q D³/6` | How much average end area overestimates the pond: grows with the cube of the depth |
| `basinVolume_le_avgEndArea` | slopes ≥ 0 ⇒ average end area ≥ true | Never underestimates such a pond |

Figure: [ss_efh_basin.png](figures/ss_efh_basin.png).

## Step 4: the frustum (conic) formula (`Frustum.lean`)

NEH 631 Subpart X computes reservoir capacity layer by layer with
`V = L/3 · (A_l + √(A_l A_u) + A_u)`, which it calls the modified prismoidal equation. This is
the volume of a frustum of a cone or pyramid. It is exact when the linear size of the water
surface (`√A`) grows in a straight line with stage, which is what uniform side slopes with
similar contour shapes give.

The derivation, as proved:
1. Uniform side slopes: `√A(z) = m + k z`, so `A(z) = (m + k z)²`, a quadratic.
2. The prismoidal formula is exact for quadratics (Step 3).
3. The mid-depth area is `((√A₁ + √A₂)/2)²`.
4. `d/6 (A₁ + 4 ((√A₁+√A₂)/2)² + A₂) = d/3 (A₁ + A₂ + √(A₁A₂))`.

| Theorem | Statement | Plain English |
|---|---|---|
| `frustum` (def) | `d/3 (A₁ + A₂ + √(A₁ A₂))` | The frustum (conic) formula |
| `frustum_sq`, `frustum_eq_sqrt` | the formula in terms of `√A₁`, `√A₂` | Helpers |
| `frustum_comm` | symmetric in the two contours | Sanity |
| `frustum_cone` | `A₁ = 0` ⇒ `V = d A₂/3` | A layer starting from a point is a cone |
| `frustum_cone_eq_powerLaw` | the cone agrees with Step 1's `k = 2` | Consistency between steps |
| `frustum_self` | equal areas ⇒ `V = A d` | A prism |
| `frustum_nonneg` | non-negative inputs ⇒ non-negative volume | Sanity |
| `frustum_between` | `d A₁ ≤ V ≤ d A₂` for `A₁ ≤ A₂` | Bracketed by the bottom- and top-area estimates |
| `frustum_eq_prismoidal` | frustum = prismoidal with `Aₘ = ((√A₁+√A₂)/2)²` | The frustum is the prismoidal formula for uniform slopes |
| `frustum_exact` | `√A` linear in stage ⇒ frustum is exact | Derived from Step 3; the formula's assumption made explicit |
| `avgEndArea_sub_frustum` | average end area − frustum `= d (√A₁ − √A₂)²/6` | The exact gap between the two methods |
| `frustum_le_avgEndArea` | frustum ≤ average end area | Average end area is never the smaller one |
| `frustum_eq_avgEndArea_iff` | equal ⇔ `A₁ = A₂` | They agree only for a prism |
| `avgEndArea_le_three_halves_frustum` | average end area ≤ 1.5 × frustum | Average end area is at most 50 % higher |
| `avgEndArea_cone` | `A₁ = 0` ⇒ exactly 1.5 × | The 50 % is reached in a layer that starts from a point, such as the bottom layer of Table 17-1 |
| `frustum_eq_weighted` | frustum = 2/3 · average end area + 1/3 · `d √(A₁A₂)` | The frustum blends the arithmetic and geometric means of the areas |
| `frustum_split` | adding a contour inside a uniformly sloped layer leaves the frustum total unchanged | The frustum method is consistent with itself; average end area is not |
| `slopedArea`, `layerStage` (defs) | uniformly sloped layer; stage of contour `i` of `n` | Helpers |
| `slopedSide_nonneg`, `slopedSide_layer` | side length ≥ 0; value at contour `i` | Helpers |
| `avgEndArea_layers_error` | `n` equal layers ⇒ table − true `= d (s₂ − s₁)²/(6 n²)` | Halving the contour interval cuts the average-end-area error to a quarter |

Figures: [ss_aea_over_frustum.png](figures/ss_aea_over_frustum.png),
[ss_layers_error.png](figures/ss_layers_error.png).

## Check: the published examples (`Example.lean`)

| Theorem | Statement | Plain English |
|---|---|---|
| `t171Elev`, `t171Area` (defs) | Table 17-1, columns 1 and 2 | The input data, as printed |
| `roundsTo` (def) | `|x − p| ≤ 0.005` | "prints as `p` to two decimals" |
| `t171_col3`, `t171_col4`, `t171_col5`, `t171_col6` | every printed value of columns 3–6 | Table 17-1 is reproduced from the definitions |
| `t171_total` | storage at 600 ft is exactly 3,994.01 acre-ft | The final total is exact, not just rounded |
| `t171_unrounded` | NEH accumulated unrounded increments | Explains why 1,715.79 + 1,028.18 ≠ the printed 2,743.96 |
| `t171Elev_mono`, `t171Area_nonneg`, `t171_mono` | the table is a valid, rising stage–storage curve | Instance of `accumulated_mono` |
| `t171_first_layer` | bottom layer as a cone: 6.43 acre-ft; 9.64 is exactly 1.5 × that | The worst case of the 50 % bound occurs in the published table |
| `t171_frustum_total_lt` | frustum total < 3,994.01 | Instance of `frustum_le_avgEndArea` |
| `efhArea` (def) | the excavated pond, `(100 + 6z)(40 + 4z)` | NEH 650 example |
| `efh_areas` | 15,136, 34,816, 4,000 ft² | Printed areas reproduced |
| `efh_sum` | `A + 4B + C = 53,952`, not 59,952 | A typo in the printed sum |
| `efh_volume` | prismoidal = integral = 107,904 ft³ | The printed answer is exact |
| `efh_cuyd` | 3,996 < 107,904/27 < 3,997 | Printed 3,996 yd³ |
| `efh_avgEndArea` | average end area 114,816 ft³, 6,912 ft³ too high | Would overestimate this pond by 6.4 % |
| `efh_units` | 1 yd³ ≈ 0.00062 acre-ft ≈ 202.0 gal | Printed conversions checked |
| `efh_acft` | exact 2.477 acre-ft; printed 2.48 from rounded inputs | Printed storage checked |
| `gal_per_acft` | 1 acre-ft = 325,851.4 gal | The chapter prints 325,857 |
| `efh_rule04` | `0.4 × 12.5 × 3.2 = 16.0`, the `k = 3/2` power-law pond | Printed 0.4-rule example reproduced |

Figure: [ss_table171.png](figures/ss_table171.png).

## Theorem networks

One image per step: [Step 1](network_Basic.png), [Step 2](network_EndArea.png),
[Step 3](network_Prismoidal.png), [Step 4](network_Frustum.png), [check](network_Example.png),
and the whole module: [network.png](network.png) (table: [network.md](network.md)).
An arrow A → B means "B is stated or proved using A"; grey nodes come from earlier steps.

## Noticed, not investigated

- Table 17-1's capacity at 600 ft is 3,994.01 acre-ft ≈ 0.49 × surface area × depth
  (271.35 acres × 30 ft), close to the `k = 1` shape (factor 1/2), not to the 0.4 rule.
