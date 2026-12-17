/-
Time of concentration — Step 3: shallow concentrated flow and open channel flow (Manning).

Source: USDA-NRCS, TR-55 (1986), Chapter 3, p. 3-4, Eq. 3-4 (Manning's equation) and Figure 3-1;
        TR-55 Appendix F, p. F-1 (unnumbered equations for Figure 3-1):
        unpaved `V = 16.1345 √s`, paved `V = 20.3282 √s`. NEH 630 Ch. 15 (draft 2008),
        Table 15-2, p. 15-5, repeats them (printing the paved constant as 20.328).

Units (US customary, as in TR-55): velocity `V` in ft/s, hydraulic radius `R` in ft,
slope `s` in ft/ft, Manning's `n` dimensionless, lengths in ft, times in hours.
-/
import StormwaterLean.TimeOfConcentration.SheetFlow

namespace Tc

open Real

/-! ## Manning's equation (TR-55 Eq. 3-4) -/

/-- Average channel velocity by Manning's equation (TR-55 Eq. 3-4), ft/s:
`V = 1.49 R^(2/3) √s / n`, with `R` the hydraulic radius (ft), `s` the slope, `n` the roughness. -/
noncomputable def manningV (n R s : ℝ) : ℝ := 1.49 * R ^ ((2 : ℝ) / 3) * √s / n

/-- Manning velocity is positive for positive roughness, hydraulic radius and slope. -/
theorem manningV_pos {n R s : ℝ} (hn : 0 < n) (hR : 0 < R) (hs : 0 < s) : 0 < manningV n R s := by
  unfold manningV; positivity

/-- **Bigger channels are faster.** Velocity strictly increases with the hydraulic radius. -/
theorem manningV_strictMono_R {n R₁ R₂ s : ℝ} (hn : 0 < n) (hR : 0 ≤ R₁) (h : R₁ < R₂)
    (hs : 0 < s) : manningV n R₁ s < manningV n R₂ s := by
  unfold manningV
  gcongr

/-- **Rougher channels are slower.** Velocity strictly decreases with Manning's `n`. -/
theorem manningV_strictAnti_n {n₁ n₂ R s : ℝ} (hn : 0 < n₁) (h : n₁ < n₂) (hR : 0 < R)
    (hs : 0 < s) : manningV n₂ R s < manningV n₁ R s := by
  unfold manningV
  gcongr

/-- **Steeper channels are faster.** Velocity strictly increases with slope. -/
theorem manningV_strictMono_s {n R s₁ s₂ : ℝ} (hn : 0 < n) (hR : 0 < R) (hs : 0 ≤ s₁)
    (h : s₁ < s₂) : manningV n R s₁ < manningV n R s₂ := by
  unfold manningV
  gcongr

/-- Multiplying the slope by `k ≥ 0` multiplies the Manning velocity by `√k`. -/
theorem manningV_scale_s {n R s k : ℝ} (hk : 0 ≤ k) :
    manningV n R (k * s) = √k * manningV n R s := by
  unfold manningV
  rw [Real.sqrt_mul hk]
  ring

/-- Channel travel time: a reach of length `L` at Manning velocity (TR-55 Eqs. 3-1, 3-4). -/
noncomputable def channelTt (n R s L : ℝ) : ℝ := Tt L (manningV n R s)

/-- A channel reach of positive length takes a positive time. -/
theorem channelTt_pos {n R s L : ℝ} (hn : 0 < n) (hR : 0 < R) (hs : 0 < s) (hL : 0 < L) :
    0 < channelTt n R s L :=
  Tt_pos hL (manningV_pos hn hR hs)

/-- Multiplying the slope by `k > 0` divides channel travel time by `√k`. -/
theorem channelTt_scale_s {n R s L k : ℝ} (hk : 0 < k) (hn : 0 < n) (hR : 0 < R)
    (hs : 0 < s) : channelTt n R (k * s) L = channelTt n R s L / √k := by
  unfold channelTt
  rw [manningV_scale_s hk.le, Tt_scale_V (manningV_pos hn hR hs) (Real.sqrt_pos.mpr hk)]

/-! ## Shallow concentrated flow (TR-55 Figure 3-1, Appendix F) -/

/-- Shallow concentrated flow velocity, unpaved surface (TR-55 Appendix F, p. F-1), ft/s: `V = 16.1345 √s`. -/
noncomputable def shallowVUnpaved (s : ℝ) : ℝ := 16.1345 * √s

/-- Shallow concentrated flow velocity, paved surface (TR-55 Appendix F, p. F-1), ft/s: `V = 20.3282 √s`. -/
noncomputable def shallowVPaved (s : ℝ) : ℝ := 20.3282 * √s

/-- Shallow concentrated flow velocity, choosing the paved or unpaved curve of Figure 3-1. -/
noncomputable def shallowV (paved : Bool) (s : ℝ) : ℝ :=
  if paved then shallowVPaved s else shallowVUnpaved s

/-- The velocity coefficient `K` in `V = K √s` (20.3282 paved, 16.1345 unpaved). -/
noncomputable def shallowK (paved : Bool) : ℝ := if paved then 20.3282 else 16.1345

/-- Shallow concentrated flow has the form `V = K √s`. -/
theorem shallowV_eq (paved : Bool) (s : ℝ) : shallowV paved s = shallowK paved * √s := by
  cases paved <;> simp [shallowV, shallowK, shallowVPaved, shallowVUnpaved]

/-- The coefficient `K` is positive. -/
theorem shallowK_pos (paved : Bool) : 0 < shallowK paved := by
  cases paved <;> norm_num [shallowK]

/-- Shallow concentrated flow velocity is positive on any positive slope. -/
theorem shallowV_pos (paved : Bool) {s : ℝ} (hs : 0 < s) : 0 < shallowV paved s := by
  rw [shallowV_eq]
  have := shallowK_pos paved
  positivity

/-- **Steeper is faster.** Shallow concentrated flow velocity strictly increases with slope. -/
theorem shallowV_strictMono_s (paved : Bool) {s₁ s₂ : ℝ} (hs : 0 ≤ s₁) (h : s₁ < s₂) :
    shallowV paved s₁ < shallowV paved s₂ := by
  rw [shallowV_eq, shallowV_eq]
  have := shallowK_pos paved
  gcongr

/-- **Pavement speeds flow up.** At the same positive slope, paved shallow flow is strictly
faster than unpaved. -/
theorem shallowV_paved_gt_unpaved {s : ℝ} (hs : 0 < s) :
    shallowVUnpaved s < shallowVPaved s := by
  unfold shallowVUnpaved shallowVPaved
  have : 0 < √s := Real.sqrt_pos.mpr hs
  nlinarith

/-- The paved velocity is a fixed multiple of the unpaved velocity at every slope:
`V_paved = (20.3282 / 16.1345) V_unpaved ≈ 1.26 V_unpaved`. -/
theorem shallowV_paved_ratio (s : ℝ) :
    shallowVPaved s = (20.3282 / 16.1345) * shallowVUnpaved s := by
  unfold shallowVPaved shallowVUnpaved; ring

/-- Shallow concentrated flow travel time over a reach of length `L` (TR-55 Eq. 3-1). -/
noncomputable def shallowTt (paved : Bool) (L s : ℝ) : ℝ := Tt L (shallowV paved s)

/-- A shallow concentrated flow reach of positive length takes a positive time. -/
theorem shallowTt_pos (paved : Bool) {L s : ℝ} (hL : 0 < L) (hs : 0 < s) :
    0 < shallowTt paved L s :=
  Tt_pos hL (shallowV_pos paved hs)

/-- Multiplying the slope by `k > 0` divides shallow flow travel time by `√k`. -/
theorem shallowTt_scale_s (paved : Bool) {L s k : ℝ} (hk : 0 < k) (hs : 0 < s) :
    shallowTt paved L (k * s) = shallowTt paved L s / √k := by
  unfold shallowTt
  have hV : shallowV paved (k * s) = √k * shallowV paved s := by
    rw [shallowV_eq, shallowV_eq, Real.sqrt_mul hk.le]; ring
  rw [hV, Tt_scale_V (shallowV_pos paved hs) (Real.sqrt_pos.mpr hk)]

/-! ## Where the Appendix F coefficients come from

TR-55 Appendix F says the two curves of Figure 3-1 are Manning's equation with
`n = 0.025, R = 0.2 ft` (paved) and `n = 0.05, R = 0.4 ft` (unpaved). The theorems below show
that the published coefficients match Manning with the unit constant **1.486**, to within
0.0001 ft/s, whereas the 1.49 of Eq. 3-4 would give coefficients more than 0.04 ft/s higher. -/

/-- Cube of `0.4^(2/3)` is `0.16`. -/
theorem rpow_two_thirds_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ ((2 : ℝ) / 3)) ^ 3 = x ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- Numerical bracket: `0.5428834 < 0.4^(2/3) < 0.5428836`. -/
theorem rpow_04_bounds :
    0.5428834 < (0.4 : ℝ) ^ ((2 : ℝ) / 3) ∧ (0.4 : ℝ) ^ ((2 : ℝ) / 3) < 0.5428836 := by
  have hc := rpow_two_thirds_cube (show (0 : ℝ) ≤ 0.4 by norm_num)
  have hpos : 0 ≤ (0.4 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  set x := (0.4 : ℝ) ^ ((2 : ℝ) / 3)
  constructor
  · by_contra h
    push Not at h
    have : x ^ 3 ≤ (0.5428834 : ℝ) ^ 3 := pow_le_pow_left₀ hpos h 3
    norm_num at hc this
    linarith
  · by_contra h
    push Not at h
    have : (0.5428836 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
    norm_num at hc this
    linarith

/-- Numerical bracket: `0.3419950 < 0.2^(2/3) < 0.3419954`. -/
theorem rpow_02_bounds :
    0.341995 < (0.2 : ℝ) ^ ((2 : ℝ) / 3) ∧ (0.2 : ℝ) ^ ((2 : ℝ) / 3) < 0.3419954 := by
  have hc := rpow_two_thirds_cube (show (0 : ℝ) ≤ 0.2 by norm_num)
  have hpos : 0 ≤ (0.2 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  set x := (0.2 : ℝ) ^ ((2 : ℝ) / 3)
  constructor
  · by_contra h
    push Not at h
    have : x ^ 3 ≤ (0.341995 : ℝ) ^ 3 := pow_le_pow_left₀ hpos h 3
    norm_num at hc this
    linarith
  · by_contra h
    push Not at h
    have : (0.3419954 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
    norm_num at hc this
    linarith

/-- Manning's equation with a general unit constant `k`: `V = k R^(2/3) √s / n`. -/
noncomputable def manningVk (k n R s : ℝ) : ℝ := k * R ^ ((2 : ℝ) / 3) * √s / n

/-- TR-55's Eq. 3-4 is the general form with `k = 1.49`. -/
theorem manningV_eq_k (n R s : ℝ) : manningV n R s = manningVk 1.49 n R s := rfl

/-- **Unpaved coefficient.** `16.1345` equals Manning's `1.486 · 0.4^(2/3) / 0.05` to within
`0.0001`: unpaved shallow flow is Manning with `k = 1.486`, `n = 0.05`, `R = 0.4 ft`. -/
theorem unpaved_coeff_eq_manning_1486 :
    |manningVk 1.486 0.05 0.4 1 - 16.1345| < 0.0001 := by
  obtain ⟨h1, h2⟩ := rpow_04_bounds
  unfold manningVk
  rw [Real.sqrt_one, abs_lt]
  set x := (0.4 : ℝ) ^ ((2 : ℝ) / 3)
  have e : 1.486 * x * 1 / 0.05 = 29.72 * x := by ring
  rw [e]
  constructor <;> linarith

/-- **Paved coefficient.** `20.3282` equals Manning's `1.486 · 0.2^(2/3) / 0.025` to within
`0.0001`: paved shallow flow is Manning with `k = 1.486`, `n = 0.025`, `R = 0.2 ft`. -/
theorem paved_coeff_eq_manning_1486 :
    |manningVk 1.486 0.025 0.2 1 - 20.3282| < 0.0001 := by
  obtain ⟨h1, h2⟩ := rpow_02_bounds
  unfold manningVk
  rw [Real.sqrt_one, abs_lt]
  set x := (0.2 : ℝ) ^ ((2 : ℝ) / 3)
  have e : 1.486 * x * 1 / 0.025 = 59.44 * x := by ring
  rw [e]
  constructor <;> linarith

/-- With the `1.49` of Eq. 3-4 instead, the unpaved coefficient would exceed 16.1345 by
more than 0.04 ft/s: Appendix F was computed with 1.486, not 1.49. -/
theorem unpaved_coeff_with_149 : 16.1345 + 0.04 < manningV 0.05 0.4 1 := by
  obtain ⟨h1, h2⟩ := rpow_04_bounds
  unfold manningV
  rw [Real.sqrt_one]
  set x := (0.4 : ℝ) ^ ((2 : ℝ) / 3)
  have e : 1.49 * x * 1 / 0.05 = 29.8 * x := by ring
  rw [e]
  linarith

/-- With `1.49` the paved coefficient would exceed 20.3282 by more than 0.05 ft/s. -/
theorem paved_coeff_with_149 : 20.3282 + 0.05 < manningV 0.025 0.2 1 := by
  obtain ⟨h1, h2⟩ := rpow_02_bounds
  unfold manningV
  rw [Real.sqrt_one]
  set x := (0.2 : ℝ) ^ ((2 : ℝ) / 3)
  have e : 1.49 * x * 1 / 0.025 = 59.6 * x := by ring
  rw [e]
  linarith

/-! ## A whole flow path: sheet, shallow concentrated and channel segments -/

/-- One segment of a TR-55 flow path. -/
inductive Segment
  /-- Sheet flow: roughness `n`, length `L`, 2-year rainfall `P2`, slope `s`. -/
  | sheet (n L P2 s : ℝ)
  /-- Shallow concentrated flow: paved or not, length `L`, slope `s`. -/
  | shallow (paved : Bool) (L s : ℝ)
  /-- Channel flow: roughness `n`, hydraulic radius `R`, slope `s`, length `L`. -/
  | channel (n R s L : ℝ)

namespace Segment

/-- Travel time of a segment in hours (TR-55 Eqs. 3-1, 3-3, 3-4 and Figure 3-1). -/
noncomputable def time : Segment → ℝ
  | sheet n L P2 s => sheetTt n L P2 s
  | shallow paved L s => shallowTt paved L s
  | channel n R s L => channelTt n R s L

/-- A segment is physically valid when all its inputs are positive. -/
def Valid : Segment → Prop
  | sheet n L P2 s => 0 < n ∧ 0 < L ∧ 0 < P2 ∧ 0 < s
  | shallow _ L s => 0 < L ∧ 0 < s
  | channel n R s L => 0 < n ∧ 0 < R ∧ 0 < s ∧ 0 < L

/-- The same segment with its slope multiplied by `k`. -/
def scaleSlope (k : ℝ) : Segment → Segment
  | sheet n L P2 s => sheet n L P2 (k * s)
  | shallow paved L s => shallow paved L (k * s)
  | channel n R s L => channel n R (k * s) L

/-- Every valid segment takes a positive time. -/
theorem time_pos : ∀ {g : Segment}, g.Valid → 0 < g.time
  | sheet _ _ _ _, ⟨hn, hL, hP, hs⟩ => sheetTt_pos hn hL hP hs
  | shallow paved _ _, ⟨hL, hs⟩ => shallowTt_pos paved hL hs
  | channel _ _ _ _, ⟨hn, hR, hs, hL⟩ => channelTt_pos hn hR hs hL

/-- **Slope sensitivity of one segment.** Multiplying the slope by `k ≥ 1` divides the
segment's time by a factor between `k^0.4` (sheet flow) and `k^0.5` (shallow, channel). -/
theorem time_scaleSlope_bounds {k : ℝ} (hk : 1 ≤ k) : ∀ {g : Segment}, g.Valid →
    k ^ (-(0.5 : ℝ)) * g.time ≤ (g.scaleSlope k).time ∧
      (g.scaleSlope k).time ≤ k ^ (-(0.4 : ℝ)) * g.time
  | sheet n L P2 s, ⟨hn, hL, hP, hs⟩ => by
    have hk0 : 0 < k := by linarith
    have ht := sheetTt_pos hn hL hP hs
    simp only [scaleSlope, time]
    rw [sheetTt_scale_s hk0 hP hs, Real.rpow_neg hk0.le, Real.rpow_neg hk0.le]
    have h45 : k ^ (0.4 : ℝ) ≤ k ^ (0.5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk (by norm_num)
    have h4 : 0 < k ^ (0.4 : ℝ) := by positivity
    constructor
    · rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_left ht.le h4 h45
    · rw [inv_mul_eq_div]
  | shallow paved L s, ⟨hL, hs⟩ => by
    have hk0 : 0 < k := by linarith
    have ht := shallowTt_pos paved hL hs
    simp only [scaleSlope, time]
    rw [shallowTt_scale_s paved hk0 hs, Real.rpow_neg hk0.le, Real.rpow_neg hk0.le,
      show k ^ (0.5 : ℝ) = √k by rw [Real.sqrt_eq_rpow]; norm_num]
    have h45 : k ^ (0.4 : ℝ) ≤ √k := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hk (by norm_num)
    have h4 : 0 < k ^ (0.4 : ℝ) := by positivity
    constructor
    · rw [inv_mul_eq_div]
    · rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_left ht.le h4 h45
  | channel n R s L, ⟨hn, hR, hs, hL⟩ => by
    have hk0 : 0 < k := by linarith
    have ht := channelTt_pos hn hR hs hL
    simp only [scaleSlope, time]
    rw [channelTt_scale_s hk0 hn hR hs, Real.rpow_neg hk0.le, Real.rpow_neg hk0.le,
      show k ^ (0.5 : ℝ) = √k by rw [Real.sqrt_eq_rpow]; norm_num]
    have h45 : k ^ (0.4 : ℝ) ≤ √k := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hk (by norm_num)
    have h4 : 0 < k ^ (0.4 : ℝ) := by positivity
    constructor
    · rw [inv_mul_eq_div]
    · rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_left ht.le h4 h45

end Segment

/-- Time of concentration of a TR-55 flow path: the sum of its segment travel times
(TR-55 Eq. 3-2). -/
noncomputable def pathTc (p : List Segment) : ℝ := TcSum (p.map Segment.time)

/-- **Additivity.** Joining two flow paths adds their times of concentration. -/
theorem pathTc_append (p₁ p₂ : List Segment) : pathTc (p₁ ++ p₂) = pathTc p₁ + pathTc p₂ := by
  simp [pathTc, TcSum_append]

/-- A non-empty path of valid segments has a positive time of concentration. -/
theorem pathTc_pos {p : List Segment} (hne : p ≠ []) (hv : ∀ g ∈ p, g.Valid) : 0 < pathTc p := by
  apply TcSum_pos (by simpa using hne)
  intro t ht
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ht
  exact Segment.time_pos (hv g hg)

/-- **Slope elasticity of Tc is between −0.5 and −0.4.** Making every slope of a valid path
`k ≥ 1` times steeper divides its `Tc` by at least `k^0.4` and at most `k^0.5`. -/
theorem pathTc_scaleSlope_bounds {p : List Segment} {k : ℝ} (hk : 1 ≤ k)
    (hv : ∀ g ∈ p, g.Valid) :
    k ^ (-(0.5 : ℝ)) * pathTc p ≤ pathTc (p.map (Segment.scaleSlope k)) ∧
      pathTc (p.map (Segment.scaleSlope k)) ≤ k ^ (-(0.4 : ℝ)) * pathTc p := by
  unfold pathTc
  rw [List.map_map, ← TcSum_map_mul, ← TcSum_map_mul]
  exact ⟨TcSum_map_le p fun g hg => (Segment.time_scaleSlope_bounds hk (hv g hg)).1,
    TcSum_map_le p fun g hg => (Segment.time_scaleSlope_bounds hk (hv g hg)).2⟩

/-- **Steeper is faster, for a whole path.** Making every slope steeper (`k ≥ 1`) never
increases the time of concentration. -/
theorem pathTc_scaleSlope_le {p : List Segment} {k : ℝ} (hk : 1 ≤ k) (hv : ∀ g ∈ p, g.Valid) :
    pathTc (p.map (Segment.scaleSlope k)) ≤ pathTc p := by
  have h := (pathTc_scaleSlope_bounds hk hv).2
  have hle : k ^ (-(0.4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hk (by norm_num)
  have h0 : 0 ≤ pathTc p := by
    by_cases hne : p = []
    · simp [hne, pathTc]
    · exact (pathTc_pos hne hv).le
  nlinarith

end Tc
