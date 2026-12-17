/-
Time of concentration — Step 5: the lag method (NEH 630 Ch. 15) against the segment method
(TR-55 Ch. 3).

Source: NEH Part 630 Chapter 15 (draft 2008), Eqs. 15-2, 15-3a, 15-3b; TR-55 Chapter 3, Eqs. 3-1 to 3-4 and
        Appendix F.

To compare the two we take the lag method's average land slope `Y` (percent) equal to the
flow path slope `s` (ft/ft) of the segment method, `Y = 100 s`, and use the same flow length.
That identification is an assumption of the comparison, stated as a hypothesis everywhere.

Findings proved here:
* Against any reach whose velocity has the Manning form `V = K √s` (shallow concentrated flow,
  or a channel with fixed `n` and `R`), the ratio of the two `Tc` values does not depend on
  the slope at all. The methods agree at exactly one flow length,
  `ℓ* = (6K/19)^5 (S+1)^3.5`; the lag method gives the longer `Tc` below it and the shorter
  above it.
* Against pure sheet flow, the ratio does not depend on the flow length.
* For any segment-method `Tc` at or above the lag method's `CN = 100` value, there is exactly
  one curve number at which the two methods agree, with an explicit formula.
-/
import StormwaterLean.TimeOfConcentration.Manning
import StormwaterLean.TimeOfConcentration.Lag

namespace Tc

open Real

/-- Lag-method `Tc` with the slope given in ft/ft (`Y = 100 s` percent):
`Tc = ℓ^0.8 (S+1)^0.7 / (11400 √s)`. -/
theorem lagTc_slope_ftft {ℓ S s : ℝ} (hs : 0 ≤ s) :
    lagTc ℓ S (100 * s) = ℓ ^ (0.8 : ℝ) * (S + 1) ^ (0.7 : ℝ) / (11400 * √s) := by
  rw [lagTc_eq, Real.mul_rpow (by norm_num) hs, Real.sqrt_eq_rpow]
  have h100 : (100 : ℝ) ^ (0.5 : ℝ) = 10 := by
    rw [show (100 : ℝ) = 10 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h100]
  norm_num
  ring

/-! ## Against Manning-type reaches `V = K √s`: slope drops out -/

/-- **Slope-free ratio.** For a reach of length `ℓ` with velocity `K √s`, the lag-method `Tc`
divided by the reach travel time is `(6K/19) (S+1)^0.7 / ℓ^0.2`, independent of the slope. -/
theorem lagTc_div_Tt_manningType {ℓ S s K : ℝ} (hℓ : 0 < ℓ) (hS : -1 < S) (hs : 0 < s)
    (hK : 0 < K) :
    lagTc ℓ S (100 * s) / Tt ℓ (K * √s) = (6 * K / 19) * (S + 1) ^ (0.7 : ℝ) / ℓ ^ (0.2 : ℝ) := by
  rw [lagTc_slope_ftft hs.le]
  unfold Tt
  have h2 : 0 < ℓ ^ (0.2 : ℝ) := by positivity
  have hsplit : ℓ ^ (0.8 : ℝ) = ℓ / ℓ ^ (0.2 : ℝ) := by
    rw [eq_div_iff h2.ne', ← Real.rpow_add hℓ]; norm_num
  have : 0 < √s := Real.sqrt_pos.mpr hs
  have : 0 < S + 1 := by linarith
  rw [hsplit]
  field_simp
  ring

/-- The **agreement length** for a Manning-type reach `V = K √s`:
`ℓ* = (6K/19)^5 (S+1)^3.5` ft. -/
noncomputable def agreementLength (K S : ℝ) : ℝ := (6 * K / 19) ^ (5 : ℕ) * (S + 1) ^ (3.5 : ℝ)

/-- `ℓ^0.2 < c` exactly when `ℓ < c^5` (for `ℓ, c ≥ 0`). -/
theorem rpow_02_lt_iff {ℓ c : ℝ} (hℓ : 0 ≤ ℓ) (hc : 0 ≤ c) : ℓ ^ (0.2 : ℝ) < c ↔ ℓ < c ^ (5 : ℕ) := by
  have h5 : (ℓ ^ (0.2 : ℝ)) ^ (5 : ℕ) = ℓ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ]; norm_num
  constructor
  · intro h
    calc ℓ = (ℓ ^ (0.2 : ℝ)) ^ (5 : ℕ) := h5.symm
      _ < c ^ (5 : ℕ) := pow_lt_pow_left₀ h (by positivity) (by norm_num)
  · intro h
    by_contra h'
    push Not at h'
    have : c ^ (5 : ℕ) ≤ (ℓ ^ (0.2 : ℝ)) ^ (5 : ℕ) := pow_le_pow_left₀ hc h' 5
    rw [h5] at this
    linarith

/-- `(6K/19 · (S+1)^0.7)^5 = ℓ*`. -/
theorem agreementLength_eq_pow {K S : ℝ} (hS : -1 < S) :
    ((6 * K / 19) * (S + 1) ^ (0.7 : ℝ)) ^ (5 : ℕ) = agreementLength K S := by
  unfold agreementLength
  rw [mul_pow, ← Real.rpow_natCast ((S + 1) ^ (0.7 : ℝ)), ← Real.rpow_mul (by linarith)]
  norm_num

/-- `ℓ^0.2 = c` exactly when `ℓ = c^5` (for `ℓ, c ≥ 0`). -/
theorem rpow_02_eq_iff {ℓ c : ℝ} (hℓ : 0 ≤ ℓ) (hc : 0 ≤ c) : ℓ ^ (0.2 : ℝ) = c ↔ ℓ = c ^ (5 : ℕ) := by
  have h5 : (ℓ ^ (0.2 : ℝ)) ^ (5 : ℕ) = ℓ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ]; norm_num
  constructor
  · intro h; rw [← h, h5]
  · intro h
    rw [h, ← Real.rpow_natCast, ← Real.rpow_mul hc]; norm_num

/-- Core comparison: lag `Tc` against `Tt` of a Manning-type reach, as a comparison of
`(6K/19)(S+1)^0.7` with `ℓ^0.2`. -/
theorem lagTc_sub_Tt_manningType {ℓ S s K : ℝ} (hℓ : 0 < ℓ) (hS : -1 < S) (hs : 0 < s)
    (hK : 0 < K) :
    lagTc ℓ S (100 * s) - Tt ℓ (K * √s) =
      Tt ℓ (K * √s) / ℓ ^ (0.2 : ℝ) * ((6 * K / 19) * (S + 1) ^ (0.7 : ℝ) - ℓ ^ (0.2 : ℝ)) := by
  have hT : 0 < Tt ℓ (K * √s) := Tt_pos hℓ (by positivity)
  have hr := lagTc_div_Tt_manningType hℓ hS hs hK
  have h2 : 0 < ℓ ^ (0.2 : ℝ) := by positivity
  rw [div_eq_iff hT.ne'] at hr
  rw [hr]
  field_simp

/-- **Agreement length theorem.** Against a Manning-type reach `V = K √s` of the same length
and slope, the lag method gives the **longer** `Tc` exactly when the flow length is below
`ℓ* = (6K/19)^5 (S+1)^3.5`, whatever the slope. -/
theorem Tt_lt_lagTc_iff {ℓ S s K : ℝ} (hℓ : 0 < ℓ) (hS : -1 < S) (hs : 0 < s) (hK : 0 < K) :
    Tt ℓ (K * √s) < lagTc ℓ S (100 * s) ↔ ℓ < agreementLength K S := by
  have hT : 0 < Tt ℓ (K * √s) := Tt_pos hℓ (by positivity)
  have h2 : 0 < ℓ ^ (0.2 : ℝ) := by positivity
  have hc : 0 ≤ (6 * K / 19) * (S + 1) ^ (0.7 : ℝ) := by
    have : 0 < S + 1 := by linarith
    positivity
  have hA : 0 < Tt ℓ (K * √s) / ℓ ^ (0.2 : ℝ) := by positivity
  rw [← sub_pos, lagTc_sub_Tt_manningType hℓ hS hs hK, ← agreementLength_eq_pow hS,
    ← rpow_02_lt_iff hℓ.le hc, mul_pos_iff_of_pos_left hA, sub_pos]

/-- The two methods give the **same** `Tc` exactly at the agreement length. -/
theorem lagTc_eq_Tt_iff {ℓ S s K : ℝ} (hℓ : 0 < ℓ) (hS : -1 < S) (hs : 0 < s) (hK : 0 < K) :
    lagTc ℓ S (100 * s) = Tt ℓ (K * √s) ↔ ℓ = agreementLength K S := by
  have hT : 0 < Tt ℓ (K * √s) := Tt_pos hℓ (by positivity)
  have h2 : 0 < ℓ ^ (0.2 : ℝ) := by positivity
  have hc : 0 ≤ (6 * K / 19) * (S + 1) ^ (0.7 : ℝ) := by
    have : 0 < S + 1 := by linarith
    positivity
  rw [← sub_eq_zero, lagTc_sub_Tt_manningType hℓ hS hs hK, ← agreementLength_eq_pow hS,
    ← rpow_02_eq_iff hℓ.le hc, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h (by positivity)
    · exact h.symm
  · intro h; exact Or.inr h.symm

/-- Above the agreement length the lag method gives the **shorter** `Tc`. -/
theorem lagTc_lt_Tt_iff {ℓ S s K : ℝ} (hℓ : 0 < ℓ) (hS : -1 < S) (hs : 0 < s) (hK : 0 < K) :
    lagTc ℓ S (100 * s) < Tt ℓ (K * √s) ↔ agreementLength K S < ℓ := by
  constructor
  · intro h
    rcases lt_trichotomy ℓ (agreementLength K S) with h' | h' | h'
    · exact absurd ((Tt_lt_lagTc_iff hℓ hS hs hK).mpr h') (not_lt.mpr h.le)
    · exact absurd ((lagTc_eq_Tt_iff hℓ hS hs hK).mpr h') h.ne
    · exact h'
  · intro h
    rcases lt_trichotomy (lagTc ℓ S (100 * s)) (Tt ℓ (K * √s)) with h' | h' | h'
    · exact h'
    · exact absurd ((lagTc_eq_Tt_iff hℓ hS hs hK).mp h') h.ne'
    · exact absurd ((Tt_lt_lagTc_iff hℓ hS hs hK).mp h') (not_lt.mpr h.le)

/-- The agreement length grows with the retention `S` (so it shrinks as CN rises). -/
theorem agreementLength_strictMono_S {K S₁ S₂ : ℝ} (hK : 0 < K) (hS : -1 < S₁) (h : S₁ < S₂) :
    agreementLength K S₁ < agreementLength K S₂ := by
  unfold agreementLength
  have : 0 ≤ S₁ + 1 := by linarith
  have : S₁ + 1 < S₂ + 1 := by linarith
  gcongr

/-- For a valid curve number the agreement length is at least its `CN = 100` value `(6K/19)^5`. -/
theorem agreementLength_ge {K S : ℝ} (hK : 0 < K) (hS : 0 ≤ S) :
    (6 * K / 19) ^ (5 : ℕ) ≤ agreementLength K S := by
  unfold agreementLength
  have : 1 ≤ (S + 1) ^ (3.5 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have : 0 ≤ (6 * K / 19) ^ (5 : ℕ) := by positivity
  nlinarith

/-! ## Shallow concentrated flow: universal thresholds -/

/-- Shallow concentrated flow travel time is a Manning-type reach `Tt ℓ (K √s)`. -/
theorem shallowTt_eq_manningType (paved : Bool) (ℓ s : ℝ) :
    shallowTt paved ℓ s = Tt ℓ (shallowK paved * √s) := by
  rw [shallowTt, shallowV_eq]

/-- **Universal threshold, unpaved.** On any flow path shorter than 3,433 ft of unpaved shallow
concentrated flow, the lag method gives a longer `Tc` than the segment method, for every
valid curve number and every slope (`(6 · 16.1345 / 19)^5 ≈ 3433.7`). -/
theorem shallowTt_unpaved_lt_lagTcCN {ℓ CN s : ℝ} (hℓ : 0 < ℓ) (hℓmax : ℓ ≤ 3433)
    (h0 : 0 < CN) (h100 : CN ≤ 100) (hs : 0 < s) :
    shallowTt false ℓ s < lagTcCN ℓ CN (100 * s) := by
  have hS := NRCS.S_nonneg h0 h100
  rw [shallowTt_eq_manningType, lagTcCN, Tt_lt_lagTc_iff hℓ (by linarith) hs (shallowK_pos _)]
  have h := agreementLength_ge (shallowK_pos false) hS
  have : (3433 : ℝ) < (6 * shallowK false / 19) ^ (5 : ℕ) := by norm_num [shallowK]
  linarith

/-- **Universal threshold, paved.** The same with paved shallow flow and 10,901 ft
(`(6 · 20.3282 / 19)^5 ≈ 10901.4`). -/
theorem shallowTt_paved_lt_lagTcCN {ℓ CN s : ℝ} (hℓ : 0 < ℓ) (hℓmax : ℓ ≤ 10901)
    (h0 : 0 < CN) (h100 : CN ≤ 100) (hs : 0 < s) :
    shallowTt true ℓ s < lagTcCN ℓ CN (100 * s) := by
  have hS := NRCS.S_nonneg h0 h100
  rw [shallowTt_eq_manningType, lagTcCN, Tt_lt_lagTc_iff hℓ (by linarith) hs (shallowK_pos _)]
  have h := agreementLength_ge (shallowK_pos true) hS
  have : (10901 : ℝ) < (6 * shallowK true / 19) ^ (5 : ℕ) := by norm_num [shallowK]
  linarith

/-- **Channels too.** A channel reach with fixed `n` and `R` is Manning-type with
`K = 1.49 R^(2/3) / n`, so the slope-free comparison applies to it as well. -/
theorem channelTt_eq_manningType (n R s ℓ : ℝ) :
    channelTt n R s ℓ = Tt ℓ ((1.49 * R ^ ((2 : ℝ) / 3) / n) * √s) := by
  unfold channelTt manningV
  ring_nf

/-! ## Against pure sheet flow: length drops out -/

/-- **Length-free ratio.** Against sheet flow over the same length and slope, the ratio of the
lag-method `Tc` to the sheet flow time is `(S+1)^0.7 P₂^0.5 / (79.8 n^0.8 s^0.1)`,
independent of the flow length. -/
theorem lagTc_div_sheetTt {n ℓ P2 S s : ℝ} (hn : 0 < n) (hℓ : 0 < ℓ) (hP : 0 < P2)
    (hS : -1 < S) (hs : 0 < s) :
    lagTc ℓ S (100 * s) / sheetTt n ℓ P2 s =
      (S + 1) ^ (0.7 : ℝ) * P2 ^ (0.5 : ℝ) / (79.8 * n ^ (0.8 : ℝ) * s ^ (0.1 : ℝ)) := by
  rw [lagTc_slope_ftft hs.le]
  unfold sheetTt
  rw [Real.mul_rpow hn.le hℓ.le, Real.sqrt_eq_rpow]
  have hsplit : s ^ ((1 : ℝ) / 2) = s ^ (0.4 : ℝ) * s ^ (0.1 : ℝ) := by
    rw [← Real.rpow_add hs]; norm_num
  rw [hsplit]
  have : 0 < S + 1 := by linarith
  have : 0 < ℓ ^ (0.8 : ℝ) := by positivity
  have : 0 < n ^ (0.8 : ℝ) := by positivity
  have : 0 < P2 ^ (0.5 : ℝ) := by positivity
  have : 0 < s ^ (0.4 : ℝ) := by positivity
  have : 0 < s ^ (0.1 : ℝ) := by positivity
  field_simp
  ring

/-! ## The agreement curve number -/

/-- The retention at which the lag-method `Tc` equals a target `T`:
`S* = (1140 T Y^0.5 / ℓ^0.8)^(1/0.7) − 1`. -/
noncomputable def agreeS (ℓ Y T : ℝ) : ℝ :=
  (1140 * T * Y ^ (0.5 : ℝ) / ℓ ^ (0.8 : ℝ)) ^ (0.7 : ℝ)⁻¹ - 1

/-- **Unique agreement retention.** For `S > −1`, the lag-method `Tc` equals a target `T > 0`
exactly when `S = S*`. -/
theorem lagTc_eq_iff_agreeS {ℓ S Y T : ℝ} (hℓ : 0 < ℓ) (hS : -1 < S) (hY : 0 < Y) (hT : 0 < T) :
    lagTc ℓ S Y = T ↔ S = agreeS ℓ Y T := by
  have h1 : 0 < S + 1 := by linarith
  have hℓ8 : 0 < ℓ ^ (0.8 : ℝ) := by positivity
  have hY5 : 0 < Y ^ (0.5 : ℝ) := by positivity
  have hX : 0 < 1140 * T * Y ^ (0.5 : ℝ) / ℓ ^ (0.8 : ℝ) := by positivity
  rw [lagTc_eq, agreeS, div_eq_iff (by positivity)]
  have hiff : ℓ ^ (0.8 : ℝ) * (S + 1) ^ (0.7 : ℝ) = T * (1140 * Y ^ (0.5 : ℝ)) ↔
      (S + 1) ^ (0.7 : ℝ) = 1140 * T * Y ^ (0.5 : ℝ) / ℓ ^ (0.8 : ℝ) := by
    rw [eq_div_iff hℓ8.ne']
    constructor <;> intro h <;> linarith
  rw [hiff]
  constructor
  · intro h
    rw [← h, Real.rpow_rpow_inv h1.le (by norm_num)]
    ring
  · intro h
    rw [show S + 1 = (1140 * T * Y ^ (0.5 : ℝ) / ℓ ^ (0.8 : ℝ)) ^ (0.7 : ℝ)⁻¹ by linarith,
      Real.rpow_inv_rpow hX.le (by norm_num)]

/-- The **agreement curve number** for a target `T`: `CN* = 1000 / (S* + 10)`. -/
noncomputable def agreeCN (ℓ Y T : ℝ) : ℝ := 1000 / (agreeS ℓ Y T + 10)

/-- `S* ≥ 0` exactly when the target is at least the lag method's `CN = 100` value. -/
theorem agreeS_nonneg_iff {ℓ Y T : ℝ} (hℓ : 0 < ℓ) (hY : 0 < Y) (hT : 0 < T) :
    0 ≤ agreeS ℓ Y T ↔ lagTcCN ℓ 100 Y ≤ T := by
  have hℓ8 : 0 < ℓ ^ (0.8 : ℝ) := by positivity
  have hY5 : 0 < Y ^ (0.5 : ℝ) := by positivity
  have hX : 0 ≤ 1140 * T * Y ^ (0.5 : ℝ) / ℓ ^ (0.8 : ℝ) := by positivity
  rw [agreeS, lagTcCN_100, sub_nonneg, div_le_iff₀ (by positivity)]
  have hinv : (0 : ℝ) < (0.7 : ℝ)⁻¹ := by norm_num
  constructor
  · intro h
    have h' : (1 : ℝ) ≤ 1140 * T * Y ^ (0.5 : ℝ) / ℓ ^ (0.8 : ℝ) := by
      by_contra hc
      push Not at hc
      have : (1140 * T * Y ^ (0.5 : ℝ) / ℓ ^ (0.8 : ℝ)) ^ (0.7 : ℝ)⁻¹ < 1 :=
        Real.rpow_lt_one hX hc hinv
      linarith
    rw [le_div_iff₀ hℓ8] at h'
    linarith
  · intro h
    have h' : (1 : ℝ) ≤ 1140 * T * Y ^ (0.5 : ℝ) / ℓ ^ (0.8 : ℝ) := by
      rw [le_div_iff₀ hℓ8]; linarith
    exact Real.one_le_rpow h' hinv.le

/-- **Agreement CN theorem.** Suppose a segment-method time `T` is at least the lag method's
impervious value `ℓ^0.8/(1140 Y^0.5)`. Then `CN* = agreeCN ℓ Y T` is a valid curve number
(`0 < CN* ≤ 100`), the lag method reproduces `T` at `CN*`, and at no other valid curve number. -/
theorem agreeCN_spec {ℓ Y T : ℝ} (hℓ : 0 < ℓ) (hY : 0 < Y) (hT : 0 < T)
    (hfloor : lagTcCN ℓ 100 Y ≤ T) :
    0 < agreeCN ℓ Y T ∧ agreeCN ℓ Y T ≤ 100 ∧ lagTcCN ℓ (agreeCN ℓ Y T) Y = T ∧
      ∀ CN, 0 < CN → CN ≤ 100 → lagTcCN ℓ CN Y = T → CN = agreeCN ℓ Y T := by
  have hS0 : 0 ≤ agreeS ℓ Y T := (agreeS_nonneg_iff hℓ hY hT).mpr hfloor
  have hpos : 0 < agreeCN ℓ Y T := by unfold agreeCN; positivity
  have hSeq : NRCS.S (agreeCN ℓ Y T) = agreeS ℓ Y T := by
    unfold NRCS.S agreeCN
    field_simp
    ring
  refine ⟨hpos, ?_, ?_, ?_⟩
  · unfold agreeCN
    rw [div_le_iff₀ (by positivity)]
    linarith
  · unfold lagTcCN
    rw [lagTc_eq_iff_agreeS hℓ (by linarith) hY hT, hSeq]
  · intro CN h0 h100 hCN
    have hSn := NRCS.S_nonneg h0 h100
    have hS : NRCS.S CN = agreeS ℓ Y T :=
      (lagTc_eq_iff_agreeS hℓ (by linarith) hY hT).mp hCN
    rw [NRCS.CN_eq_of_S h0, hS]
    rfl

end Tc
