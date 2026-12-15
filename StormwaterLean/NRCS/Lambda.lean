/-
NRCS (SCS) Curve Number method — Step 7: the initial abstraction ratio λ, 0.20 versus 0.05.

Sources: USDA-NRCS, Technical Release 55 (TR-55, 1986), Chapter 2, Eqs. 2-1 to 2-4 (λ = 0.20);
         USDA-NRCS, National Engineering Handbook Part 630, Chapter 10 (Iₐ = λS);
         R. H. Hawkins, R. Jiang, D. E. Woodward, A. T. Hjelmfelt, J. A. Van Mullem and
         Q. D. Quan (2002), "Runoff curve number method: examination of the initial abstraction
         ratio", Proc. Second Federal Interagency Hydrologic Modeling Conference, Las Vegas;
         D. E. Woodward, R. H. Hawkins, R. Jiang, A. T. Hjelmfelt, J. A. Van Mullem and
         Q. D. Quan (2003), same title, ASCE World Water & Environmental Resources Congress.
         These recommend λ = 0.05 and the empirical conversion `S₀.₀₅ = 1.33 · S₀.₂₀ ^ 1.15`
         (S in inches).

Units convention: as in `StormwaterLean/NRCS/Basic.lean` (depths in inches). Sections 1–4 hold
in any consistent depth unit. Only the Hawkins fit (Section 5) and the curve-number corollaries
are inch-specific: the constants 1.33 and 1.15 were fitted in inches.

Contents:
* Section 1: a smaller λ (smaller Iₐ) never gives less runoff, for the same S;
* Section 2: for every storm there is exactly one λ = 0.05 retention that reproduces the
  λ = 0.20 runoff (the *equivalent* retention);
* Section 3: that equivalent retention always lies strictly between `(8/7)·S₀.₂₀` and `4·S₀.₂₀`
  (general form: between `(1+λ₂)/(1+λ₁)·S` and `(λ₂/λ₁)·S`);
* Section 4: for any *fixed* converted retention `S'`, the λ = 0.05 runoff either exceeds the
  λ = 0.20 runoff in every storm, falls short of it in every storm, or crosses it exactly once
  (more runoff in small storms, less in large storms);
* Section 5: Hawkins' fit `1.33·S^1.15` lies inside the band for 0.4 ≤ S ≤ 1000 in
  (1 ≤ CN ≤ 96), so it crosses exactly once there, and below the band for S ≤ 0.35 in
  (CN ≥ 97), where it predicts more runoff than λ = 0.20 for every storm.
-/
import StormwaterLean.NRCS.TimeSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field

namespace NRCS

open Filter Topology Set

/-! ## 1. A smaller initial abstraction ratio gives more runoff -/

/-- A larger ratio λ gives a larger initial abstraction `Iₐ = λS` (for `S ≥ 0`). -/
theorem Ia_mono_lam {lam₁ lam₂ S : ℝ} (hS : 0 ≤ S) (hl : lam₁ ≤ lam₂) :
    Ia lam₁ S ≤ Ia lam₂ S := by
  unfold Ia
  exact mul_le_mul_of_nonneg_right hl hS

/-- **A smaller λ never gives less runoff**: for the same retention `S ≥ 0` and the same storm,
`λ₁ ≤ λ₂` implies `Q(P, λ₂, S) ≤ Q(P, λ₁, S)`. In particular λ = 0.05 gives at least as much
runoff as λ = 0.20 when S is not adjusted. -/
theorem Q_anti_lam {P lam₁ lam₂ S : ℝ} (hS : 0 ≤ S) (hl : lam₁ ≤ lam₂) :
    Q P lam₂ S ≤ Q P lam₁ S := by
  rw [Q_eq_max, Q_eq_max]
  apply sq_div_add_mono hS (le_max_right _ _)
  exact max_le_max (by linarith [Ia_mono_lam hS hl]) le_rfl

/-- Strict version: once runoff has begun under the smaller ratio (`P > λ₁S`), and `S > 0`,
`λ₁ < λ₂` gives strictly less runoff under `λ₂`. -/
theorem Q_strictAnti_lam {P lam₁ lam₂ S : ℝ} (hS : 0 < S) (hl : lam₁ < lam₂)
    (h1 : Ia lam₁ S < P) : Q P lam₂ S < Q P lam₁ S := by
  by_cases h2 : P ≤ Ia lam₂ S
  · rw [Q_eq_zero_of_le h2]
    exact Q_pos_of_gt hS.le h1
  · have h2' := not_le.mp h2
    have hIa : Ia lam₁ S < Ia lam₂ S := by unfold Ia; exact mul_lt_mul_of_pos_right hl hS
    rw [Q_eq_of_gt h1, Q_eq_of_gt h2']
    exact sq_div_add_strictMono hS.le (Pe_pos h2').le (by unfold Pe; linarith)

/-- **λ = 0.05 versus λ = 0.20 with the same S**: the updated ratio never gives less runoff. -/
theorem Q_020_le_Q_005 {P S : ℝ} (hS : 0 ≤ S) : Q P 0.20 S ≤ Q P 0.05 S :=
  Q_anti_lam hS (by norm_num)

/-! ## 2. The equivalent retention for one storm -/

/-- If there is runoff, rainfall has exceeded the initial abstraction. -/
theorem Ia_lt_of_Q_pos {P lam S : ℝ} (h : 0 < Q P lam S) : Ia lam S < P := by
  by_contra h'
  rw [Q_eq_zero_of_le (not_lt.mp h')] at h
  exact lt_irrefl 0 h

/-- With no retention (`S = 0`), all rain runs off: `Q(P, λ, 0) = P` for `P ≥ 0`. -/
theorem Q_S_zero {P : ℝ} (lam : ℝ) (hP : 0 ≤ P) : Q P lam 0 = P := by
  rw [Q_eq_max]
  simp only [Ia, mul_zero, sub_zero, add_zero, max_eq_left hP]
  rcases hP.eq_or_lt with h | h
  · rw [← h]; simp
  · field_simp

/-- For a storm with `P > 0`, runoff varies continuously with the retention `S ≥ 0`. -/
theorem Q_continuousOn_S {P : ℝ} (lam : ℝ) (hP : 0 < P) :
    ContinuousOn (fun S => Q P lam S) (Ici 0) := by
  have hfun : (fun S => Q P lam S) =
      fun S => max (P - lam * S) 0 ^ 2 / (max (P - lam * S) 0 + S) := by
    funext S; rw [Q_eq_max]; rfl
  have hx : Continuous fun S : ℝ => max (P - lam * S) 0 :=
    (continuous_const.sub (continuous_const.mul continuous_id)).max continuous_const
  have hden : ∀ S ∈ Ici (0 : ℝ), max (P - lam * S) 0 + S ≠ 0 := by
    intro S hS
    rw [mem_Ici] at hS
    rcases hS.eq_or_lt with h | h
    · rw [← h, mul_zero, sub_zero, add_zero, max_eq_left hP.le]; exact hP.ne'
    · exact (add_pos_of_nonneg_of_pos (le_max_right _ _) h).ne'
  have hnum : ContinuousOn (fun S : ℝ => max (P - lam * S) 0 ^ 2) (Ici 0) :=
    (hx.pow 2).continuousOn
  have hd : ContinuousOn (fun S : ℝ => max (P - lam * S) 0 + S) (Ici 0) :=
    (hx.add continuous_id).continuousOn
  rw [hfun]
  exact hnum.div hd hden

/-- A large enough retention brings runoff down to any target `q > 0`: with `S = P²/q`, `Q ≤ q`
(for `λ ≥ 0` and `P ≥ 0`). -/
theorem Q_le_of_S_large {P lam q : ℝ} (hl : 0 ≤ lam) (hP : 0 ≤ P) (hq : 0 < q) :
    Q P lam (P ^ 2 / q) ≤ q := by
  have hM : 0 ≤ P ^ 2 / q := by positivity
  refine (Q_anti_lam hM hl).trans ?_
  rw [Q_eq_max]
  simp only [Ia, zero_mul, sub_zero, max_eq_left hP]
  rcases hP.eq_or_lt with h | h
  · rw [← h]; simp [hq.le]
  · have hM' : 0 < P ^ 2 / q := by positivity
    calc P ^ 2 / (P + P ^ 2 / q) ≤ P ^ 2 / (P ^ 2 / q) :=
          div_le_div_of_nonneg_left (sq_nonneg P) hM' (by linarith)
      _ = q := by field_simp

/-- **Exactly one retention gives a target runoff.** For a storm `P` and a runoff depth
`0 < q ≤ P`, there is exactly one retention `S ≥ 0` with `Q(P, λ, S) = q` (for `λ ≥ 0`). -/
theorem S_exists_unique_of_Q {P lam q : ℝ} (hl : 0 ≤ lam) (hq : 0 < q) (hqP : q ≤ P) :
    ∃! S, 0 ≤ S ∧ Q P lam S = q := by
  have hP : 0 < P := hq.trans_le hqP
  have hM : 0 ≤ P ^ 2 / q := by positivity
  obtain ⟨S, ⟨hS0, -⟩, hSq⟩ :=
    intermediate_value_Icc' hM ((Q_continuousOn_S lam hP).mono Icc_subset_Ici_self)
      ⟨Q_le_of_S_large hl hP.le hq, by rw [Q_S_zero lam hP.le]; exact hqP⟩
  refine ⟨S, ⟨hS0, hSq⟩, fun T ⟨hT0, hTq⟩ => ?_⟩
  rcases lt_trichotomy T S with h | h | h
  · have := Q_strictAnti_S hl hT0 h (Ia_lt_of_Q_pos (hTq ▸ hq))
    simp only at hSq; linarith
  · exact h
  · have := Q_strictAnti_S hl hS0 h (Ia_lt_of_Q_pos (hSq ▸ hq))
    simp only at hSq; linarith

/-- **The equivalent retention exists and is unique.** For a storm that produces runoff under
`(λ₂, S₂)` (`P > λ₂S₂`), there is exactly one retention `S₁ ≥ 0` that gives the same runoff under
`λ₁` (for `λ₁, λ₂, S₂ ≥ 0`). -/
theorem S_conversion_exists_unique {P lam₁ lam₂ S₂ : ℝ} (hl₁ : 0 ≤ lam₁) (hl₂ : 0 ≤ lam₂)
    (hS₂ : 0 ≤ S₂) (h : Ia lam₂ S₂ < P) :
    ∃! S₁, 0 ≤ S₁ ∧ Q P lam₁ S₁ = Q P lam₂ S₂ :=
  S_exists_unique_of_Q hl₁ (Q_pos_of_gt hS₂ h)
    (Q_le_P hl₂ hS₂ ((Ia_nonneg hl₂ hS₂).trans h.le))

/-- **λ = 0.20 to λ = 0.05**: for any storm with runoff under λ = 0.20, exactly one retention
`S₀.₀₅` reproduces that runoff with λ = 0.05. -/
theorem S_conversion_exists_unique_005 {P S₂₀ : ℝ} (hS : 0 ≤ S₂₀) (h : Ia 0.20 S₂₀ < P) :
    ∃! S₀₅, 0 ≤ S₀₅ ∧ Q P 0.05 S₀₅ = Q P 0.20 S₂₀ :=
  S_conversion_exists_unique (by norm_num) (by norm_num) hS h

/-! ## 3. Where the equivalent retention can lie -/

/-- Algebra behind the lower bound:
`(x + dS)²(x + S) − x²(x + (1 + 2d)S) = dS²((2 + d)x + dS)`. -/
theorem lower_identity (x S d : ℝ) :
    (x + d * S) ^ 2 * (x + S) - x ^ 2 * ((x + d * S) + (1 + d) * S) =
      d * S ^ 2 * ((2 + d) * x + d * S) := by
  ring

/-- The runoff curve, raised: `x²/(x + S) < (x + dS)²/((x + dS) + (1 + d)S)` for `x ≥ 0`,
`S, d > 0`. -/
theorem lower_core {x S d : ℝ} (hx : 0 ≤ x) (hS : 0 < S) (hd : 0 < d) :
    x ^ 2 / (x + S) < (x + d * S) ^ 2 / ((x + d * S) + (1 + d) * S) := by
  have h1 : 0 < x + S := by linarith
  have h2 : 0 < (x + d * S) + (1 + d) * S := by positivity
  rw [div_lt_div_iff₀ h1 h2]
  have := lower_identity x S d
  have : 0 < d * S ^ 2 * ((2 + d) * x + d * S) := by positivity
  linarith

/-- **Lower edge of the band.** With `0 ≤ λ₁ < λ₂` and `S > 0`, the retention
`(1 + λ₂)/(1 + λ₁) · S` under λ₁ gives strictly *more* runoff than `S` under λ₂, in every storm
from `P = λ₂S` on. -/
theorem Q_lt_at_lower {P lam₁ lam₂ S : ℝ} (hl₁ : 0 ≤ lam₁) (hl : lam₁ < lam₂) (hS : 0 < S)
    (h : Ia lam₂ S ≤ P) :
    Q P lam₂ S < Q P lam₁ ((1 + lam₂) / (1 + lam₁) * S) := by
  set d := (lam₂ - lam₁) / (1 + lam₁) with hd_def
  have h1l : 0 < 1 + lam₁ := by linarith
  have hd : 0 < d := div_pos (by linarith) h1l
  have hc : (1 + lam₂) / (1 + lam₁) * S = (1 + d) * S := by
    rw [hd_def]; field_simp; ring
  have hx : 0 ≤ P - Ia lam₂ S := by linarith
  have hPe : Pe P lam₁ ((1 + d) * S) = (P - Ia lam₂ S) + d * S := by
    unfold Pe Ia; rw [hd_def]; field_simp; ring
  have h1 : Ia lam₁ ((1 + d) * S) < P := by
    have : 0 < Pe P lam₁ ((1 + d) * S) := by rw [hPe]; positivity
    unfold Pe at this; linarith
  rw [hc, Q_eq_of_ge h, Q_eq_of_gt h1, hPe]
  exact lower_core hx hS hd

/-- **Upper edge of the band.** With `0 < λ₁ < λ₂` and `S > 0`, the retention `(λ₂/λ₁) · S`
under λ₁ has the same initial abstraction as `S` under λ₂, and gives strictly *less* runoff
once runoff has begun (`P > λ₂S`). -/
theorem Q_gt_at_upper {P lam₁ lam₂ S : ℝ} (hl₁ : 0 < lam₁) (hl : lam₁ < lam₂) (hS : 0 < S)
    (h : Ia lam₂ S < P) :
    Q P lam₁ (lam₂ / lam₁ * S) < Q P lam₂ S := by
  have hIa : Ia lam₁ (lam₂ / lam₁ * S) = Ia lam₂ S := by
    unfold Ia; field_simp
  have h1 : Ia lam₁ (lam₂ / lam₁ * S) < P := hIa ▸ h
  have hk : S < lam₂ / lam₁ * S := by
    have : 1 < lam₂ / lam₁ := (one_lt_div hl₁).mpr hl
    nlinarith
  rw [Q_eq_of_gt h1, Q_eq_of_gt h]
  unfold Pe; rw [hIa]
  exact sq_div_add_strictAnti_S hS.le (by linarith) hk

/-- **The equivalent retention lies in a fixed band.** If `S₁ ≥ 0` under λ₁ gives the same runoff
as `S₂ > 0` under λ₂ for a storm with runoff (`P > λ₂S₂`), and `0 < λ₁ < λ₂`, then
`(1 + λ₂)/(1 + λ₁) · S₂ < S₁ < (λ₂/λ₁) · S₂`, whatever the storm. -/
theorem S_conversion_bounds {P lam₁ lam₂ S₁ S₂ : ℝ} (hl₁ : 0 < lam₁) (hl : lam₁ < lam₂)
    (hS₂ : 0 < S₂) (h : Ia lam₂ S₂ < P) (hS₁ : 0 ≤ S₁)
    (heq : Q P lam₁ S₁ = Q P lam₂ S₂) :
    (1 + lam₂) / (1 + lam₁) * S₂ < S₁ ∧ S₁ < lam₂ / lam₁ * S₂ := by
  constructor
  · by_contra hc
    have hle := Q_anti_S (P := P) hl₁.le hS₁ (not_lt.mp hc)
    have := Q_lt_at_lower hl₁.le hl hS₂ h.le
    linarith
  · by_contra hc
    have hk : 0 ≤ lam₂ / lam₁ * S₂ := by
      have : 0 < lam₂ := hl₁.trans hl
      positivity
    have hle := Q_anti_S (P := P) hl₁.le hk (not_lt.mp hc)
    have := Q_gt_at_upper hl₁ hl hS₂ h
    linarith

/-- **λ = 0.20 to λ = 0.05: the band.** For every storm with runoff, the exact equivalent
retention satisfies `(8/7)·S₀.₂₀ < S₀.₀₅ < 4·S₀.₂₀`. -/
theorem S_conversion_bounds_005 {P S₂₀ S₀₅ : ℝ} (hS : 0 < S₂₀) (h : Ia 0.20 S₂₀ < P)
    (hS₀₅ : 0 ≤ S₀₅) (heq : Q P 0.05 S₀₅ = Q P 0.20 S₂₀) :
    8 / 7 * S₂₀ < S₀₅ ∧ S₀₅ < 4 * S₂₀ := by
  have := S_conversion_bounds (by norm_num : (0 : ℝ) < 0.05) (by norm_num) hS h hS₀₅ heq
  norm_num at this ⊢
  exact this

/-! ## 4. A fixed converted retention: over, under, or exactly one crossing

Fix `S > 0` under λ₂ and a converted retention `S' ≥ 0` under λ₁, and write `x = P − λ₂S` for
the λ₂ effective rainfall, `e = λ₂S − λ₁S'` for the difference in initial abstractions and
`A = (1 + λ₂)S − (1 + λ₁)S'` for the difference in total losses `Iₐ + S`. -/

/-- The polynomial whose sign decides which λ gives more runoff:
`g(x) = A x² + e(e + 2S) x + e² S`. -/
def crossPoly (A e S x : ℝ) : ℝ := A * x ^ 2 + e * (e + 2 * S) * x + e ^ 2 * S

/-- Algebra behind the comparison:
`(x + e)²(x + S) − x²(x + e + S') = g(x)` with `A = e + S − S'`. -/
theorem cross_identity (x e S S' : ℝ) :
    (x + e) ^ 2 * (x + S) - x ^ 2 * (x + e + S') = crossPoly (e + S - S') e S x := by
  unfold crossPoly; ring

/-- **The runoff difference in closed form.** For `S > 0`, `S' ≥ 0`, `λ₁S' < λ₂S` and a storm at
or above the λ₂ threshold:
`Q(P, λ₁, S') − Q(P, λ₂, S) = g(x) / ((x + e + S')(x + S))`. -/
theorem Q_diff_eq {P lam₁ lam₂ S S' : ℝ} (hS : 0 < S) (hS' : 0 ≤ S')
    (he : Ia lam₁ S' < Ia lam₂ S) (h : Ia lam₂ S ≤ P) :
    Q P lam₁ S' - Q P lam₂ S =
      crossPoly ((1 + lam₂) * S - (1 + lam₁) * S') (lam₂ * S - lam₁ * S') S (P - lam₂ * S) /
        (((P - lam₂ * S) + (lam₂ * S - lam₁ * S') + S') * ((P - lam₂ * S) + S)) := by
  have h1 : Ia lam₁ S' < P := he.trans_le h
  unfold Ia at he h h1
  have hx : 0 ≤ P - lam₂ * S := by linarith
  have hd1 : 0 < (P - lam₂ * S) + (lam₂ * S - lam₁ * S') + S' := by linarith
  have hd2 : 0 < (P - lam₂ * S) + S := by linarith
  rw [Q_eq_of_gt (by unfold Ia; exact h1), Q_eq_of_ge (by unfold Ia; exact h)]
  have hA : (1 + lam₂) * S - (1 + lam₁) * S' = (lam₂ * S - lam₁ * S') + S - S' := by ring
  rw [hA, ← cross_identity]
  unfold Pe Ia
  have e1 : P - lam₁ * S' = (P - lam₂ * S) + (lam₂ * S - lam₁ * S') := by ring
  rw [e1]
  field_simp

/-- If total losses under λ₁ are no larger (`A ≥ 0`) and `e > 0`, the polynomial is positive for
every `x ≥ 0`. -/
theorem crossPoly_pos {A e S x : ℝ} (hA : 0 ≤ A) (he : 0 < e) (hS : 0 < S) (hx : 0 ≤ x) :
    0 < crossPoly A e S x := by
  unfold crossPoly
  have : 0 < e ^ 2 * S := by positivity
  have : 0 ≤ e * (e + 2 * S) * x := by positivity
  have : 0 ≤ A * x ^ 2 := by positivity
  linarith

/-- A quadratic `A x² + B x + C` with `A < 0` and `B, C > 0` has a positive root,
`x₀ = (B + √(B² − 4AC)) / (−2A)`. -/
theorem quadratic_pos_root {A B C : ℝ} (hA : A < 0) (hB : 0 < B) (hC : 0 < C) :
    ∃ x₀, 0 < x₀ ∧ A * x₀ ^ 2 + B * x₀ + C = 0 := by
  have hD : 0 ≤ B ^ 2 - 4 * A * C := by nlinarith
  have hs : Real.sqrt (B ^ 2 - 4 * A * C) ^ 2 = B ^ 2 - 4 * A * C := Real.sq_sqrt hD
  have hs0 : 0 ≤ Real.sqrt (B ^ 2 - 4 * A * C) := Real.sqrt_nonneg _
  refine ⟨(B + Real.sqrt (B ^ 2 - 4 * A * C)) / (-2 * A), div_pos (by linarith) (by linarith), ?_⟩
  have hA' : A ≠ 0 := hA.ne
  have key : A * ((B + Real.sqrt (B ^ 2 - 4 * A * C)) / (-2 * A)) ^ 2 +
      B * ((B + Real.sqrt (B ^ 2 - 4 * A * C)) / (-2 * A)) + C =
      (Real.sqrt (B ^ 2 - 4 * A * C) ^ 2 - (B ^ 2 - 4 * A * C)) / (4 * A) := by
    field_simp
    ring
  rw [key, hs, sub_self, zero_div]

/-- If `A < 0` and `e, S > 0`, the polynomial has a positive root. -/
theorem crossPoly_root {A e S : ℝ} (hA : A < 0) (he : 0 < e) (hS : 0 < S) :
    ∃ x₀, 0 < x₀ ∧ crossPoly A e S x₀ = 0 :=
  quadratic_pos_root hA (by positivity) (by positivity)

/-- Once there is a positive root `x₀`, the polynomial is positive before it and negative after it
(on `x ≥ 0`, for `A < 0` and `e, S > 0`). -/
theorem crossPoly_sign {A e S x₀ x : ℝ} (hA : A < 0) (he : 0 < e) (hS : 0 < S) (hx₀ : 0 < x₀)
    (hroot : crossPoly A e S x₀ = 0) (hx : 0 ≤ x) :
    (x < x₀ → 0 < crossPoly A e S x) ∧ (x₀ < x → crossPoly A e S x < 0) := by
  -- `g(x) = (x − x₀)(A(x + x₀) + B)` and `x₀(A x₀ + B) = −C < 0`.
  have hfac : crossPoly A e S x = (x - x₀) * (A * (x + x₀) + e * (e + 2 * S)) := by
    unfold crossPoly at hroot ⊢; linear_combination hroot
  have hC : 0 < e ^ 2 * S := by positivity
  have hneg : A * (x + x₀) + e * (e + 2 * S) < 0 := by
    have h1 : x₀ * (A * x₀ + e * (e + 2 * S)) = -(e ^ 2 * S) := by
      unfold crossPoly at hroot; linear_combination hroot
    have h2 : A * x₀ + e * (e + 2 * S) < 0 := by
      by_contra hc
      have : 0 ≤ x₀ * (A * x₀ + e * (e + 2 * S)) := mul_nonneg hx₀.le (not_lt.mp hc)
      linarith
    nlinarith
  rw [hfac]
  exact ⟨fun h => mul_pos_of_neg_of_neg (by linarith) hneg,
    fun h => mul_neg_of_pos_of_neg (by linarith) hneg⟩

/-- **Always more runoff.** If the converted retention has total losses no larger than the
original (`(1 + λ₁)S' ≤ (1 + λ₂)S`) and a smaller initial abstraction (`λ₁S' < λ₂S`), then
λ₁ with `S'` gives strictly more runoff than λ₂ with `S` in every storm from `P = λ₂S` on. -/
theorem conversion_overpredicts {P lam₁ lam₂ S S' : ℝ} (hS : 0 < S) (hS' : 0 ≤ S')
    (hA : (1 + lam₁) * S' ≤ (1 + lam₂) * S) (he : Ia lam₁ S' < Ia lam₂ S)
    (h : Ia lam₂ S ≤ P) : Q P lam₂ S < Q P lam₁ S' := by
  have hd := Q_diff_eq hS hS' he h
  unfold Ia at he h
  have hpos : 0 < crossPoly ((1 + lam₂) * S - (1 + lam₁) * S') (lam₂ * S - lam₁ * S') S
      (P - lam₂ * S) :=
    crossPoly_pos (by linarith) (by linarith) hS (by linarith)
  have hden : 0 < ((P - lam₂ * S) + (lam₂ * S - lam₁ * S') + S') * ((P - lam₂ * S) + S) := by
    apply mul_pos <;> linarith
  have := div_pos hpos hden
  linarith

/-- **Always less runoff.** If the converted retention's initial abstraction is at least the
original one (`λ₂S ≤ λ₁S'`, with `0 < λ₁ < λ₂`), then λ₁ with `S'` gives strictly less runoff
than λ₂ with `S` in every storm that produces runoff under λ₂. -/
theorem conversion_underpredicts {P lam₁ lam₂ S S' : ℝ} (hl₁ : 0 < lam₁) (hl : lam₁ < lam₂)
    (hS : 0 < S) (he : Ia lam₂ S ≤ Ia lam₁ S') (h : Ia lam₂ S < P) :
    Q P lam₁ S' < Q P lam₂ S := by
  have hk : lam₂ / lam₁ * S ≤ S' := by
    unfold Ia at he
    rw [div_mul_eq_mul_div, div_le_iff₀ hl₁]; linarith
  have hk0 : 0 ≤ lam₂ / lam₁ * S := by
    have : 0 < lam₂ := hl₁.trans hl
    positivity
  exact (Q_anti_S hl₁.le hk0 hk).trans_lt (Q_gt_at_upper hl₁ hl hS h)

/-- **Exactly one crossover storm.** If the converted retention has larger total losses
(`(1 + λ₂)S < (1 + λ₁)S'`) but a smaller initial abstraction (`λ₁S' < λ₂S`), there is a storm
depth `P₀ > λ₂S` such that λ₁ with `S'` gives more runoff than λ₂ with `S` for every storm
`λ₂S ≤ P < P₀`, the same runoff at `P₀`, and less runoff for every `P > P₀`. -/
theorem single_crossover {lam₁ lam₂ S S' : ℝ} (hS : 0 < S) (hS' : 0 ≤ S')
    (hA : (1 + lam₂) * S < (1 + lam₁) * S') (he : Ia lam₁ S' < Ia lam₂ S) :
    ∃ P₀, Ia lam₂ S < P₀ ∧
      (∀ P, Ia lam₂ S ≤ P → P < P₀ → Q P lam₂ S < Q P lam₁ S') ∧
      Q P₀ lam₁ S' = Q P₀ lam₂ S ∧
      (∀ P, P₀ < P → Q P lam₁ S' < Q P lam₂ S) := by
  have he' : 0 < lam₂ * S - lam₁ * S' := by unfold Ia at he; linarith
  have hA' : (1 + lam₂) * S - (1 + lam₁) * S' < 0 := by linarith
  obtain ⟨x₀, hx₀, hroot⟩ := crossPoly_root hA' he' hS
  have hden : ∀ P, Ia lam₂ S ≤ P →
      0 < ((P - lam₂ * S) + (lam₂ * S - lam₁ * S') + S') * ((P - lam₂ * S) + S) := by
    intro P hP; unfold Ia at hP; apply mul_pos <;> linarith
  refine ⟨lam₂ * S + x₀, by unfold Ia; linarith, fun P hP hlt => ?_, ?_, fun P hlt => ?_⟩
  · have hd := Q_diff_eq hS hS' he hP
    have hsgn := (crossPoly_sign hA' he' hS hx₀ hroot
      (by unfold Ia at hP; linarith : 0 ≤ P - lam₂ * S)).1 (by linarith)
    have := div_pos hsgn (hden P hP)
    linarith
  · have hP : Ia lam₂ S ≤ lam₂ * S + x₀ := by unfold Ia; linarith
    have hd := Q_diff_eq hS hS' he hP
    have : lam₂ * S + x₀ - lam₂ * S = x₀ := by ring
    rw [this, hroot, zero_div] at hd
    linarith
  · have hP : Ia lam₂ S ≤ P := by unfold Ia; linarith
    have hd := Q_diff_eq hS hS' he hP
    have hsgn := (crossPoly_sign hA' he' hS hx₀ hroot
      (by linarith : 0 ≤ P - lam₂ * S)).2 (by linarith)
    have := div_neg_of_neg_of_pos hsgn (hden P hP)
    linarith

/-- **The large-storm runoff difference.** As `P → ∞`, `Q(P, λ₁, S') − Q(P, λ₂, S)` tends to the
difference in total losses `(1 + λ₂)S − (1 + λ₁)S'` (for `S, S' ≥ 0`). -/
theorem Q_diff_tendsto {lam₁ lam₂ S S' : ℝ} (hS : 0 ≤ S) (hS' : 0 ≤ S') :
    Tendsto (fun P => Q P lam₁ S' - Q P lam₂ S) atTop
      (𝓝 ((1 + lam₂) * S - (1 + lam₁) * S')) := by
  have h := ((Q_asymptote (lam := lam₁) hS').sub (Q_asymptote (lam := lam₂) hS)).add
    (tendsto_const_nhds (x := (1 + lam₂) * S - (1 + lam₁) * S'))
  simp only [sub_zero, zero_add] at h
  refine h.congr fun P => ?_
  unfold Ia; ring

/-! ## 5. Hawkins' empirical conversion `S₀.₀₅ = 1.33 · S₀.₂₀ ^ 1.15` -/

/-- Hawkins et al. (2002) / Woodward et al. (2003) conversion from λ = 0.20 retention to
λ = 0.05 retention, S in inches: `S₀.₀₅ = 1.33 · S₀.₂₀ ^ 1.15`. -/
noncomputable def hawkinsS (S : ℝ) : ℝ := 1.33 * S ^ (1.15 : ℝ)

/-- Splitting the power: `1.33 · S^1.15 = 1.33 · S · S^0.15` for `S > 0`. -/
theorem hawkinsS_eq {S : ℝ} (hS : 0 < S) : hawkinsS S = 1.33 * S * S ^ (0.15 : ℝ) := by
  unfold hawkinsS
  rw [show (1.15 : ℝ) = 1 + 0.15 by norm_num, Real.rpow_add hS, Real.rpow_one]
  ring

/-- `a ^ 0.15` raised to the 20th power is `a³` (for `a ≥ 0`). -/
theorem rpow_015_pow_20 {a : ℝ} (ha : 0 ≤ a) : (a ^ (0.15 : ℝ)) ^ (20 : ℕ) = a ^ (3 : ℕ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, ← Real.rpow_natCast]
  norm_num

/-- For `0 ≤ S ≤ 0.35`: `S^0.15 < 800/931`, because `0.35³ < (800/931)²⁰`. -/
theorem rpow_015_lt_of_le {S : ℝ} (h0 : 0 ≤ S) (h : S ≤ 0.35) : S ^ (0.15 : ℝ) < 800 / 931 := by
  have hmono : S ^ (0.15 : ℝ) ≤ (0.35 : ℝ) ^ (0.15 : ℝ) := Real.rpow_le_rpow h0 h (by norm_num)
  refine hmono.trans_lt (lt_of_pow_lt_pow_left₀ 20 (by norm_num) ?_)
  rw [rpow_015_pow_20 (by norm_num)]
  norm_num

/-- For `S ≥ 0.4`: `800/931 < S^0.15`, because `(800/931)²⁰ < 0.4³`. -/
theorem rpow_015_gt_of_ge {S : ℝ} (h : 0.4 ≤ S) : 800 / 931 < S ^ (0.15 : ℝ) := by
  have hmono : (0.4 : ℝ) ^ (0.15 : ℝ) ≤ S ^ (0.15 : ℝ) := Real.rpow_le_rpow (by norm_num) h (by norm_num)
  refine lt_of_lt_of_le (lt_of_pow_lt_pow_left₀ 20 (Real.rpow_nonneg (by norm_num) _) ?_) hmono
  rw [rpow_015_pow_20 (by norm_num)]
  norm_num

/-- For `0 ≤ S ≤ 1000`: `S^0.15 < 3`, because `1000³ < 3²⁰`. -/
theorem rpow_015_lt_three {S : ℝ} (h0 : 0 ≤ S) (h : S ≤ 1000) : S ^ (0.15 : ℝ) < 3 := by
  have hmono : S ^ (0.15 : ℝ) ≤ (1000 : ℝ) ^ (0.15 : ℝ) := Real.rpow_le_rpow h0 h (by norm_num)
  refine hmono.trans_lt (lt_of_pow_lt_pow_left₀ 20 (by norm_num) ?_)
  rw [rpow_015_pow_20 (by norm_num)]
  norm_num

/-- **Hawkins' fit is below the band for small S.** For `0 < S ≤ 0.35` in:
`1.33 · S^1.15 < (8/7) · S`. -/
theorem hawkins_below_band {S : ℝ} (hS : 0 < S) (h : S ≤ 0.35) : hawkinsS S < 8 / 7 * S := by
  rw [hawkinsS_eq hS]
  have := rpow_015_lt_of_le hS.le h
  have h133 : (0 : ℝ) < 1.33 * S := by positivity
  calc 1.33 * S * S ^ (0.15 : ℝ) < 1.33 * S * (800 / 931) := mul_lt_mul_of_pos_left this h133
    _ = 8 / 7 * S := by ring

/-- **Hawkins' fit is inside the band for ordinary S.** For `0.4 ≤ S ≤ 1000` in:
`(8/7) · S < 1.33 · S^1.15 < 4 · S`. -/
theorem hawkins_in_band {S : ℝ} (h1 : 0.4 ≤ S) (h2 : S ≤ 1000) :
    8 / 7 * S < hawkinsS S ∧ hawkinsS S < 4 * S := by
  have hS : 0 < S := lt_of_lt_of_le (by norm_num) h1
  rw [hawkinsS_eq hS]
  have h133 : (0 : ℝ) < 1.33 * S := by positivity
  constructor
  · calc 8 / 7 * S = 1.33 * S * (800 / 931) := by ring
      _ < 1.33 * S * S ^ (0.15 : ℝ) := mul_lt_mul_of_pos_left (rpow_015_gt_of_ge h1) h133
  · calc 1.33 * S * S ^ (0.15 : ℝ) < 1.33 * S * 3 :=
          mul_lt_mul_of_pos_left (rpow_015_lt_three hS.le h2) h133
      _ < 4 * S := by linarith

/-- Hawkins' converted retention is non-negative. -/
theorem hawkinsS_nonneg {S : ℝ} (hS : 0 ≤ S) : 0 ≤ hawkinsS S := by
  unfold hawkinsS; positivity

/-- **For very low-retention watersheds, Hawkins' conversion always predicts more runoff.** For
`0 < S ≤ 0.35` in, λ = 0.05 with `1.33·S^1.15` gives strictly more runoff than λ = 0.20 with `S`,
in every storm from `P = 0.2·S` on. -/
theorem hawkins_overpredicts {P S : ℝ} (hS : 0 < S) (h : S ≤ 0.35) (hP : Ia 0.20 S ≤ P) :
    Q P 0.20 S < Q P 0.05 (hawkinsS S) := by
  have hb := hawkins_below_band hS h
  refine conversion_overpredicts hS (hawkinsS_nonneg hS.le) ?_ ?_ hP
  · nlinarith
  · unfold Ia; nlinarith

/-- **For ordinary watersheds, Hawkins' conversion crosses exactly once.** For `0.4 ≤ S ≤ 1000`
in, there is a storm depth `P₀ > 0.2·S` such that λ = 0.05 with `1.33·S^1.15` gives more runoff
than λ = 0.20 with `S` in smaller storms (from `P = 0.2·S`), the same runoff at `P₀`, and less
runoff in every larger storm. -/
theorem hawkins_single_crossover {S : ℝ} (h1 : 0.4 ≤ S) (h2 : S ≤ 1000) :
    ∃ P₀, Ia 0.20 S < P₀ ∧
      (∀ P, Ia 0.20 S ≤ P → P < P₀ → Q P 0.20 S < Q P 0.05 (hawkinsS S)) ∧
      Q P₀ 0.05 (hawkinsS S) = Q P₀ 0.20 S ∧
      (∀ P, P₀ < P → Q P 0.05 (hawkinsS S) < Q P 0.20 S) := by
  have hS : 0 < S := lt_of_lt_of_le (by norm_num) h1
  obtain ⟨hlo, hhi⟩ := hawkins_in_band h1 h2
  refine single_crossover hS (hawkinsS_nonneg hS.le) ?_ ?_
  · nlinarith
  · unfold Ia; nlinarith

/-- **Hawkins' large-storm runoff error.** As `P → ∞`, the λ = 0.05 runoff with `1.33·S^1.15`
minus the λ = 0.20 runoff with `S` tends to `1.2·S − 1.05·(1.33·S^1.15)`. -/
theorem hawkins_large_storm_error {S : ℝ} (hS : 0 ≤ S) :
    Tendsto (fun P => Q P 0.05 (hawkinsS S) - Q P 0.20 S) atTop
      (𝓝 (1.2 * S - 1.05 * hawkinsS S)) := by
  have := Q_diff_tendsto (lam₁ := 0.05) (lam₂ := 0.20) hS (hawkinsS_nonneg hS)
  norm_num at this ⊢
  exact this

/-! ### The same results stated with curve numbers -/

/-- `CN ≥ 97` gives `S ≤ 0.35` in (`S(97) ≈ 0.309`). -/
theorem S_le_of_CN_ge_97 {CN : ℝ} (h : 97 ≤ CN) : S CN ≤ 0.35 := by
  unfold S
  have : 1000 / CN ≤ 1000 / 97 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h
  have : (1000 : ℝ) / 97 ≤ 10.35 := by norm_num
  linarith

/-- `1 ≤ CN ≤ 96` gives `0.4 ≤ S ≤ 1000` in (`S(96) ≈ 0.417`, `S(1) = 990`). -/
theorem S_mem_of_CN {CN : ℝ} (h1 : 1 ≤ CN) (h2 : CN ≤ 96) : 0.4 ≤ S CN ∧ S CN ≤ 1000 := by
  have h0 : 0 < CN := by linarith
  unfold S
  constructor
  · have : 1000 / 96 ≤ 1000 / CN := div_le_div_of_nonneg_left (by norm_num) h0 h2
    have : (10.4 : ℝ) ≤ 1000 / 96 := by norm_num
    linarith
  · have : 1000 / CN ≤ 1000 / 1 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
    linarith

/-- **Curve-number form: CN ≥ 97.** For `97 ≤ CN < 100`, Hawkins' conversion predicts more runoff
than λ = 0.20 in every storm from `P = 0.2·S` on. -/
theorem hawkins_overpredicts_CN {P CN : ℝ} (h1 : 97 ≤ CN) (h2 : CN < 100)
    (hP : Ia 0.20 (S CN) ≤ P) : runoff P CN 0.20 < Q P 0.05 (hawkinsS (S CN)) :=
  hawkins_overpredicts (S_pos (by linarith) h2) (S_le_of_CN_ge_97 h1) hP

/-- **Curve-number form: 1 ≤ CN ≤ 96.** Hawkins' conversion crosses the λ = 0.20 runoff
exactly once: more runoff in smaller storms, less in larger storms. -/
theorem hawkins_single_crossover_CN {CN : ℝ} (h1 : 1 ≤ CN) (h2 : CN ≤ 96) :
    ∃ P₀, Ia 0.20 (S CN) < P₀ ∧
      (∀ P, Ia 0.20 (S CN) ≤ P → P < P₀ → runoff P CN 0.20 < Q P 0.05 (hawkinsS (S CN))) ∧
      Q P₀ 0.05 (hawkinsS (S CN)) = runoff P₀ CN 0.20 ∧
      (∀ P, P₀ < P → Q P 0.05 (hawkinsS (S CN)) < runoff P CN 0.20) :=
  hawkins_single_crossover (S_mem_of_CN h1 h2).1 (S_mem_of_CN h1 h2).2

end NRCS
