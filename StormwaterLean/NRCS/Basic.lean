/-
NRCS (SCS) Curve Number method — Steps 1–4 of the formalization plan.

Source: USDA-NRCS, Technical Release 55 (TR-55, 1986), Chapter 2, Eqs. 2-1 to 2-4;
        USDA-NRCS, National Engineering Handbook Part 630, Chapter 10.

Units convention (provisional, US customary as in TR-55):
  rainfall `P`, runoff `Q`, retention `S`, `Ia`, `F` are depths in inches.
  The constants 1000 and 10 in `S = 1000/CN - 10` only make sense in inches.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

namespace NRCS

/-! ## Step 1 — Curve Number → potential maximum retention `S` (TR-55 Eq. 2-4) -/

/-- Potential maximum retention after runoff begins, in inches: `S = 1000/CN - 10`. -/
noncomputable def S (CN : ℝ) : ℝ := 1000 / CN - 10

/-- For a valid curve number `0 < CN ≤ 100`, the retention is never negative. -/
theorem S_nonneg {CN : ℝ} (h0 : 0 < CN) (h100 : CN ≤ 100) : 0 ≤ S CN := by
  unfold S
  rw [sub_nonneg, le_div_iff₀ h0]
  linarith

/-- For `0 < CN < 100` the retention is strictly positive. -/
theorem S_pos {CN : ℝ} (h0 : 0 < CN) (h100 : CN < 100) : 0 < S CN := by
  unfold S
  rw [sub_pos, lt_div_iff₀ h0]
  linarith

/-- `S = 0` exactly when `CN = 100` (a fully impervious surface retains nothing). -/
theorem S_eq_zero_iff {CN : ℝ} (h0 : 0 < CN) : S CN = 0 ↔ CN = 100 := by
  unfold S
  constructor
  · intro h
    have h' : 1000 / CN = 10 := by linarith
    rw [div_eq_iff h0.ne'] at h'
    linarith
  · rintro rfl
    norm_num

/-- Higher curve number ⇒ strictly smaller retention (`S` is strictly decreasing). -/
theorem S_strictAnti {a b : ℝ} (ha : 0 < a) (hab : a < b) : S b < S a := by
  unfold S
  have : 1000 / b < 1000 / a := by gcongr
  linarith

/-- The curve number can be recovered from `S`: `CN = 1000 / (S + 10)`. -/
theorem CN_eq_of_S {CN : ℝ} (h0 : 0 < CN) : CN = 1000 / (S CN + 10) := by
  unfold S
  rw [sub_add_cancel]
  field_simp

/-! ## Step 2 — Initial abstraction `Ia = λ S` (TR-55 Eq. 2-2) -/

/-- Initial abstraction (interception, depression storage, early infiltration), inches.
`lam` is the initial abstraction ratio λ (0.20 in standard TR-55, 0.05 in updated studies). -/
def Ia (lam S : ℝ) : ℝ := lam * S

/-- The initial abstraction is never negative when `λ ≥ 0` and `S ≥ 0`. -/
theorem Ia_nonneg {lam S : ℝ} (hl : 0 ≤ lam) (hS : 0 ≤ S) : 0 ≤ Ia lam S :=
  mul_nonneg hl hS

/-- For `0 ≤ λ ≤ 1`, the initial abstraction never exceeds the maximum retention. -/
theorem Ia_le_S {lam S : ℝ} (hl1 : lam ≤ 1) (hS : 0 ≤ S) : Ia lam S ≤ S := by
  unfold Ia
  nlinarith

/-- Effective (excess-producing) rainfall `Pe = P - Ia`. -/
def Pe (P lam S : ℝ) : ℝ := P - Ia lam S

/-- Runoff depth `Q` (TR-55 Eq. 2-3 with general λ):
`Q = (P - Ia)² / (P - Ia + S)` when `P > Ia`, and `Q = 0` otherwise. -/
noncomputable def Q (P lam S : ℝ) : ℝ :=
  if P ≤ Ia lam S then 0 else (Pe P lam S) ^ 2 / (Pe P lam S + S)

/-- No runoff until rainfall exceeds the initial abstraction. -/
theorem Q_eq_zero_of_le {P lam S : ℝ} (h : P ≤ Ia lam S) : Q P lam S = 0 := by
  simp [Q, h]

/-- Once rainfall exceeds the initial abstraction, runoff is strictly positive. -/
theorem Q_pos_of_gt {P lam S : ℝ} (hS : 0 ≤ S) (h : Ia lam S < P) : 0 < Q P lam S := by
  have hPe : 0 < Pe P lam S := by unfold Pe; linarith
  simp only [Q, not_le.mpr h, ↓reduceIte]
  positivity

/-- Runoff is never negative. -/
theorem Q_nonneg {P lam S : ℝ} (hS : 0 ≤ S) : 0 ≤ Q P lam S := by
  by_cases h : P ≤ Ia lam S
  · rw [Q_eq_zero_of_le h]
  · exact (Q_pos_of_gt hS (not_le.mp h)).le

/-! ## Step 3 — Water balance `P = Ia + F + Q` -/

/-- Actual retention after runoff begins, `F = Pe - Q` (continuity), inches. -/
noncomputable def F (P lam S : ℝ) : ℝ := Pe P lam S - Q P lam S

/-- Water balance: rainfall is split exactly into initial abstraction, retention and runoff. -/
theorem water_balance (P lam S : ℝ) : P = Ia lam S + F P lam S + Q P lam S := by
  unfold F Pe
  ring

/-- Closed form of the retention once runoff has begun: `F = Pe·S / (Pe + S)`. -/
theorem F_eq {P lam S : ℝ} (hS : 0 ≤ S) (h : Ia lam S < P) :
    F P lam S = Pe P lam S * S / (Pe P lam S + S) := by
  have hPe : 0 < Pe P lam S := by unfold Pe; linarith
  have hden : Pe P lam S + S ≠ 0 := by positivity
  simp only [F, Q, not_le.mpr h, ↓reduceIte]
  field_simp
  ring

/-- Retention never goes negative once runoff has begun. -/
theorem F_nonneg {P lam S : ℝ} (hS : 0 ≤ S) (h : Ia lam S < P) : 0 ≤ F P lam S := by
  have hPe : 0 < Pe P lam S := by unfold Pe; linarith
  rw [F_eq hS h]
  positivity

/-- Retention stays strictly below the potential maximum `S` (for `S > 0`). -/
theorem F_lt_S {P lam S : ℝ} (hS : 0 < S) (h : Ia lam S < P) : F P lam S < S := by
  have hPe : 0 < Pe P lam S := by unfold Pe; linarith
  rw [F_eq hS.le h, div_lt_iff₀ (by positivity)]
  nlinarith

/-- Runoff is strictly less than effective rainfall (for `S > 0`): some water is always retained. -/
theorem Q_lt_Pe {P lam S : ℝ} (hS : 0 < S) (h : Ia lam S < P) : Q P lam S < Pe P lam S := by
  have hPe : 0 < Pe P lam S := by unfold Pe; linarith
  have hF : 0 < F P lam S := by
    rw [F_eq hS.le h]
    positivity
  unfold F at hF
  linarith

/-- Runoff never exceeds rainfall (when λ, S ≥ 0). -/
theorem Q_le_P {P lam S : ℝ} (hl : 0 ≤ lam) (hS : 0 ≤ S) (hP : 0 ≤ P) : Q P lam S ≤ P := by
  by_cases h : P ≤ Ia lam S
  · rw [Q_eq_zero_of_le h]; exact hP
  · have hlt : Ia lam S < P := not_le.mp h
    have hF := F_nonneg hS hlt
    have hIa := Ia_nonneg hl hS
    have := water_balance P lam S
    linarith

/-! ## Step 4 — Derivation from the NRCS proportionality hypothesis

Mockus' hypothesis (NEH-630 Ch. 10): the ratio of actual to potential retention equals
the ratio of actual runoff to potential runoff,  `F / S = Q / Pe`,  with `F = Pe - Q`.
From this assumption alone, the runoff equation follows — and it is the *only* solution. -/

/-- **Derivation.** The proportionality hypothesis forces `Q = Pe² / (Pe + S)`. -/
theorem runoff_of_proportionality {Pe S Q : ℝ} (hS : 0 < S) (hPe : 0 < Pe)
    (hyp : (Pe - Q) / S = Q / Pe) : Q = Pe ^ 2 / (Pe + S) := by
  rw [div_eq_div_iff hS.ne' hPe.ne'] at hyp
  rw [eq_div_iff (by positivity)]
  linear_combination -hyp

/-- **Converse.** The runoff equation satisfies the proportionality hypothesis. -/
theorem proportionality_of_runoff {Pe S : ℝ} (hS : 0 < S) (hPe : 0 < Pe) :
    (Pe - Pe ^ 2 / (Pe + S)) / S = (Pe ^ 2 / (Pe + S)) / Pe := by
  have h1 : Pe + S ≠ 0 := by positivity
  field_simp
  ring

/-- The `Q` defined in Step 2 is exactly the one the hypothesis predicts. -/
theorem Q_satisfies_hypothesis {P lam S : ℝ} (hS : 0 < S) (h : Ia lam S < P) :
    F P lam S / S = Q P lam S / Pe P lam S := by
  have hPe : 0 < Pe P lam S := by unfold Pe; linarith
  simp only [F, Q, not_le.mpr h, ↓reduceIte]
  exact proportionality_of_runoff hS hPe

/-- Curve-number form: runoff depth from rainfall `P` and curve number `CN`. -/
noncomputable def runoff (P CN lam : ℝ) : ℝ := Q P lam (S CN)

end NRCS
