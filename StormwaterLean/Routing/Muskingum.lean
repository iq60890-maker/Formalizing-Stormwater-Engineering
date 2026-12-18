/-
Routing — Step 3: the Muskingum method, with the linear reservoir and pure translation as its
two limits.

Source: USDA-NRCS, National Engineering Handbook Part 630, Chapter 17, Flood Routing
        (210-VI-NEH, Amend. 69, April 2014):
  §630.1701, p. 17-2: translation (shape kept, "the upper limit of flood routing … no
             attenuation") and storage ("maximum attenuation", the lower limit) as the two
             limiting behaviours of a reach.
  §630.1703(b), pp. 17-26 to 17-27:
  eq. 17-5   (I₁ + I₂)/2 Δt − (O₁ + O₂)/2 Δt = S₂ − S₁
  eq. 17-6   S = K [X I + (1 − X) O];  "When X equals zero … S is KO (reservoir routing
             assumption)"; "The value of X is between 0.0 and 0.5"
  eq. 17-7   O₂ = C₁ I₁ + C₂ I₂ + C₃ O₁
  eqs. 17-8 to 17-11
             C₁ = (Δt/K + 2X)/C₀,  C₂ = (Δt/K − 2X)/C₀,  C₃ = (2(1 − X) − Δt/K)/C₀,
             C₀ = Δt/K + 2(1 − X);  "the sum of C₁, C₂, and C₃ equal to 1.0".

Main results: eq. 17-7 is the unique outflow satisfying eqs. 17-5 and 17-6 (derived, not
assumed); the coefficients sum to 1; each coefficient's sign condition, and all three are
non-negative exactly when `2|X| ≤ Δt/K ≤ 2(1 − X)`; the routing is linear in the inflow
(superposition); with non-negative coefficients outflow stays non-negative and never exceeds the
inflow peak; the routing conserves volume with storage `K[XI + (1 − X)O]`; `X = 0` is the linear
reservoir, identical to the storage-indication step of Step 1 with `S = K O`; `X = 1/2` with
`Δt = K` is pure translation by one interval (`O₂ = I₁`, no attenuation).

Units: any consistent units (K and Δt in the same time unit).
-/
import StormwaterLean.Routing.LevelPool

namespace Routing

open Finset

/-! ## Storage and coefficients -/

/-- **Muskingum storage** (NEH eq. 17-6): `S = K (X I + (1 − X) O)`. -/
def muskStorage (K X I O : ℝ) : ℝ := K * (X * I + (1 - X) * O)

/-- `C₀ = Δt/K + 2(1 − X)` (NEH eq. 17-11). -/
noncomputable def mC0 (Δt K X : ℝ) : ℝ := Δt / K + 2 * (1 - X)

/-- `C₁ = (Δt/K + 2X)/C₀`, the weight of the inflow at the start of the interval (eq. 17-8). -/
noncomputable def mC1 (Δt K X : ℝ) : ℝ := (Δt / K + 2 * X) / mC0 Δt K X

/-- `C₂ = (Δt/K − 2X)/C₀`, the weight of the inflow at the end of the interval (eq. 17-9). -/
noncomputable def mC2 (Δt K X : ℝ) : ℝ := (Δt / K - 2 * X) / mC0 Δt K X

/-- `C₃ = (2(1 − X) − Δt/K)/C₀`, the weight of the outflow at the start (eq. 17-10). -/
noncomputable def mC3 (Δt K X : ℝ) : ℝ := (2 * (1 - X) - Δt / K) / mC0 Δt K X

/-- `C₀ > 0` whenever `Δt, K > 0` and `X ≤ 1` (in particular for the handbook's `0 ≤ X ≤ 0.5`). -/
theorem mC0_pos {Δt K X : ℝ} (hΔt : 0 < Δt) (hK : 0 < K) (hX : X ≤ 1) : 0 < mC0 Δt K X := by
  unfold mC0; have := div_pos hΔt hK; linarith

/-- **The coefficients sum to 1** (NEH p. 17-27). -/
theorem mC_sum {Δt K X : ℝ} (h0 : mC0 Δt K X ≠ 0) :
    mC1 Δt K X + mC2 Δt K X + mC3 Δt K X = 1 := by
  unfold mC1 mC2 mC3
  rw [← add_div, ← add_div, div_eq_one_iff_eq h0]
  unfold mC0; ring

/-- **Eq. 17-7 derived**: for `Δt, K > 0` and `C₀ ≠ 0`, continuity (eq. 17-5) with Muskingum
storage (eq. 17-6) holds exactly when `O₂ = C₁ I₁ + C₂ I₂ + C₃ O₁`. So the routing equation is
not an extra assumption, and its outflow is the only one consistent with both equations. -/
theorem musk_step_iff {Δt K X I₁ I₂ O₁ O₂ : ℝ} (hK : 0 < K) (h0 : mC0 Δt K X ≠ 0) :
    Continuity Δt I₁ I₂ O₁ O₂ (muskStorage K X I₁ O₁) (muskStorage K X I₂ O₂) ↔
      O₂ = mC1 Δt K X * I₁ + mC2 Δt K X * I₂ + mC3 Δt K X * O₁ := by
  have hK' : K ≠ 0 := hK.ne'
  obtain ⟨r, rfl⟩ : ∃ r, Δt = K * r := ⟨Δt / K, by field_simp⟩
  have hr : K * r / K = r := mul_div_cancel_left₀ r hK'
  have hc : mC1 (K * r) K X * I₁ + mC2 (K * r) K X * I₂ + mC3 (K * r) K X * O₁ =
      ((r + 2 * X) * I₁ + (r - 2 * X) * I₂ + (2 * (1 - X) - r) * O₁) / (r + 2 * (1 - X)) := by
    unfold mC1 mC2 mC3 mC0; rw [hr]; ring
  have h0' : r + 2 * (1 - X) ≠ 0 := by unfold mC0 at h0; rwa [hr] at h0
  rw [hc, eq_div_iff h0']
  unfold Continuity muskStorage
  have hK2 : K / 2 ≠ 0 := by positivity
  constructor
  · intro h
    have h' : K / 2 * ((r + 2 * X) * I₁ + (r - 2 * X) * I₂ + (2 * (1 - X) - r) * O₁ -
        O₂ * (r + 2 * (1 - X))) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h' | h'
    · exact absurd h' hK2
    · linarith
  · intro h
    linear_combination (-(K / 2)) * h

/-! ## Signs of the coefficients -/

/-- `C₁ ≥ 0` exactly when `−2X ≤ Δt/K` (always true for `X ≥ 0`). -/
theorem mC1_nonneg_iff {Δt K X : ℝ} (h0 : 0 < mC0 Δt K X) :
    0 ≤ mC1 Δt K X ↔ -2 * X ≤ Δt / K := by
  unfold mC1; rw [div_nonneg_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · linarith
    · linarith
  · intro h; left; exact ⟨by linarith, h0.le⟩

/-- `C₂ ≥ 0` exactly when `2X ≤ Δt/K`. -/
theorem mC2_nonneg_iff {Δt K X : ℝ} (h0 : 0 < mC0 Δt K X) :
    0 ≤ mC2 Δt K X ↔ 2 * X ≤ Δt / K := by
  unfold mC2; rw [div_nonneg_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · linarith
    · linarith
  · intro h; left; exact ⟨by linarith, h0.le⟩

/-- `C₃ ≥ 0` exactly when `Δt/K ≤ 2(1 − X)`. -/
theorem mC3_nonneg_iff {Δt K X : ℝ} (h0 : 0 < mC0 Δt K X) :
    0 ≤ mC3 Δt K X ↔ Δt / K ≤ 2 * (1 - X) := by
  unfold mC3; rw [div_nonneg_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · linarith
    · linarith
  · intro h; left; exact ⟨by linarith, h0.le⟩

/-- **All three coefficients are non-negative exactly when `2|X| ≤ Δt/K ≤ 2(1 − X)`.** -/
theorem mC_nonneg_iff {Δt K X : ℝ} (h0 : 0 < mC0 Δt K X) :
    (0 ≤ mC1 Δt K X ∧ 0 ≤ mC2 Δt K X ∧ 0 ≤ mC3 Δt K X) ↔
      2 * |X| ≤ Δt / K ∧ Δt / K ≤ 2 * (1 - X) := by
  rw [mC1_nonneg_iff h0, mC2_nonneg_iff h0, mC3_nonneg_iff h0]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h3⟩
    rcases abs_cases X with ⟨hX, -⟩ | ⟨hX, -⟩ <;> rw [hX] <;> linarith
  · rintro ⟨h1, h3⟩
    have := neg_abs_le X; have := le_abs_self X
    exact ⟨by linarith, by linarith, h3⟩

/-! ## A Muskingum routing -/

/-- **Muskingum routing** of the inflow `I` from the initial outflow `O₀` with coefficients
`C₁, C₂, C₃` (NEH eq. 17-7 applied at every interval). -/
def muskRoute (C₁ C₂ C₃ O₀ : ℝ) (I : ℕ → ℝ) : ℕ → ℝ
  | 0 => O₀
  | n + 1 => C₁ * I n + C₂ * I (n + 1) + C₃ * muskRoute C₁ C₂ C₃ O₀ I n

/-- **Superposition**: routing `a I + b J` (from `a O₀ + b P₀`) gives `a` times the routing of
`I` plus `b` times the routing of `J`. -/
theorem muskRoute_linear (C₁ C₂ C₃ a b O₀ P₀ : ℝ) (I J : ℕ → ℝ) (n : ℕ) :
    muskRoute C₁ C₂ C₃ (a * O₀ + b * P₀) (fun k => a * I k + b * J k) n =
      a * muskRoute C₁ C₂ C₃ O₀ I n + b * muskRoute C₁ C₂ C₃ P₀ J n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [muskRoute, ih]; ring

/-- **No negative outflow**: with non-negative coefficients, inflow and initial outflow, every
routed outflow is non-negative. -/
theorem muskRoute_nonneg {C₁ C₂ C₃ O₀ : ℝ} {I : ℕ → ℝ} (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂)
    (h3 : 0 ≤ C₃) (hO : 0 ≤ O₀) (hI : ∀ n, 0 ≤ I n) (n : ℕ) :
    0 ≤ muskRoute C₁ C₂ C₃ O₀ I n := by
  induction n with
  | zero => exact hO
  | succ n ih =>
    simp only [muskRoute]
    have := mul_nonneg h1 (hI n); have := mul_nonneg h2 (hI (n + 1)); have := mul_nonneg h3 ih
    linarith

/-- **Peak attenuation**: with non-negative coefficients summing to 1, each outflow is a weighted
average of earlier values, so it never exceeds the inflow peak `M` (if `O₀ ≤ M`). -/
theorem muskRoute_le {C₁ C₂ C₃ O₀ M : ℝ} {I : ℕ → ℝ} (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂)
    (h3 : 0 ≤ C₃) (hs : C₁ + C₂ + C₃ = 1) (hO : O₀ ≤ M) (hI : ∀ n, I n ≤ M) (n : ℕ) :
    muskRoute C₁ C₂ C₃ O₀ I n ≤ M := by
  induction n with
  | zero => exact hO
  | succ n ih =>
    simp only [muskRoute]
    have := mul_le_mul_of_nonneg_left (hI n) h1
    have := mul_le_mul_of_nonneg_left (hI (n + 1)) h2
    have := mul_le_mul_of_nonneg_left ih h3
    have hM : C₁ * M + C₂ * M + C₃ * M = M := by rw [← add_mul, ← add_mul, hs, one_mul]
    linarith

/-- A Muskingum routing with the coefficients of eqs. 17-8 to 17-11 satisfies continuity at every
interval with storage `K (X Iₙ + (1 − X) Oₙ)`. -/
theorem muskRoute_continuity {Δt K X O₀ : ℝ} {I : ℕ → ℝ} (hK : 0 < K)
    (h0 : mC0 Δt K X ≠ 0) (n : ℕ) :
    let O := muskRoute (mC1 Δt K X) (mC2 Δt K X) (mC3 Δt K X) O₀ I
    Continuity Δt (I n) (I (n + 1)) (O n) (O (n + 1))
      (muskStorage K X (I n) (O n)) (muskStorage K X (I (n + 1)) (O (n + 1))) :=
  (musk_step_iff hK h0).2 rfl

/-- **Volume is conserved**: over `N` intervals the trapezoidal inflow volume minus outflow volume
equals the change in Muskingum storage. -/
theorem muskRoute_mass_balance {Δt K X O₀ : ℝ} {I : ℕ → ℝ} (hK : 0 < K)
    (h0 : mC0 Δt K X ≠ 0) (N : ℕ) :
    let O := muskRoute (mC1 Δt K X) (mC2 Δt K X) (mC3 Δt K X) O₀ I
    ∑ n ∈ range N, Δt / 2 * (I n + I (n + 1)) - ∑ n ∈ range N, Δt / 2 * (O n + O (n + 1)) =
      muskStorage K X (I N) (O N) - muskStorage K X (I 0) (O 0) :=
  mass_balance Δt I _ (fun n => muskStorage K X (I n) _) (muskRoute_continuity hK h0) N

/-! ## The two limits -/

/-- **Linear reservoir** (`X = 0`, NEH p. 17-27: "S is KO (reservoir routing assumption)"): the
Muskingum step is the storage-indication step of Step 1 with `S(O) = K O`. -/
theorem musk_X0_eq_indication {Δt K I₁ I₂ O₁ O₂ : ℝ} (hΔt : 0 < Δt) (hK : 0 < K) :
    O₂ = mC1 Δt K 0 * I₁ + mC2 Δt K 0 * I₂ + mC3 Δt K 0 * O₁ ↔
      indication (fun O => K * O) Δt O₂ = (I₁ + I₂) / 2 + carry (fun O => K * O) Δt O₁ := by
  have h0 : mC0 Δt K 0 ≠ 0 := (mC0_pos hΔt hK (by norm_num)).ne'
  rw [← musk_step_iff hK h0, ← continuity_iff_indication hΔt]
  unfold muskStorage
  simp

/-- Linear reservoir coefficients: with `X = 0`, `C₁ = C₂ = Δt/(Δt + 2K)` and
`C₃ = (2K − Δt)/(Δt + 2K)`. -/
theorem musk_X0_coeffs {Δt K : ℝ} (hΔt : 0 < Δt) (hK : 0 < K) :
    mC1 Δt K 0 = Δt / (Δt + 2 * K) ∧ mC2 Δt K 0 = Δt / (Δt + 2 * K) ∧
      mC3 Δt K 0 = (2 * K - Δt) / (Δt + 2 * K) := by
  have hK' : K ≠ 0 := hK.ne'
  have hs : Δt + 2 * K ≠ 0 := by linarith
  unfold mC1 mC2 mC3 mC0
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- For the linear reservoir the outflow-weight `C₃` is non-negative exactly when `Δt ≤ 2K`,
which is NEH's condition `Δt ≤ 2S/O` of Step 1 with `S = K O`. -/
theorem musk_X0_C3_nonneg_iff {Δt K : ℝ} (hΔt : 0 < Δt) (hK : 0 < K) :
    0 ≤ mC3 Δt K 0 ↔ Δt ≤ 2 * K := by
  rw [mC3_nonneg_iff (mC0_pos hΔt hK (by norm_num)), div_le_iff₀ hK]
  constructor <;> intro h <;> linarith

/-- **Pure translation** (`X = 1/2`, `Δt = K`): the coefficients are `C₁ = 1`, `C₂ = C₃ = 0`, so
`O₂ = I₁`: the hydrograph moves one interval downstream unchanged (NEH §630.1701, the
no-attenuation limit). -/
theorem musk_translation {K : ℝ} (hK : 0 < K) :
    mC1 K K (1 / 2) = 1 ∧ mC2 K K (1 / 2) = 0 ∧ mC3 K K (1 / 2) = 0 := by
  have hK' : K ≠ 0 := hK.ne'
  unfold mC1 mC2 mC3 mC0
  rw [div_self hK']
  norm_num

/-- Routing with the translation coefficients delays the inflow by exactly one interval. -/
theorem muskRoute_translation (O₀ : ℝ) (I : ℕ → ℝ) (n : ℕ) :
    muskRoute 1 0 0 O₀ I (n + 1) = I n := by
  simp [muskRoute]

end Routing
