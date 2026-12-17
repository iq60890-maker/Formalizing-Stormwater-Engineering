/-
Unit hydrograph — Step 3: the composite flood hydrograph by discrete convolution.

Source: USDA-NRCS, National Engineering Handbook Part 630, Chapter 16 (March 2007),
        section 630.1602 (p. 16-2: principles of invariance, superposition and proportionality),
        Example 16-1 Steps 7-10 (pp. 16-11 to 16-13: the "strip of paper" method), and
        Eq. 16-2 / Step 3 of Example 16-1 (volume = Σ ordinates × ΔD).

Set-up. Time is counted in steps of the unit duration `ΔD`. The rainfall excess (incremental
runoff) in step `k` is `p k` (inches); the unit hydrograph ordinate `j` steps after the start of
an excess is `u j` (ft³/s per inch). The flood hydrograph ordinate at step `n` is

  `q n = Σ_{k=0}^{n} p k · u (n − k)`,

which is exactly the "strip of paper" sum of NEH Example 16-1, Step 9 ("multiply each runoff
increment by the unit hydrograph discharge opposite the increment" and add).

What is proved:
* proportionality and superposition (linearity in the excess and in the unit hydrograph);
* invariance (delaying the excess delays the hydrograph, nothing else changes);
* a single 1-inch excess reproduces the unit hydrograph;
* non-negativity, a peak bound, monotonicity in the excess;
* the hydrograph ends `M + R − 1` steps after it starts;
* **volume conservation**: `Σ q = (Σ p) · (Σ u)`, so `ΔD · Σ q = 645.33 · A · (total runoff)`
  when the unit hydrograph holds 1 inch;
* the link to Module 1: with the NRCS runoff increments, the flood volume is the cumulative
  runoff depth times the unit hydrograph volume.
-/
import StormwaterLean.UnitHydrograph.Triangular
import StormwaterLean.NRCS.TimeSeries

namespace UH

open Finset

/-- The flood hydrograph ordinate at step `n`: `q n = Σ_{k ≤ n} p k · u (n − k)` (NEH 630
Example 16-1, Steps 8-9). -/
def conv (p u : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), p k * u (n - k)

/-- The same sum written over pairs `(i, j)` with `i + j = n`. -/
theorem conv_eq_antidiagonal (p u : ℕ → ℝ) (n : ℕ) :
    conv p u n = ∑ ij ∈ antidiagonal n, p ij.1 * u ij.2 := by
  rw [conv, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p i * u j)]

/-! ## Linearity: proportionality and superposition -/

/-- **Superposition (excess).** The hydrograph of two excess series added together is the sum
of their hydrographs. -/
theorem conv_add_left (p p' u : ℕ → ℝ) (n : ℕ) :
    conv (p + p') u n = conv p u n + conv p' u n := by
  simp only [conv, Pi.add_apply, add_mul, sum_add_distrib]

/-- **Proportionality.** Multiplying every excess by `c` multiplies every ordinate by `c`. -/
theorem conv_smul_left (c : ℝ) (p u : ℕ → ℝ) (n : ℕ) :
    conv (c • p) u n = c * conv p u n := by
  simp only [conv, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

/-- **Superposition (sub-areas).** Adding the unit hydrographs of two sub-areas (NEH 630
Figure 16-2, areas C1 and C2) and then convolving equals adding the two flood hydrographs. -/
theorem conv_add_right (p u u' : ℕ → ℝ) (n : ℕ) :
    conv p (u + u') n = conv p u n + conv p u' n := by
  simp only [conv, Pi.add_apply, mul_add, sum_add_distrib]

/-- Scaling the unit hydrograph (for example by area) scales the flood hydrograph. -/
theorem conv_smul_right (c : ℝ) (p u : ℕ → ℝ) (n : ℕ) :
    conv p (c • u) n = c * conv p u n := by
  simp only [conv, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun k _ => by ring

/-- **Symmetry.** Excess and unit hydrograph play interchangeable roles:
`Σ p k u (n−k) = Σ u k p (n−k)`. -/
theorem conv_comm (p u : ℕ → ℝ) (n : ℕ) : conv p u n = conv u p n := by
  rw [conv_eq_antidiagonal, conv_eq_antidiagonal,
    ← Finset.Nat.sum_antidiagonal_swap]
  refine sum_congr rfl fun ij _ => by simp [mul_comm]

/-! ## A single excess, and invariance in time -/

/-- A single excess of depth `d` in the first step, nothing afterwards. -/
def pulse (d : ℝ) (k : ℕ) : ℝ := if k = 0 then d else 0

/-- **The unit hydrograph is the response to one inch.** A single excess of `d` inches gives
`d` times the unit hydrograph; for `d = 1` it gives the unit hydrograph itself. -/
theorem conv_pulse (d : ℝ) (u : ℕ → ℝ) (n : ℕ) : conv (pulse d) u n = d * u n := by
  rw [conv, sum_range_succ', sum_eq_zero]
  · simp [pulse]
  · intro k _; simp [pulse]

/-- The excess series delayed by `m` steps. -/
def delay (m : ℕ) (p : ℕ → ℝ) (k : ℕ) : ℝ := if k < m then 0 else p (k - m)

/-- **Invariance.** Delaying the excess by `m` steps delays the flood hydrograph by `m` steps
and changes nothing else (NEH 630 p. 16-2, principle of invariance). -/
theorem conv_delay (m : ℕ) (p u : ℕ → ℝ) (n : ℕ) :
    conv (delay m p) u (n + m) = conv p u n := by
  rw [conv, show n + m + 1 = m + (n + 1) by omega, sum_range_add, sum_eq_zero, zero_add, conv]
  · refine sum_congr rfl fun k _ => ?_
    simp only [delay, show ¬ (m + k < m) by omega, if_false, show m + k - m = k by omega,
      show n + m - (m + k) = n - k by omega]
  · intro k hk
    simp only [mem_range] at hk
    simp [delay, hk]

/-- Before a delayed excess starts there is no flow. -/
theorem conv_delay_early {m n : ℕ} (p u : ℕ → ℝ) (h : n < m) : conv (delay m p) u n = 0 := by
  rw [conv]
  refine sum_eq_zero fun k hk => ?_
  simp only [mem_range] at hk
  simp [delay, show k < m by omega]

/-! ## Signs and bounds -/

/-- **No negative flow.** Non-negative excess and a non-negative unit hydrograph give a
non-negative flood hydrograph. -/
theorem conv_nonneg {p u : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hu : ∀ j, 0 ≤ u j) (n : ℕ) :
    0 ≤ conv p u n :=
  sum_nonneg fun k _ => mul_nonneg (hp k) (hu _)

/-- **More excess, more flow.** If every excess increment grows (and `u ≥ 0`), every ordinate
of the flood hydrograph grows or stays the same. -/
theorem conv_mono_left {p p' u : ℕ → ℝ} (h : ∀ k, p k ≤ p' k) (hu : ∀ j, 0 ≤ u j) (n : ℕ) :
    conv p u n ≤ conv p' u n :=
  sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h k) (hu _)

/-- **Peak bound.** If the unit hydrograph never exceeds `U` and the excess is non-negative,
then every flood ordinate is at most (excess so far) × `U`. -/
theorem conv_le_peak {p u : ℕ → ℝ} {U : ℝ} (hp : ∀ k, 0 ≤ p k) (hu : ∀ j, u j ≤ U) (n : ℕ) :
    conv p u n ≤ (∑ k ∈ range (n + 1), p k) * U := by
  rw [conv, sum_mul]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hu _) (hp k)

/-- **Peak bound, whole storm.** With all excess in the first `M` steps, every flood ordinate is
at most (total excess) × (peak of the unit hydrograph). -/
theorem conv_le_total_mul_peak {p u : ℕ → ℝ} {U : ℝ} {M : ℕ} (hp : ∀ k, 0 ≤ p k)
    (hM : ∀ k, M ≤ k → p k = 0) (hu : ∀ j, u j ≤ U) (hU : 0 ≤ U) (n : ℕ) :
    conv p u n ≤ (∑ k ∈ range M, p k) * U := by
  refine (conv_le_peak hp hu n).trans (mul_le_mul_of_nonneg_right ?_ hU)
  rcases le_total (n + 1) M with h | h
  · exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h) fun k _ _ => hp k
  · rw [← sum_range_add_sum_Ico _ h, sum_eq_zero (s := Ico M (n + 1)), add_zero]
    intro k hk; exact hM k (mem_Ico.1 hk).1

/-! ## Duration of the flood hydrograph -/

/-- **The hydrograph ends.** If the excess is zero from step `M` on and the unit hydrograph is
zero from step `R` on, the flood hydrograph is zero from step `M + R − 1` on. -/
theorem conv_eq_zero_of_ge {p u : ℕ → ℝ} {M R n : ℕ} (hM : ∀ k, M ≤ k → p k = 0)
    (hR : ∀ j, R ≤ j → u j = 0) (hn : M + R ≤ n + 1) : conv p u n = 0 := by
  refine sum_eq_zero fun k hk => ?_
  simp only [mem_range] at hk
  rcases le_or_lt M k with h | h
  · rw [hM k h, zero_mul]
  · rw [hR (n - k) (by omega), mul_zero]

/-! ## Volume conservation -/

/-- Summing the flood hydrograph over the first `N` steps: each excess `p i` meets the first
`N − i` unit hydrograph ordinates. -/
theorem sum_conv (p u : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range N, conv p u n = ∑ i ∈ range N, p i * ∑ j ∈ range (N - i), u j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, conv]
    have h1 : ∀ i ∈ range (N + 1), p i * ∑ j ∈ range (N + 1 - i), u j =
        (if i < N then p i * ∑ j ∈ range (N - i), u j else 0) + p i * u (N - i) := by
      intro i hi
      simp only [mem_range] at hi
      rcases Nat.lt_or_ge i N with h | h
      · rw [if_pos h, show N + 1 - i = N - i + 1 by omega, sum_range_succ, mul_add]
      · rw [if_neg (by omega), show i = N by omega, Nat.sub_self, show N + 1 - N = 1 by omega]
        simp
    rw [sum_congr rfl h1, sum_add_distrib, sum_range_succ (fun i =>
      if i < N then p i * ∑ j ∈ range (N - i), u j else 0)]
    simp only [lt_irrefl, if_false, add_zero]
    congr 1
    exact sum_congr rfl fun i hi => by simp [mem_range.1 hi]

/-- **Volume conservation.** If the excess lasts `M` steps and the unit hydrograph `R` steps,
then over any `N ≥ M + R − 1` steps the flood hydrograph adds up to
(total excess) × (sum of unit hydrograph ordinates). -/
theorem sum_conv_eq_mul {p u : ℕ → ℝ} {M R N : ℕ} (hM : ∀ k, M ≤ k → p k = 0)
    (hR : ∀ j, R ≤ j → u j = 0) (hN : M + R ≤ N + 1) :
    ∑ n ∈ range N, conv p u n = (∑ k ∈ range M, p k) * ∑ j ∈ range R, u j := by
  have hu : ∀ m, R ≤ m → ∑ j ∈ range m, u j = ∑ j ∈ range R, u j := by
    intro m hm
    rw [← sum_range_add_sum_Ico _ hm, sum_eq_zero (s := Ico R m), add_zero]
    intro j hj; exact hR j (mem_Ico.1 hj).1
  rw [sum_conv, sum_mul]
  rcases le_total M N with hMN | hMN
  · rw [← sum_range_add_sum_Ico _ hMN, sum_eq_zero (s := Ico M N), add_zero]
    · refine sum_congr rfl fun i hi => ?_
      rw [hu _ (by simp only [mem_range] at hi; omega)]
    · intro i hi; rw [hM i (mem_Ico.1 hi).1, zero_mul]
  · -- `M > N` can only happen when `R = 0` (then both sides vanish) or `M = N + 1, R = 0`
    have hR0 : R = 0 := by omega
    subst hR0
    simp only [range_zero, sum_empty, mul_zero, sum_const_zero]
    refine sum_eq_zero fun i hi => ?_
    rw [sum_eq_zero fun j _ => hR j (Nat.zero_le j), mul_zero]

/-- The volume of a hydrograph sampled every `ΔD` hours, in ft³/s·h: `ΔD · Σ ordinates`
(NEH 630 Example 16-1, Steps 3 and 10). -/
def volume (ΔD : ℝ) (q : ℕ → ℝ) (N : ℕ) : ℝ := ΔD * ∑ n ∈ range N, q n

/-- A unit hydrograph for area `A` (mi²) holds exactly 1 inch of runoff:
`ΔD · Σ u = 645.33 · A` (NEH 630 Example 16-1, Step 3). -/
def HoldsOneInch (ΔD A : ℝ) (u : ℕ → ℝ) (R : ℕ) : Prop := volume ΔD u R = convFactor * A

/-- **Volume in = volume out.** If the unit hydrograph holds 1 inch over `A` mi², the flood
hydrograph's volume is `645.33 · A · (total excess in inches)` ft³/s·h: every inch of
rainfall excess leaves the watershed, no more and no less. -/
theorem volume_conv {p u : ℕ → ℝ} {ΔD A : ℝ} {M R N : ℕ} (hM : ∀ k, M ≤ k → p k = 0)
    (hR : ∀ j, R ≤ j → u j = 0) (hN : M + R ≤ N + 1) (hu : HoldsOneInch ΔD A u R) :
    volume ΔD (conv p u) N = convFactor * A * ∑ k ∈ range M, p k := by
  unfold HoldsOneInch volume at *
  rw [sum_conv_eq_mul hM hR hN, ← hu]
  ring

/-! ## Link to Module 1: NRCS runoff increments as the excess -/

/-- The rainfall excess series of an `M`-step storm: Module 1's runoff increments
`ΔQₖ = Q(Pₖ₊₁) − Q(Pₖ)` for `k < M`, and zero afterwards. -/
noncomputable def excess (P : ℕ → ℝ) (lam S : ℝ) (M : ℕ) (k : ℕ) : ℝ :=
  if k < M then NRCS.incQ P lam S k else 0

/-- The excess series sums to the storm's runoff depth `Q(P_M)` when the storm starts dry
(`P₀ ≤ Ia`), by Module 1's `sum_incQ_eq_Q`. -/
theorem sum_excess {P : ℕ → ℝ} {lam S : ℝ} (h0 : P 0 ≤ NRCS.Ia lam S) (M : ℕ) :
    ∑ k ∈ range M, excess P lam S M k = NRCS.Q (P M) lam S := by
  rw [← NRCS.sum_incQ_eq_Q h0 M]
  exact sum_congr rfl fun k hk => by simp [excess, mem_range.1 hk]

/-- The excess is never negative for a rising mass curve (Module 1's `incQ_nonneg_of_monotone`). -/
theorem excess_nonneg {P : ℕ → ℝ} {lam S : ℝ} (hS : 0 ≤ S) (hP : Monotone P) (M k : ℕ) :
    0 ≤ excess P lam S M k := by
  unfold excess
  split_ifs
  · exact NRCS.incQ_nonneg_of_monotone hS hP k
  · exact le_refl 0

/-- **Flood volume = NRCS runoff depth × area.** For a storm that starts dry, the composite
flood hydrograph built from the NRCS runoff increments has volume
`645.33 · A · Q(P_M)` ft³/s·h, where `Q(P_M)` is Module 1's runoff from the total rainfall. -/
theorem volume_flood_eq_runoff {P : ℕ → ℝ} {lam S ΔD A : ℝ} {u : ℕ → ℝ} {M R N : ℕ}
    (h0 : P 0 ≤ NRCS.Ia lam S) (hR : ∀ j, R ≤ j → u j = 0) (hN : M + R ≤ N + 1)
    (hu : HoldsOneInch ΔD A u R) :
    volume ΔD (conv (excess P lam S M) u) N = convFactor * A * NRCS.Q (P M) lam S := by
  rw [volume_conv (M := M) (fun k hk => by simp [excess, not_lt.2 hk]) hR hN hu, sum_excess h0]

/-- The flood hydrograph from NRCS runoff increments is never negative, for a rising mass
curve and a non-negative unit hydrograph. -/
theorem flood_nonneg {P : ℕ → ℝ} {lam S : ℝ} {u : ℕ → ℝ} (hS : 0 ≤ S) (hP : Monotone P)
    (hu : ∀ j, 0 ≤ u j) (M n : ℕ) : 0 ≤ conv (excess P lam S M) u n :=
  conv_nonneg (excess_nonneg hS hP M) hu n

end UH
