/-
Chain (Stage B) — Step 5: what rounding can do to the chain, under the standard model of computer
arithmetic.

Author: Eswar Chandra Pudur Vrushailapathi.

Stage A (`Routing/FloatModel.lean`) bounded the rounding error of the pond solver. This file does
the same for the rest of the chain: the runoff equation, the step runoffs, the unit hydrograph,
the strip-of-paper sum (convolution) and the pond's known side when the inflow itself carries
rounding error. As in Stage A, Lean's `Float` is opaque, so nothing here is a theorem about
`Float`. The theorems are about real numbers that obey the **standard rounding model** (Higham,
*Accuracy and Stability of Numerical Algorithms*, 2nd ed., 2002, §2.2): each `+`, `−`, `×`, `÷`
returns the exact result times `(1 + δ)` with `|δ| ≤ u`; for double precision `u = 2⁻⁵³`. That
the hardware obeys the model (no overflow, no subnormal numbers) is an assumption, stated here.

Main results (real numbers under the model):

* **runoff never amplifies an error** (`rq_lip_x`, `rq_lip_S`): an error `e` in the rainfall
  excess `P − λS` or in the retention `S` changes the runoff `Q` by at most `e`;
* **the runoff equation computed with rounding** (`qOf_eval_err`) is within
  `e_t + e_S + 8u (P − λ̃S̃)` of the exact `Q`, including when rounding sends the comparison
  `P ≤ λS` the other way;
* retention `S = 1000/CN − 10` and time to peak `Tp = ΔD/2 + 0.6 Tc` with rounding
  (`sOf_eval_err`, `tpOf_eval_err`); a rounded product, difference and division of inexact
  numbers (`mul_eval_err`, `sub_eval_err`, `div_inexact_err`);
* **a unit hydrograph ordinate computed with rounding** (`uh_eval_err`): the error in `qp`, the
  error in the reading point `t/Tp` times the curve's steepest slope, and the interpolation error;
* **a rounded sum** of inexact terms (`rsum_err`) and so **a rounded flood-hydrograph ordinate**
  (`conv_eval_err`): `(1 + u)^{n+1} Σ eₖ + ((1 + u)^{n+1} − 1) Σ |pₖ uₙ₋ₖ|`;
* **the pond's known side with an inexact inflow** (`rhs_eval_err_in`), and **a Float route
  against an exact-fraction route** of the same inflow (`rounded_vs_exact_run`): the difference
  in `ψ` after `N` steps is at most the sum of both runs' step errors, and the outflow difference
  at most twice that.

`tests/ChainFloatCheck.lean` runs the whole chain on Float, decodes every Float result into the
exact fraction it stands for, runs the same chain in exact fractions on the same stored numbers,
and checks that every measured error lies inside the bound these theorems give (NEH Example 16-1,
Examples 17-1 and 17-2, and the end-to-end run).

Names: a computed (rounded) value carries a `t` or a prime (`St`, `It₁`, `φ'`); an error bound is
an `e` or `η`.
-/
import StormwaterLean.Chain.Route
import StormwaterLean.Routing.FloatModel

namespace Chain

namespace FloatModel

open Set Finset Routing Routing.Pond Routing.Solver Routing.FloatModel

/-! ## The runoff equation never amplifies an error -/

/-- The runoff equation as a function of the excess `x = P − λS` and the retention `S`:
`x²/(x + S)` for `x > 0`, else `0`. -/
noncomputable def rq (x S : ℝ) : ℝ := if x ≤ 0 then 0 else x ^ 2 / (x + S)

/-- The chain's runoff equation is `rq` of the excess. -/
theorem qOf_eq_rq (P lam S : ℝ) : qOf P lam S = rq (P - lam * S) S := by
  unfold qOf rq
  simp only [sub_nonpos]

theorem rq_nonneg {x S : ℝ} (hS : 0 ≤ S) : 0 ≤ rq x S := by
  unfold rq; split_ifs with h
  · exact le_rfl
  · push Not at h; positivity

/-- Runoff never exceeds the excess: `rq x S ≤ x` for `x > 0`. -/
theorem rq_le {x S : ℝ} (hx : 0 < x) (hS : 0 ≤ S) : rq x S ≤ x := by
  unfold rq; rw [ite_eq_right (not_le.2 hx), div_le_iff₀ (by linarith)]; nlinarith

/-- **An error in the excess is never amplified**: for `S > 0`,
`|rq x S − rq y S| ≤ |x − y|` (the runoff curve never rises faster than 1 in per inch). -/
theorem rq_lip_x {S : ℝ} (hS : 0 < S) (x y : ℝ) : |rq x S - rq y S| ≤ |x - y| := by
  have key : ∀ x y : ℝ, x ≤ 0 → 0 < y → |rq x S - rq y S| ≤ |x - y| := by
    intro x y hx hy
    have h1 : rq x S = 0 := by unfold rq; rw [ite_eq_left hx]
    rw [h1, zero_sub, abs_neg, abs_of_nonneg (rq_nonneg hS.le), abs_of_neg (by linarith)]
    linarith [rq_le hy hS.le]
  rcases le_or_gt x 0 with hx | hx <;> rcases le_or_gt y 0 with hy | hy
  · have h1 : rq x S = 0 := by unfold rq; rw [ite_eq_left hx]
    have h2 : rq y S = 0 := by unfold rq; rw [ite_eq_left hy]
    rw [h1, h2, sub_self, abs_zero]; exact abs_nonneg _
  · exact key x y hx hy
  · rw [abs_sub_comm, abs_sub_comm x]; exact key y x hy hx
  · unfold rq
    rw [ite_eq_right (not_le.2 hx), ite_eq_right (not_le.2 hy)]
    have hxS : 0 < x + S := by linarith
    have hyS : 0 < y + S := by linarith
    rw [div_sub_div _ _ hxS.ne' hyS.ne', abs_div, abs_of_pos (mul_pos hxS hyS),
      div_le_iff₀ (mul_pos hxS hyS),
      show x ^ 2 * (y + S) - (x + S) * y ^ 2 = (x - y) * (x * y + S * x + S * y) by ring,
      abs_mul, abs_of_pos (by positivity : 0 < x * y + S * x + S * y)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)

/-- **An error in the retention is never amplified**: for `S, S' > 0`,
`|rq x S − rq x S'| ≤ |S − S'|`. -/
theorem rq_lip_S {S S' : ℝ} (hS : 0 < S) (hS' : 0 < S') (x : ℝ) :
    |rq x S - rq x S'| ≤ |S - S'| := by
  unfold rq
  split_ifs with hx
  · rw [sub_self, abs_zero]; exact abs_nonneg _
  · push Not at hx
    have h1 : 0 < x + S := by linarith
    have h2 : 0 < x + S' := by linarith
    rw [div_sub_div _ _ h1.ne' h2.ne', abs_div, abs_of_pos (mul_pos h1 h2),
      div_le_iff₀ (mul_pos h1 h2),
      show x ^ 2 * (x + S') - (x + S) * x ^ 2 = x ^ 2 * (S' - S) by ring, abs_mul,
      abs_of_nonneg (sq_nonneg x), abs_sub_comm S' S, mul_comm (x ^ 2)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)

/-! ## Rounded arithmetic on inexact numbers -/

/-- **A rounded sum of two inexact numbers**. -/
theorem add_eval_err {u a b at' bt ea eb v : ℝ} (ha : |at' - a| ≤ ea) (hb : |bt - b| ≤ eb)
    (hv : Rounded u v (at' + bt)) : |v - (a + b)| ≤ (1 + u) * (ea + eb) + u * |a + b| := by
  refine round_err ?_ hv
  rw [show at' + bt - (a + b) = (at' - a) + (bt - b) by ring]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

/-- **A rounded difference of two inexact numbers** (a step runoff `ΔQ = Q₂ − Q₁`). -/
theorem sub_eval_err {u a b at' bt ea eb v : ℝ} (ha : |at' - a| ≤ ea) (hb : |bt - b| ≤ eb)
    (hv : Rounded u v (at' - bt)) : |v - (a - b)| ≤ (1 + u) * (ea + eb) + u * |a - b| := by
  refine round_err ?_ hv
  rw [show at' - bt - (a - b) = (at' - a) - (bt - b) by ring]
  exact (abs_sub _ _).trans (add_le_add ha hb)

/-- **A rounded product of two inexact numbers**:
`|fl(ã b̃) − ab| ≤ (1 + u)(e_a (|b| + e_b) + |a| e_b) + u |ab|`. -/
theorem mul_eval_err {u a b at' bt ea eb v : ℝ} (ha : |at' - a| ≤ ea) (hb : |bt - b| ≤ eb)
    (hv : Rounded u v (at' * bt)) :
    |v - a * b| ≤ (1 + u) * (ea * (|b| + eb) + |a| * eb) + u * |a * b| := by
  refine round_err ?_ hv
  rw [show at' * bt - a * b = (at' - a) * bt + a * (bt - b) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have hbt : |bt| ≤ |b| + eb := by
    have := abs_sub_abs_le_abs_sub bt b; linarith
  have hea : 0 ≤ ea := (abs_nonneg _).trans ha
  exact add_le_add (mul_le_mul ha hbt (abs_nonneg _) hea)
    (mul_le_mul_of_nonneg_left hb (abs_nonneg _))

/-- **A rounded division by an inexact positive number**: with `0 ≤ e_b < b`,
`|fl(ã / b̃) − a/b| ≤ (1 + u)(e_a + |a/b| e_b)/(b − e_b) + u |a/b|`. -/
theorem div_inexact_err {u a b at' bt ea eb v : ℝ} (hb0 : eb < b) (ha : |at' - a| ≤ ea)
    (hb : |bt - b| ≤ eb) (hv : Rounded u v (at' / bt)) :
    |v - a / b| ≤ (1 + u) * ((ea + |a / b| * eb) / (b - eb)) + u * |a / b| := by
  refine round_err ?_ hv
  have heb : 0 ≤ eb := (abs_nonneg _).trans hb
  have hbpos : 0 < b := by linarith
  have hbt : b - eb ≤ bt := by have := (abs_le.1 hb).1; linarith
  have hbtpos : 0 < bt := by linarith
  rw [show at' / bt - a / b = ((at' - a) - a / b * (bt - b)) / bt by field_simp; ring, abs_div,
    abs_of_pos hbtpos]
  have hnum : |(at' - a) - a / b * (bt - b)| ≤ ea + |a / b| * eb := by
    refine (abs_sub _ _).trans (add_le_add ha ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  calc |(at' - a) - a / b * (bt - b)| / bt ≤ (ea + |a / b| * eb) / bt :=
        div_le_div_of_nonneg_right hnum hbtpos.le
    _ ≤ (ea + |a / b| * eb) / (b - eb) :=
        div_le_div_of_nonneg_left (by have := (abs_nonneg _).trans ha; positivity)
          (by linarith) hbt

/-! ## Retention, runoff and time to peak with rounding -/

/-- **Retention computed with rounding**: if the curve number used is within `e_C < CN` of the
exact one (0 for a single land cover typed in), `ã = fl(1000/C̃)` and `S̃ = fl(ã − 10)`, then
`|S̃ − S| ≤ (1 + u)((1 + u)(1000/CN) e_C/(CN − e_C) + u · 1000/CN) + u |S|`. -/
theorem sOf_eval_err {u C Ct eC a s : ℝ} (hC : eC < C) (hCt : |Ct - C| ≤ eC)
    (ha : Rounded u a (1000 / Ct)) (hs : Rounded u s (a - 10)) :
    |s - sOf C| ≤ (1 + u) * ((1 + u) * (|1000 / C| * eC / (C - eC)) + u * |1000 / C|) +
      u * |sOf C| := by
  have h1 := div_inexact_err (a := 1000) (at' := 1000) (ea := 0) hC (by simp) hCt ha
  rw [zero_add] at h1
  have h2 := sub_eval_err (b := 10) (bt := 10) (eb := 0) h1 (by simp) hs
  simpa [sOf, mul_div_assoc] using h2

/-- **The runoff equation computed with rounding**: let `S̃ > 0` be the computed retention (within
`e_S` of `S > 0`) and `t̃` the computed `λS` (within `e_t`). The code returns `0` if `P ≤ t̃`, and
otherwise `fl(fl(d²)/fl(d + S̃))` with `d = fl(P − t̃)`. Either way, for `u ≤ 1/100`,
`|Q̃ − Q(P)| ≤ e_t + e_S + 8u |P − t̃|`. If rounding sends the comparison the other way, the exact
runoff is itself below `e_t`, so the jump between the two branches is no error at all beyond `e_t`.
-/
theorem qOf_eval_err {u P lam S St t eS et q : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 100) (hS : 0 < S)
    (hSt : 0 < St) (heS : |St - S| ≤ eS) (het : |t - lam * S| ≤ et)
    (hq : (P ≤ t ∧ q = 0) ∨ (t < P ∧ ∃ d n m, Rounded u d (P - t) ∧ Rounded u n (d * d) ∧
      Rounded u m (d + St) ∧ Rounded u q (n / m))) :
    |q - qOf P lam S| ≤ et + eS + 8 * u * |P - t| := by
  rw [qOf_eq_rq]
  have heS0 : 0 ≤ eS := (abs_nonneg _).trans heS
  have het0 : 0 ≤ et := (abs_nonneg _).trans het
  rcases hq with ⟨hPt, rfl⟩ | ⟨hPt, d, n, m, hd, hn, hm, hq⟩
  · -- the code returned 0
    rw [zero_sub, abs_neg, abs_of_nonneg (rq_nonneg hS.le)]
    have h0 := abs_nonneg (P - t)
    rcases le_or_gt (P - lam * S) 0 with hx | hx
    · have : rq (P - lam * S) S = 0 := by unfold rq; rw [ite_eq_left hx]
      rw [this]; positivity
    · have := rq_le hx hS.le
      have := (abs_le.1 het).2
      have : 0 ≤ 8 * u * |P - t| := by positivity
      linarith
  · -- the code computed the formula
    obtain ⟨δ, hδ, rfl⟩ := hd
    have hPt0 : 0 < P - t := sub_pos.2 hPt
    have hδ1 : 0 < 1 + δ := by have := neg_abs_le δ; linarith
    set D := (P - t) * (1 + δ) with hD
    have hDpos : 0 < D := mul_pos hPt0 hδ1
    have hDle : D ≤ (1 + u) * (P - t) := by
      rw [hD, mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self δ]) hPt0.le
    -- evaluation error of the formula at (D, S̃)
    obtain ⟨δn, hδn, rfl⟩ := hn
    obtain ⟨δm, hδm, rfl⟩ := hm
    obtain ⟨δq, hδq, rfl⟩ := hq
    have hK := five_factor hu hu1 hδn (abs_zero.trans_le hu) hδm (abs_zero.trans_le hu) hδq
    have hDS : 0 < D + St := by linarith
    have hrD : rq D St = D * D / (D + St) := by
      unfold rq; rw [ite_eq_right (not_le.2 hDpos), sq]
    have heval : |D * D * (1 + δn) / ((D + St) * (1 + δm)) * (1 + δq) - rq D St| ≤
        6 * u * D := by
      have hm1 : 0 < 1 + δm := by have := neg_abs_le δm; linarith
      rw [hrD, show D * D * (1 + δn) / ((D + St) * (1 + δm)) * (1 + δq) - D * D / (D + St) =
          D * D / (D + St) * ((1 + δn) * (1 + 0) * (1 + 0) * (1 + δq) / (1 + δm) - 1) by
            field_simp; ring, abs_mul, abs_of_nonneg (by positivity)]
      have hle : D * D / (D + St) ≤ D := by
        rw [div_le_iff₀ hDS]; nlinarith
      calc D * D / (D + St) * |(1 + δn) * (1 + 0) * (1 + 0) * (1 + δq) / (1 + δm) - 1|
          ≤ D * (6 * u) := mul_le_mul hle hK (abs_nonneg _) hDpos.le
        _ = 6 * u * D := by ring
    have hS1 := rq_lip_S hSt hS D
    have hx1 := rq_lip_x hS D (P - lam * S)
    have hDx : |D - (P - lam * S)| ≤ u * (P - t) + et := by
      rw [show D - (P - lam * S) = (P - t) * δ - (t - lam * S) by rw [hD]; ring]
      refine (abs_sub _ _).trans (add_le_add ?_ het)
      rw [abs_mul, abs_of_pos hPt0, mul_comm]
      exact mul_le_mul_of_nonneg_right hδ hPt0.le
    rw [abs_of_pos hPt0]
    have htri : |D * D * (1 + δn) / ((D + St) * (1 + δm)) * (1 + δq) - rq (P - lam * S) S| ≤
        |D * D * (1 + δn) / ((D + St) * (1 + δm)) * (1 + δq) - rq D St| +
          |rq D St - rq D S| + |rq D S - rq (P - lam * S) S| := by
      have := abs_sub_le (D * D * (1 + δn) / ((D + St) * (1 + δm)) * (1 + δq)) (rq D St)
        (rq (P - lam * S) S)
      have := abs_sub_le (rq D St) (rq D S) (rq (P - lam * S) S)
      linarith
    have h6 : 6 * u * D ≤ 6 * u * ((1 + u) * (P - t)) :=
      mul_le_mul_of_nonneg_left hDle (by positivity)
    have hu2 : u * u ≤ u / 100 := by nlinarith
    nlinarith

/-- **Time to peak computed with rounding**: `Tp = ΔD/2 + 3 Tc/5` computed as
`fl(fl(ΔD/2) + fl(fl(3 Tc)/5))` is within `4u · Tp` of the exact value (`ΔD, Tc ≥ 0`, `u ≤ 1/10`). -/
theorem tpOf_eval_err {u dD Tc a m b s : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 10) (hdD : 0 ≤ dD)
    (hTc : 0 ≤ Tc) (ha : Rounded u a (dD / 2)) (hm : Rounded u m (3 * Tc))
    (hb : Rounded u b (m / 5)) (hs : Rounded u s (a + b)) :
    |s - tpOf dD Tc| ≤ 4 * u * tpOf dD Tc := by
  have ea := ha.abs_sub_le
  have em := hm.abs_sub_le
  have eb := div_err (by norm_num : (0 : ℝ) < 5) em hb
  have es := add_eval_err ea eb hs
  unfold tpOf
  rw [abs_of_nonneg (by positivity : 0 ≤ dD / 2), abs_of_nonneg (by positivity : 0 ≤ 3 * Tc)]
    at es
  rw [abs_of_nonneg (by positivity : 0 ≤ dD / 2 + 3 * Tc / 5)] at es
  refine es.trans ?_
  have h1 : 0 ≤ u * (dD / 2) := by positivity
  have h2 : 0 ≤ u * (3 * Tc / 5) := by positivity
  have hu2 : u * u ≤ u / 10 := by nlinarith
  have e1 : (1 + u) * (u * (dD / 2) + ((1 + u) * (u * (3 * Tc) / 5) + u * (3 * Tc / 5))) +
      u * (dD / 2 + 3 * Tc / 5) =
      (2 + u) * (u * (dD / 2)) + (3 + 3 * u + u * u) * (u * (3 * Tc / 5)) := by ring
  rw [e1]
  have : u * (u * (dD / 2)) ≤ 1 / 10 * (u * (dD / 2)) := mul_le_mul_of_nonneg_right hu1 h1
  have : u * (u * (3 * Tc / 5)) ≤ 1 / 10 * (u * (3 * Tc / 5)) := mul_le_mul_of_nonneg_right hu1 h2
  have : u * u * (u * (3 * Tc / 5)) ≤ 1 / 100 * (u * (3 * Tc / 5)) :=
    mul_le_mul_of_nonneg_right (by nlinarith) h2
  nlinarith

/-! ## A unit hydrograph ordinate with rounding -/

/-- **A unit hydrograph ordinate computed with rounding**: the exact ordinate is `qp · ρ(x)`,
with `x = t/Tp` and `ρ` the dimensionless curve (straight lines between the table rows, `|ρ| ≤ 1`).
Suppose the computed `q̃p` is within `e_q` of `qp`, the computed reading point `x̃` within `e_x`
of `x`, the curve rises or falls at most `K` per unit of `t/Tp` between `x̃` and `x`, and the
computed reading `ρ̃` is within `e_ρ` of `ρ(x̃)` (Stage A's `lerp_eval_err`: `e_ρ ≤ 8u(|y₀| +
|y₁ − y₀|)` on the segment read). Then `fl(q̃p ρ̃)` is within
`(1 + u)(e_q (1 + K e_x + e_ρ) + |qp| (K e_x + e_ρ)) + u |qp|` of `qp ρ(x)`. -/
theorem uh_eval_err {ρ : ℝ → ℝ} {u qp qt x xt rt K eq ex er v : ℝ} (hu : 0 ≤ u) (hK : 0 ≤ K)
    (hq : |qt - qp| ≤ eq) (hx : |xt - x| ≤ ex) (hlip : |ρ xt - ρ x| ≤ K * |xt - x|)
    (hρ1 : |ρ x| ≤ 1) (hr : |rt - ρ xt| ≤ er) (hv : Rounded u v (qt * rt)) :
    |v - qp * ρ x| ≤ (1 + u) * (eq * (1 + K * ex + er) + |qp| * (K * ex + er)) + u * |qp| := by
  have hρ : |rt - ρ x| ≤ K * ex + er := by
    rw [show rt - ρ x = (rt - ρ xt) + (ρ xt - ρ x) by ring]
    refine (abs_add_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left hx hK
    linarith
  have h := mul_eval_err hq hρ hv
  have heq : 0 ≤ eq := (abs_nonneg _).trans hq
  have e1 : eq * (|ρ x| + (K * ex + er)) ≤ eq * (1 + K * ex + er) := by
    have := mul_le_mul_of_nonneg_left hρ1 heq; nlinarith
  have e2 : u * |qp * ρ x| ≤ u * |qp| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) hρ1) hu
  have e3 : (1 + u) * (eq * (|ρ x| + (K * ex + er)) + |qp| * (K * ex + er)) ≤
      (1 + u) * (eq * (1 + K * ex + er) + |qp| * (K * ex + er)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-! ## A rounded sum, and the flood hydrograph -/

/-- The size of a sum is at most the sum of the sizes. -/
theorem abs_list_sum_le : ∀ l : List ℝ, |l.sum| ≤ (l.map abs).sum
  | [] => by simp
  | a :: l => by
    simp only [List.sum_cons, List.map_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_list_sum_le l))

/-- `s` is the list `l` summed from the right with every addition rounded (the way `List.sum`
works: `a₁ + (a₂ + (… + (aₙ + 0)))`). -/
inductive RSum (u : ℝ) : List ℝ → ℝ → Prop
  /-- The empty sum is `0`. -/
  | nil : RSum u [] 0
  /-- `fl(a + s)`, with `s` the rounded sum of the rest. -/
  | cons {a s t : ℝ} {l : List ℝ} : RSum u l s → Rounded u t (a + s) → RSum u (a :: l) t

/-- **A rounded sum of inexact terms**: each entry of `l` is (computed term, exact term, error
bound). If every computed term is within its bound and `s` is their rounded sum, then, with
`n` the number of terms, `|s − Σ exact| ≤ (1 + u)ⁿ Σ eₖ + ((1 + u)ⁿ − 1) Σ |exact|`. -/
theorem rsum_err {u : ℝ} (hu : 0 ≤ u) :
    ∀ (l : List (ℝ × ℝ × ℝ)) {s : ℝ}, (∀ z ∈ l, |z.1 - z.2.1| ≤ z.2.2) →
      RSum u (l.map Prod.fst) s →
      |s - (l.map fun z => z.2.1).sum| ≤ (1 + u) ^ l.length * (l.map fun z => z.2.2).sum +
        ((1 + u) ^ l.length - 1) * (l.map fun z => |z.2.1|).sum
  | [], s, _, h => by
    cases h; simp
  | z :: l, s, hl, h => by
    cases h with
    | cons h1 h2 =>
      rename_i s'
      have ih := rsum_err hu l (fun w hw => hl w (List.mem_cons_of_mem _ hw)) h1
      have hz := hl z List.mem_cons_self
      have hr := round_err (show |z.1 + s' - (z.2.1 + (l.map fun z => z.2.1).sum)| ≤
          z.2.2 + ((1 + u) ^ l.length * (l.map fun z => z.2.2).sum +
            ((1 + u) ^ l.length - 1) * (l.map fun z => |z.2.1|).sum) by
        rw [show z.1 + s' - (z.2.1 + (l.map fun z => z.2.1).sum) =
          (z.1 - z.2.1) + (s' - (l.map fun z => z.2.1).sum) by ring]
        exact (abs_add_le _ _).trans (add_le_add hz ih)) h2
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hM : |z.2.1 + (l.map fun z => z.2.1).sum| ≤ |z.2.1| + (l.map fun z => |z.2.1|).sum := by
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        have := abs_list_sum_le (l.map fun z => z.2.1)
        simpa [List.map_map, Function.comp_def] using this
      have hp : 1 ≤ (1 + u) ^ l.length := one_le_pow₀ (by linarith)
      have hez : 0 ≤ z.2.2 := (abs_nonneg _).trans hz
      have hE : 0 ≤ (l.map fun z => z.2.2).sum :=
        List.sum_nonneg fun x hx => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
          exact (abs_nonneg _).trans (hl w (List.mem_cons_of_mem _ hw))
      have hA : 0 ≤ (l.map fun z => |z.2.1|).sum :=
        List.sum_nonneg fun x hx => by
          obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
          exact abs_nonneg _
      set p := (1 + u) ^ l.length
      set E := (l.map fun z => z.2.2).sum
      set A := (l.map fun z => |z.2.1|).sum
      rw [pow_succ]
      have h3 : (1 + u) * z.2.2 ≤ p * (1 + u) * z.2.2 := by
        have := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (1 + u) * z.2.2)
        linarith
      have h4 : u * |z.2.1| ≤ (p * (1 + u) - 1) * |z.2.1| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        nlinarith
      have h5 := mul_le_mul_of_nonneg_left hM hu
      nlinarith

/-- **A flood-hydrograph ordinate computed with rounding**: `I(n) = Σ_{k ≤ n} p(k) u(n − k)`.
If the computed step runoffs `p̃(k)` are within `e_p(k)`, the computed unit hydrograph ordinates
`ũ(j)` within `e_u(j)`, each product is rounded and the products are summed with rounding (as
`convAt` does), then the computed ordinate is within
`(1 + u)^{n+1} Σₖ [(1 + u)(e_p(k)(|u(n−k)| + e_u(n−k)) + |p(k)| e_u(n−k)) + u |p(k) u(n−k)|]
 + ((1 + u)^{n+1} − 1) Σₖ |p(k) u(n−k)|`
of the exact ordinate. -/
theorem conv_eval_err {u : ℝ} (hu : 0 ≤ u) {p U pt ut ep eu c : ℕ → ℝ} {n : ℕ} {s : ℝ}
    (hp : ∀ k ≤ n, |pt k - p k| ≤ ep k) (hU : ∀ k ≤ n, |ut (n - k) - U (n - k)| ≤ eu (n - k))
    (hc : ∀ k ≤ n, Rounded u (c k) (pt k * ut (n - k)))
    (hs : RSum u ((List.range (n + 1)).map c) s) :
    |s - ∑ k ∈ range (n + 1), p k * U (n - k)| ≤
      (1 + u) ^ (n + 1) * ∑ k ∈ range (n + 1),
          ((1 + u) * (ep k * (|U (n - k)| + eu (n - k)) + |p k| * eu (n - k)) +
            u * |p k * U (n - k)|) +
        ((1 + u) ^ (n + 1) - 1) * ∑ k ∈ range (n + 1), |p k * U (n - k)| := by
  set l : List (ℝ × ℝ × ℝ) := (List.range (n + 1)).map fun k =>
    (c k, p k * U (n - k), (1 + u) * (ep k * (|U (n - k)| + eu (n - k)) + |p k| * eu (n - k)) +
      u * |p k * U (n - k)|) with hl
  have hall : ∀ z ∈ l, |z.1 - z.2.1| ≤ z.2.2 := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hz
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (List.mem_range.1 hk)
    exact mul_eval_err (hp k hk') (hU k hk') (hc k hk')
  have hfst : l.map Prod.fst = (List.range (n + 1)).map c := by
    simp [hl, List.map_map, Function.comp_def]
  have h := rsum_err hu l hall (hfst ▸ hs)
  have hlen : l.length = n + 1 := by simp [hl]
  simp only [hl, List.map_map, Function.comp_def, sum_map_range] at h
  simpa [hlen] using h

/-! ## The pond with an inexact inflow -/

/-- **The known side of a pond step with inexact inflows**: the computed inflows `Ĩ₁, Ĩ₂` are
within `e₁, e₂` of the exact ones, the computed `φ̃` within `e_φ`, and
`r̃ = fl(fl(fl(Ĩ₁ + Ĩ₂)/2) + φ̃)`. Then `r̃` is within
`(1 + u)((1 + u)((1 + u)(e₁ + e₂) + u|I₁ + I₂|)/2 + u |I₁ + I₂|/2 + e_φ) + u |r|` of the exact
`r = (I₁ + I₂)/2 + φ`. With `e₁ = e₂ = 0` this is Stage A's `rhs_eval_err`. -/
theorem rhs_eval_err_in {u I₁ I₂ It₁ It₂ e₁ e₂ φ φ' eφ s d r' : ℝ} (h₁ : |It₁ - I₁| ≤ e₁)
    (h₂ : |It₂ - I₂| ≤ e₂) (hφ : |φ' - φ| ≤ eφ) (hs : Rounded u s (It₁ + It₂))
    (hd : Rounded u d (s / 2)) (hr : Rounded u r' (d + φ')) :
    |r' - ((I₁ + I₂) / 2 + φ)| ≤
      (1 + u) * ((1 + u) * (((1 + u) * (e₁ + e₂) + u * |I₁ + I₂|) / 2) + u * (|I₁ + I₂| / 2) +
        eφ) + u * |(I₁ + I₂) / 2 + φ| := by
  have es := add_eval_err h₁ h₂ hs
  have ed := div_err two_pos es hd
  have hsum : |d + φ' - ((I₁ + I₂) / 2 + φ)| ≤
      (1 + u) * (((1 + u) * (e₁ + e₂) + u * |I₁ + I₂|) / 2) + u * (|I₁ + I₂| / 2) + eφ := by
    rw [show d + φ' - ((I₁ + I₂) / 2 + φ) = (d - (I₁ + I₂) / 2) + (φ' - φ) by ring]
    exact (abs_add_le _ _).trans (add_le_add ed hφ)
  exact round_err hsum hr

/-- **A Float route against an exact route of the same inflow**: let `h` be the computed levels
(as real numbers) of a rounded run and `g` the levels of a run in exact arithmetic (for example
exact fractions), both from the same start, both in `[lo, hi]` where storage and outflow never
fall. Suppose the rounded run's steps are certified as in Stage A (`rounded_route_error`): the
final bracket `[a_j, b_j]` holds `h_{j+1}` with `ψ̃(a_j) ≤ r̃_j ≤ ψ̃(b_j)`, `r̃_j` is within
`η_{r,j}` of the exact known side at `h_j`, `ψ̃` within `η` of `ψ`, and `ρ̃_j = fl(ψ̃(b_j) − ψ̃(a_j))`.
Suppose the exact run misses eq. 17-3 by at most `σ_j` at step `j` (its reported residual). Then
`|ψ(h_N) − ψ(g_N)| ≤ Σ (ρ̃_j/(1 − u) + η + η_{r,j} + σ_j)` and `|Q(h_N) − Q(g_N)|` is at most twice
that. Unlike `rounded_route_error` this needs no exact solution of eq. 17-3, only the two runs. -/
theorem rounded_vs_exact_run {V Q ψ' : ℝ → ℝ} {u Δt lo hi η : ℝ} {N : ℕ}
    {I h g a b r' ηr ρ σ : ℕ → ℝ} (hu1 : u < 1) (hΔt : 0 < Δt)
    (hV : MonotoneOn V (Icc lo hi)) (hQ : MonotoneOn Q (Icc lo hi))
    (hη : ∀ y ∈ Icc lo hi, |ψ' y - psi V Q Δt y| ≤ η)
    (h0 : h 0 ∈ Icc lo hi) (hg0 : g 0 = h 0) (hgs : ∀ j ≤ N, g j ∈ Icc lo hi)
    (hg : ∀ j < N, |psi V Q Δt (g (j + 1)) - rhs V Q Δt (I j) (I (j + 1)) (g j)| ≤ σ j)
    (hab : ∀ j < N, lo ≤ a j ∧ a j ≤ b j ∧ b j ≤ hi ∧ h (j + 1) ∈ Icc (a j) (b j) ∧
      ψ' (a j) ≤ r' j ∧ r' j ≤ ψ' (b j))
    (hr : ∀ j < N, |r' j - rhs V Q Δt (I j) (I (j + 1)) (h j)| ≤ ηr j)
    (hρ : ∀ j < N, Rounded u (ρ j) (ψ' (b j) - ψ' (a j))) :
    |psi V Q Δt (h N) - psi V Q Δt (g N)| ≤
        ∑ j ∈ range N, (ρ j / (1 - u) + η + ηr j + σ j) ∧
      |Q (h N) - Q (g N)| ≤ 2 * ∑ j ∈ range N, (ρ j / (1 - u) + η + ηr j + σ j) := by
  have hψ : MonotoneOn (psi V Q Δt) (Icc lo hi) := fun p hp q hq hpq => by
    unfold psi
    have := div_le_div_of_nonneg_right (hV hp hq hpq) hΔt.le
    have := div_le_div_of_nonneg_right (hQ hp hq hpq) (zero_le_two (α := ℝ))
    linarith
  have hstep : ∀ j < N, |psi V Q Δt (h (j + 1)) - rhs V Q Δt (I j) (I (j + 1)) (h j)| ≤
      ρ j / (1 - u) + η + ηr j := by
    intro j hj
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hab j hj
    exact rounded_step_resid' hu1 hψ hη (hr j hj) h1 h2 h3 h5 h6 h4 (hρ j hj)
  have hmem : ∀ j ≤ N, h j ∈ Icc lo hi ∧ g j ∈ Icc lo hi := by
    intro j hj
    refine ⟨?_, hgs j hj⟩
    cases j with
    | zero => exact h0
    | succ j =>
      obtain ⟨h1, -, h3, h4, -, -⟩ := hab j (by omega)
      exact ⟨h1.trans h4.1, h4.2.trans h3⟩
  have hd := psi_diff_le hΔt hV hQ I I h g (fun j => ρ j / (1 - u) + η + ηr j) σ N hmem hstep hg
  simp only [hg0, sub_self, abs_zero, zero_div, zero_add] at hd
  have hd' : |psi V Q Δt (h N) - psi V Q Δt (g N)| ≤
      ∑ j ∈ range N, (ρ j / (1 - u) + η + ηr j + σ j) := hd
  refine ⟨hd', ?_⟩
  exact (Q_sub_le hΔt hV hQ (hmem N le_rfl).1 (hmem N le_rfl).2).trans
    (mul_le_mul_of_nonneg_left hd' zero_le_two)

end FloatModel

end Chain
