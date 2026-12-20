/-
Routing — Step 9: what rounding can do to the pond solver, under the standard model of computer
arithmetic (Stage A, gap 1).

Lean's `Float` is opaque: Lean can run it but cannot prove anything about it. So nothing here is a
theorem about `Float`. Instead the theorems are about real numbers that obey the **standard
rounding model** used in numerical analysis (Higham, *Accuracy and Stability of Numerical
Algorithms*, 2nd ed., 2002, §2.2): each `+`, `−`, `×`, `÷` returns the exact result times
`(1 + δ)` with `|δ| ≤ u`. For IEEE-754 double precision with round-to-nearest, `u = 2⁻⁵³ ≈
1.1 × 10⁻¹⁶`. The model holds as long as no result overflows or falls into the subnormal range
(below about 2 × 10⁻³⁰⁸ in size), which is far from pond-routing numbers. That the hardware obeys
it is an assumption, stated here, not proven.

Main results (real numbers under the model):

* error in a rounded operation, in `ψ = V/Δt + Q/2`, in `φ = V/Δt − Q/2`, in the known side `r`;
* a table reading (straight-line interpolation) computed with rounding is within
  `8u (|y₀| + |y₁ − y₀|)` of the exact reading (for `u ≤ 1/100`);
* **a rounded bisection step is still certified**: the computed bracket `[a′, b′]` has computed
  end values on either side of the computed `r` (Step 7's invariant needs only the order, so
  rounding cannot break it); then the exact residual is at most the reported `ρ̃/(1 − u)` plus the
  evaluation errors `η + η_r`, and the level is within `(b′ − a′) + (η + η_r)/s` of the exact
  level when `ψ` rises at least `s` per foot;
* **a rounded route**: after `N` steps the computed `ψ` is within
  `Σ (ρ̃_j/(1 − u) + η + η_{r,j})` of the exact routing, and the outflow within twice that
  (Step 8's non-growth theorem, applied to the computed levels).

`tests/FloatModelCheck.lean` computes these bounds for NEH Example 17-2 and checks that the
measured Float errors lie inside them.

Names: a computed (rounded) value carries a `t` or a prime: `Vt`, `Qt` are computed storage and
outflow, `ψ'` is the computed `ψ`, `r'` the computed known side.

Units: any consistent units.
-/
import StormwaterLean.Routing.Solver

namespace Routing

namespace FloatModel

open Set Pond Solver

/-! ## The standard rounding model -/

/-- `xt` is `x` rounded with unit roundoff `u`: `xt = x (1 + δ)` with `|δ| ≤ u`. -/
def Rounded (u xt x : ℝ) : Prop := ∃ δ, |δ| ≤ u ∧ xt = x * (1 + δ)

/-- A rounded value is within `u |x|` of the exact one. -/
theorem Rounded.abs_sub_le {u xt x : ℝ} (h : Rounded u xt x) : |xt - x| ≤ u * |x| := by
  obtain ⟨δ, hδ, rfl⟩ := h
  rw [show x * (1 + δ) - x = x * δ by ring, abs_mul, mul_comm u]
  exact mul_le_mul_of_nonneg_left hδ (abs_nonneg x)

/-- An exact result counts as rounded. -/
theorem Rounded.exact {u : ℝ} (hu : 0 ≤ u) (x : ℝ) : Rounded u x x :=
  ⟨0, by simpa using hu, by ring⟩

/-- **Rounding an inexact result**: if `zt` is within `e` of `z` and `s` is `zt` rounded, then `s`
is within `(1 + u) e + u |z|` of `z`. Every bound below is built from this one. -/
theorem round_err {u z zt s e : ℝ} (he : |zt - z| ≤ e) (hs : Rounded u s zt) :
    |s - z| ≤ (1 + u) * e + u * |z| := by
  obtain ⟨δ, hδ, rfl⟩ := hs
  have h1 : |1 + δ| ≤ 1 + u := (abs_add_le 1 δ).trans (by rw [abs_one]; linarith)
  rw [show zt * (1 + δ) - z = (zt - z) * (1 + δ) + z * δ by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have he0 : 0 ≤ e := (abs_nonneg _).trans he
  have := mul_le_mul he h1 (abs_nonneg _) he0
  have := mul_le_mul_of_nonneg_left hδ (abs_nonneg z)
  nlinarith

/-! ## Evaluating ψ, φ and the known side with rounding -/

/-- Rounded division by a positive exact constant. -/
theorem div_err {u x xt c q e : ℝ} (hc : 0 < c) (he : |xt - x| ≤ e)
    (hq : Rounded u q (xt / c)) : |q - x / c| ≤ (1 + u) * (e / c) + u * (|x| / c) := by
  have h : |xt / c - x / c| ≤ e / c := by
    rw [← sub_div, abs_div, abs_of_pos hc]; exact div_le_div_of_nonneg_right he hc.le
  have := round_err h hq
  rwa [abs_div, abs_of_pos hc] at this

/-- **ψ computed with rounding**: if storage and outflow are computed within `η_V` and `η_Q`
(`Vt`, `Qt`), and `ψ̃ = fl(fl(Vt/Δt) + fl(Qt/2))`, then (for `u ≤ 1`)
`|ψ̃ − ψ| ≤ (1 + u)² (η_V/Δt + η_Q/2) + 3u (|V|/Δt + |Q|/2)`. -/
theorem psi_eval_err {u V Q Vt Qt Δt ηV ηQ a b ψ' : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hΔt : 0 < Δt)
    (hV : |Vt - V| ≤ ηV) (hQ : |Qt - Q| ≤ ηQ) (ha : Rounded u a (Vt / Δt))
    (hb : Rounded u b (Qt / 2)) (hψ : Rounded u ψ' (a + b)) :
    |ψ' - (V / Δt + Q / 2)| ≤
      (1 + u) ^ 2 * (ηV / Δt + ηQ / 2) + 3 * u * (|V| / Δt + |Q| / 2) := by
  have ea := div_err hΔt hV ha
  have eb := div_err two_pos hQ hb
  have hab : |a + b - (V / Δt + Q / 2)| ≤
      (1 + u) * (ηV / Δt) + u * (|V| / Δt) + ((1 + u) * (ηQ / 2) + u * (|Q| / 2)) := by
    rw [show a + b - (V / Δt + Q / 2) = (a - V / Δt) + (b - Q / 2) by ring]
    exact (abs_add_le _ _).trans (add_le_add ea eb)
  have := round_err hab hψ
  have hz : |V / Δt + Q / 2| ≤ |V| / Δt + |Q| / 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos hΔt, abs_two]
  have h0 : 0 ≤ |V| / Δt + |Q| / 2 := by positivity
  have h0' : 0 ≤ ηV / Δt + ηQ / 2 := by
    have := (abs_nonneg _).trans hV; have := (abs_nonneg _).trans hQ; positivity
  set X := |V| / Δt + |Q| / 2
  have e1 : (1 + u) * ((1 + u) * (ηV / Δt) + u * (|V| / Δt) + ((1 + u) * (ηQ / 2) + u * (|Q| / 2)))
      = (1 + u) ^ 2 * (ηV / Δt + ηQ / 2) + (u * X + u * (u * X)) := by simp only [X]; ring
  have e2 : u * (u * X) ≤ 1 * (u * X) := mul_le_mul_of_nonneg_right hu1 (mul_nonneg hu h0)
  have e3 := mul_le_mul_of_nonneg_left hz hu
  linarith

/-- **φ computed with rounding**: the same bound as for ψ, for `φ̃ = fl(fl(Vt/Δt) − fl(Qt/2))`. -/
theorem phi_eval_err {u V Q Vt Qt Δt ηV ηQ a b φ' : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hΔt : 0 < Δt)
    (hV : |Vt - V| ≤ ηV) (hQ : |Qt - Q| ≤ ηQ) (ha : Rounded u a (Vt / Δt))
    (hb : Rounded u b (Qt / 2)) (hφ : Rounded u φ' (a - b)) :
    |φ' - (V / Δt - Q / 2)| ≤
      (1 + u) ^ 2 * (ηV / Δt + ηQ / 2) + 3 * u * (|V| / Δt + |Q| / 2) := by
  have ea := div_err hΔt hV ha
  have eb := div_err two_pos hQ hb
  have hab : |a - b - (V / Δt - Q / 2)| ≤
      (1 + u) * (ηV / Δt) + u * (|V| / Δt) + ((1 + u) * (ηQ / 2) + u * (|Q| / 2)) := by
    rw [show a - b - (V / Δt - Q / 2) = (a - V / Δt) - (b - Q / 2) by ring]
    exact (abs_sub _ _).trans (add_le_add ea eb)
  have := round_err hab hφ
  have hz : |V / Δt - Q / 2| ≤ |V| / Δt + |Q| / 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos hΔt, abs_two]
  have h0 : 0 ≤ |V| / Δt + |Q| / 2 := by positivity
  have h0' : 0 ≤ ηV / Δt + ηQ / 2 := by
    have := (abs_nonneg _).trans hV; have := (abs_nonneg _).trans hQ; positivity
  set X := |V| / Δt + |Q| / 2
  have e1 : (1 + u) * ((1 + u) * (ηV / Δt) + u * (|V| / Δt) + ((1 + u) * (ηQ / 2) + u * (|Q| / 2)))
      = (1 + u) ^ 2 * (ηV / Δt + ηQ / 2) + (u * X + u * (u * X)) := by simp only [X]; ring
  have e2 : u * (u * X) ≤ 1 * (u * X) := mul_le_mul_of_nonneg_right hu1 (mul_nonneg hu h0)
  have e3 := mul_le_mul_of_nonneg_left hz hu
  linarith

/-- **The known side computed with rounding**: inflows `I₁, I₂` exact, `φ̃` within `e_φ` of
`φ`, and `r̃ = fl(fl(fl(I₁ + I₂)/2) + φ̃)`. Then
`|r̃ − r| ≤ (1 + u)((2 + u) u |I₁ + I₂|/2 + e_φ) + u |r|`, with `r = (I₁ + I₂)/2 + φ`. -/
theorem rhs_eval_err {u I₁ I₂ φ φ' eφ s d r' : ℝ} (hφ : |φ' - φ| ≤ eφ)
    (hs : Rounded u s (I₁ + I₂)) (hd : Rounded u d (s / 2)) (hr : Rounded u r' (d + φ')) :
    |r' - ((I₁ + I₂) / 2 + φ)| ≤
      (1 + u) * ((2 + u) * u * |I₁ + I₂| / 2 + eφ) + u * |(I₁ + I₂) / 2 + φ| := by
  have es := hs.abs_sub_le
  have ed := div_err two_pos es hd
  have hsum : |d + φ' - ((I₁ + I₂) / 2 + φ)| ≤ (2 + u) * u * |I₁ + I₂| / 2 + eφ := by
    rw [show d + φ' - ((I₁ + I₂) / 2 + φ) = (d - (I₁ + I₂) / 2) + (φ' - φ) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ hφ)
    refine ed.trans (le_of_eq ?_)
    ring
  exact round_err hsum hr

/-! ## Reading a table with rounding -/

/-- Products of numbers near 1: `|ab − 1| ≤ α + β + αβ`. -/
theorem mul_near_one {a b α β : ℝ} (ha : |a - 1| ≤ α) (hb : |b - 1| ≤ β) :
    |a * b - 1| ≤ α + β + α * β := by
  rw [show a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) by ring]
  have h1 := abs_add_le ((a - 1) * (b - 1) + (a - 1)) (b - 1)
  have h2 := abs_add_le ((a - 1) * (b - 1)) (a - 1)
  have h3 : |(a - 1) * (b - 1)| ≤ α * β := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  linarith

/-- The combined relative error of the four roundings and one division in a table reading:
`|(1+δ₁)(1+δ₂)(1+δ₄)(1+δ₅)/(1+δ₃) − 1| ≤ 6u` for `u ≤ 1/100`. -/
theorem five_factor {u δ₁ δ₂ δ₃ δ₄ δ₅ : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 100) (h₁ : |δ₁| ≤ u)
    (h₂ : |δ₂| ≤ u) (h₃ : |δ₃| ≤ u) (h₄ : |δ₄| ≤ u) (h₅ : |δ₅| ≤ u) :
    |(1 + δ₁) * (1 + δ₂) * (1 + δ₄) * (1 + δ₅) / (1 + δ₃) - 1| ≤ 6 * u := by
  have n : ∀ δ : ℝ, |δ| ≤ u → |(1 + δ) - 1| ≤ u := fun δ h => by simpa using h
  have p2 := mul_near_one (n δ₁ h₁) (n δ₂ h₂)
  have p3 := mul_near_one p2 (n δ₄ h₄)
  have p4 := mul_near_one p3 (n δ₅ h₅)
  set A := (1 + δ₁) * (1 + δ₂) * (1 + δ₄) * (1 + δ₅)
  have hA : |A - 1| ≤ 41 / 10 * u := by
    refine p4.trans ?_
    have hu2 : u * u ≤ u / 100 := by nlinarith
    have hu3 : u * u * u ≤ u / 10000 := by nlinarith
    have hu4 : u * u * u * u ≤ u / 1000000 := by nlinarith
    nlinarith
  have hB : 99 / 100 ≤ 1 + δ₃ := by
    have := neg_abs_le δ₃; linarith
  have hBpos : 0 < 1 + δ₃ := by linarith
  rw [show A / (1 + δ₃) - 1 = (A - 1 - δ₃) / (1 + δ₃) by field_simp; ring, abs_div,
    abs_of_pos hBpos, div_le_iff₀ hBpos]
  have : |A - 1 - δ₃| ≤ 41 / 10 * u + u := (abs_sub _ _).trans (add_le_add hA h₃)
  nlinarith

/-- **A table reading computed with rounding**: on a segment `x₀ < x₁` with `x₀ ≤ x ≤ x₁`, the
reading `y₀ + (x − x₀)/(x₁ − x₀) · (y₁ − y₀)` computed with six rounded operations (in the order
of `Table.lerp`) is within `8u (|y₀| + |y₁ − y₀|)` of the exact reading, for `u ≤ 1/100`. The
table entries and `x` are the stored numbers, so they are exact. -/
theorem lerp_eval_err {u x₀ y₀ x₁ y₁ x d₂ d₃ t d₁ p l : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 100)
    (hx : x₀ < x₁) (hx0 : x₀ ≤ x) (hx1 : x ≤ x₁)
    (h₂ : Rounded u d₂ (x - x₀)) (h₃ : Rounded u d₃ (x₁ - x₀)) (h₄ : Rounded u t (d₂ / d₃))
    (h₁ : Rounded u d₁ (y₁ - y₀)) (h₅ : Rounded u p (t * d₁)) (h₆ : Rounded u l (y₀ + p)) :
    |l - Table.lerp x₀ y₀ x₁ y₁ x| ≤ 8 * u * (|y₀| + |y₁ - y₀|) := by
  obtain ⟨e₂, he₂, rfl⟩ := h₂
  obtain ⟨e₃, he₃, rfl⟩ := h₃
  obtain ⟨e₄, he₄, rfl⟩ := h₄
  obtain ⟨e₁, he₁, rfl⟩ := h₁
  obtain ⟨e₅, he₅, rfl⟩ := h₅
  have hK := five_factor hu hu1 he₂ he₁ he₃ he₄ he₅
  set K := (1 + e₂) * (1 + e₁) * (1 + e₄) * (1 + e₅) / (1 + e₃)
  have hD : 0 < x₁ - x₀ := sub_pos.2 hx
  have hB : 0 < 1 + e₃ := by have := neg_abs_le e₃; linarith
  set τ := (x - x₀) / (x₁ - x₀)
  have hτ0 : 0 ≤ τ := div_nonneg (sub_nonneg.2 hx0) hD.le
  have hτ1 : τ ≤ 1 := (div_le_one hD).2 (by linarith)
  have hp : (x - x₀) * (1 + e₂) / ((x₁ - x₀) * (1 + e₃)) * (1 + e₄) *
      ((y₁ - y₀) * (1 + e₁)) * (1 + e₅) = τ * (y₁ - y₀) * K := by
    simp only [τ, K]; field_simp
  have hpe : |(x - x₀) * (1 + e₂) / ((x₁ - x₀) * (1 + e₃)) * (1 + e₄) *
      ((y₁ - y₀) * (1 + e₁)) * (1 + e₅) - τ * (y₁ - y₀)| ≤ 6 * u * |y₁ - y₀| := by
    rw [hp, show τ * (y₁ - y₀) * K - τ * (y₁ - y₀) = τ * ((y₁ - y₀) * (K - 1)) by ring, abs_mul,
      abs_of_nonneg hτ0, abs_mul]
    have : |y₁ - y₀| * |K - 1| ≤ |y₁ - y₀| * (6 * u) := mul_le_mul_of_nonneg_left hK (abs_nonneg _)
    have : 0 ≤ |y₁ - y₀| * |K - 1| := by positivity
    nlinarith
  have hsum : |y₀ + (x - x₀) * (1 + e₂) / ((x₁ - x₀) * (1 + e₃)) * (1 + e₄) *
      ((y₁ - y₀) * (1 + e₁)) * (1 + e₅) - (y₀ + τ * (y₁ - y₀))| ≤ 6 * u * |y₁ - y₀| := by
    rw [show ∀ z : ℝ, y₀ + z - (y₀ + τ * (y₁ - y₀)) = z - τ * (y₁ - y₀) by intro z; ring]
    exact hpe
  have hr := round_err hsum h₆
  have hlerp : Table.lerp x₀ y₀ x₁ y₁ x = y₀ + τ * (y₁ - y₀) := rfl
  rw [hlerp]
  have hz : |y₀ + τ * (y₁ - y₀)| ≤ |y₀| + |y₁ - y₀| := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg hτ0]
    exact mul_le_of_le_one_left (abs_nonneg _) hτ1
  have h0 : 0 ≤ |y₁ - y₀| := abs_nonneg _
  have h0' : 0 ≤ |y₀| := abs_nonneg _
  have e1 : (1 + u) * (6 * u * |y₁ - y₀|) = 6 * (u * |y₁ - y₀|) + 6 * (u * (u * |y₁ - y₀|)) := by
    ring
  have e2 : u * (u * |y₁ - y₀|) ≤ 1 / 100 * (u * |y₁ - y₀|) :=
    mul_le_mul_of_nonneg_right hu1 (mul_nonneg hu h0)
  have e3 := mul_le_mul_of_nonneg_left hz hu
  have e4 : 0 ≤ u * |y₀| := mul_nonneg hu h0'
  nlinarith

/-! ## A rounded bisection step is still certified -/

/-- **The exact residual of a rounded step**: suppose `ψ̃` (the computed `ψ`) is within `η` of `ψ`
on `[lo, hi]`, the computed known side `r̃` is within `η_r` of `r`, and the computed bracket
`lo ≤ a′ ≤ b′ ≤ hi` has `ψ̃(a′) ≤ r̃ ≤ ψ̃(b′)` (which `bisect_invariant` guarantees whatever the
arithmetic). Then every level `m` in `[a′, b′]` has `|ψ(m) − r| ≤ (ψ̃(b′) − ψ̃(a′)) + η + η_r`. -/
theorem rounded_step_resid {ψ ψ' : ℝ → ℝ} {lo hi a b m r r' η ηr : ℝ}
    (hψ : MonotoneOn ψ (Icc lo hi)) (hη : ∀ x ∈ Icc lo hi, |ψ' x - ψ x| ≤ η) (hr : |r' - r| ≤ ηr)
    (ha : lo ≤ a) (hab : a ≤ b) (hb : b ≤ hi) (h1 : ψ' a ≤ r') (h2 : r' ≤ ψ' b)
    (hm : m ∈ Icc a b) : |ψ m - r| ≤ (ψ' b - ψ' a) + η + ηr := by
  have hA : a ∈ Icc lo hi := ⟨ha, hab.trans hb⟩
  have hB : b ∈ Icc lo hi := ⟨ha.trans hab, hb⟩
  have hM : m ∈ Icc lo hi := ⟨ha.trans hm.1, hm.2.trans hb⟩
  have m1 := hψ hA hM hm.1
  have m2 := hψ hM hB hm.2
  have ea := abs_le.1 (hη a hA)
  have eb := abs_le.1 (hη b hB)
  have er := abs_le.1 hr
  rw [abs_le]; constructor <;> linarith

/-- **With the reported residual**: if the solver reports `ρ̃ = fl(ψ̃(b′) − ψ̃(a′))`, then
`|ψ(m) − r| ≤ ρ̃/(1 − u) + η + η_r` (for `u < 1`). -/
theorem rounded_step_resid' {ψ ψ' : ℝ → ℝ} {u lo hi a b m r r' η ηr ρ : ℝ} (hu1 : u < 1)
    (hψ : MonotoneOn ψ (Icc lo hi)) (hη : ∀ x ∈ Icc lo hi, |ψ' x - ψ x| ≤ η) (hr : |r' - r| ≤ ηr)
    (ha : lo ≤ a) (hab : a ≤ b) (hb : b ≤ hi) (h1 : ψ' a ≤ r') (h2 : r' ≤ ψ' b)
    (hm : m ∈ Icc a b) (hρ : Rounded u ρ (ψ' b - ψ' a)) :
    |ψ m - r| ≤ ρ / (1 - u) + η + ηr := by
  refine (rounded_step_resid hψ hη hr ha hab hb h1 h2 hm).trans ?_
  obtain ⟨δ, hδ, rfl⟩ := hρ
  have hD : 0 ≤ ψ' b - ψ' a := by linarith
  have h1u : 0 < 1 - u := by linarith
  have : ψ' b - ψ' a ≤ (ψ' b - ψ' a) * (1 + δ) / (1 - u) := by
    rw [le_div_iff₀ h1u]
    have := neg_abs_le δ
    nlinarith
  linarith

/-- **The level error of a rounded step**: if moreover `ψ` rises at least `s > 0` per unit level
on `[lo, hi]` (for a pond, `s = A_min/Δt`) and `x` there solves `ψ(x) = r` exactly, then
`|m − x| ≤ (b′ − a′) + (η + η_r)/s`. -/
theorem rounded_step_level {ψ ψ' : ℝ → ℝ} {lo hi a b m r r' η ηr s x : ℝ} (hs : 0 < s)
    (hψs : ∀ y ∈ Icc lo hi, ∀ z ∈ Icc lo hi, y ≤ z → s * (z - y) ≤ ψ z - ψ y)
    (hη : ∀ y ∈ Icc lo hi, |ψ' y - ψ y| ≤ η) (hr : |r' - r| ≤ ηr)
    (ha : lo ≤ a) (hab : a ≤ b) (hb : b ≤ hi) (h1 : ψ' a ≤ r') (h2 : r' ≤ ψ' b)
    (hm : m ∈ Icc a b) (hx : x ∈ Icc lo hi) (hfx : ψ x = r) :
    |m - x| ≤ (b - a) + (η + ηr) / s := by
  have hA : a ∈ Icc lo hi := ⟨ha, hab.trans hb⟩
  have hB : b ∈ Icc lo hi := ⟨ha.trans hab, hb⟩
  have ea := abs_le.1 (hη a hA)
  have eb := abs_le.1 (hη b hB)
  have er := abs_le.1 hr
  have hq : 0 ≤ (η + ηr) / s := by
    have := (abs_nonneg _).trans hr
    have := (abs_nonneg _).trans (hη a hA)
    positivity
  -- a ≤ x + (η + ηr)/s
  have hax : a ≤ x + (η + ηr) / s := by
    rcases le_total a x with h | h
    · linarith
    · have := hψs x hx a hA h
      have : s * (a - x) ≤ η + ηr := by linarith
      have : a - x ≤ (η + ηr) / s := by rw [le_div_iff₀ hs]; linarith
      linarith
  have hbx : x - (η + ηr) / s ≤ b := by
    rcases le_total x b with h | h
    · linarith
    · have := hψs b hB x hx h
      have : s * (x - b) ≤ η + ηr := by linarith
      have : x - b ≤ (η + ηr) / s := by rw [le_div_iff₀ hs]; linarith
      linarith
  rw [abs_le]; constructor <;> linarith [hm.1, hm.2]

/-! ## A rounded route -/

/-- **The error of a rounded route**: let `h` be the computed levels (as real numbers) and `x` the
exact routing from the same start, both in `[lo, hi]`, where storage and outflow never fall. If at
every step `j < N` the computed bracket `[a_j, b_j] ⊆ [lo, hi]` contains `h_{j+1}` and has
`ψ̃(a_j) ≤ r̃_j ≤ ψ̃(b_j)`, the computed known side `r̃_j` is within `η_{r,j}` of the exact one at
`h_j`, `ψ̃` is within `η` of `ψ`, and the reported residual is `ρ̃_j = fl(ψ̃(b_j) − ψ̃(a_j))`, then
`|ψ(h_N) − ψ(x_N)| ≤ Σ (ρ̃_j/(1 − u) + η + η_{r,j})` and the outflow error is at most twice that. -/
theorem rounded_route_error {V Q ψ' : ℝ → ℝ} {u Δt lo hi η : ℝ} {N : ℕ}
    {I h x a b r' ηr ρ : ℕ → ℝ} (hu1 : u < 1) (hΔt : 0 < Δt)
    (hV : MonotoneOn V (Icc lo hi)) (hQ : MonotoneOn Q (Icc lo hi))
    (hη : ∀ y ∈ Icc lo hi, |ψ' y - psi V Q Δt y| ≤ η)
    (h0 : h 0 ∈ Icc lo hi) (hx0 : x 0 = h 0) (hxs : ∀ j ≤ N, x j ∈ Icc lo hi)
    (hx : ∀ j < N, psi V Q Δt (x (j + 1)) = rhs V Q Δt (I j) (I (j + 1)) (x j))
    (hab : ∀ j < N, lo ≤ a j ∧ a j ≤ b j ∧ b j ≤ hi ∧ h (j + 1) ∈ Icc (a j) (b j) ∧
      ψ' (a j) ≤ r' j ∧ r' j ≤ ψ' (b j))
    (hr : ∀ j < N, |r' j - rhs V Q Δt (I j) (I (j + 1)) (h j)| ≤ ηr j)
    (hρ : ∀ j < N, Rounded u (ρ j) (ψ' (b j) - ψ' (a j))) :
    |psi V Q Δt (h N) - psi V Q Δt (x N)| ≤
        ∑ j ∈ Finset.range N, (ρ j / (1 - u) + η + ηr j) ∧
      |Q (h N) - Q (x N)| ≤ 2 * ∑ j ∈ Finset.range N, (ρ j / (1 - u) + η + ηr j) := by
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
  have hmem : ∀ j ≤ N, h j ∈ Icc lo hi ∧ x j ∈ Icc lo hi := by
    intro j hj
    refine ⟨?_, hxs j hj⟩
    cases j with
    | zero => exact h0
    | succ j =>
      obtain ⟨h1, -, h3, h4, -, -⟩ := hab j (by omega)
      exact ⟨h1.trans h4.1, h4.2.trans h3⟩
  have hd := psi_diff_le hΔt hV hQ I I h x (fun j => ρ j / (1 - u) + η + ηr j) (fun _ => 0) N
    hmem hstep (fun j hj => by simp [hx j hj])
  simp only [hx0, sub_self, abs_zero, zero_div, add_zero, zero_add] at hd
  refine ⟨hd, ?_⟩
  exact (Q_sub_le hΔt hV hQ (hmem N le_rfl).1 (hmem N le_rfl).2).trans
    (mul_le_mul_of_nonneg_left hd zero_le_two)

end FloatModel

end Routing
