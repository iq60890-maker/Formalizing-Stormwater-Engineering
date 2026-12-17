/-
Time of concentration — Step 1: travel time of a reach and `Tc` as a sum of travel times.

Source: USDA-NRCS, Technical Release 55 (TR-55, 1986), Chapter 3, p. 3-1, Eqs. 3-1 and 3-2;
        USDA-NRCS, National Engineering Handbook Part 630, Chapter 15.

Units convention (US customary, as in TR-55):
  flow length `L` in feet, velocity `V` in ft/s, travel time `Tt` and `Tc` in hours.
  The constant 3600 converts seconds to hours.

TR-55 Eq. 3-1: `Tt = L / (3600 V)`.  TR-55 Eq. 3-2: `Tc = Tt₁ + Tt₂ + ⋯ + Ttₘ`.
A flow path is a list of segments; we first state everything for a list of travel times,
and for a list of reaches `(L, V)`.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.List

namespace Tc

/-! ## Travel time of one reach (TR-55 Eq. 3-1) -/

/-- Travel time in hours of a reach of length `L` (ft) at average velocity `V` (ft/s):
`Tt = L / (3600 V)` (TR-55 Eq. 3-1). -/
noncomputable def Tt (L V : ℝ) : ℝ := L / (3600 * V)

/-- A reach of positive length at positive velocity takes a positive time. -/
theorem Tt_pos {L V : ℝ} (hL : 0 < L) (hV : 0 < V) : 0 < Tt L V := by
  unfold Tt; positivity

/-- Travel time is never negative (for `L ≥ 0`, `V > 0`). -/
theorem Tt_nonneg {L V : ℝ} (hL : 0 ≤ L) (hV : 0 < V) : 0 ≤ Tt L V := by
  unfold Tt; positivity

/-- A longer reach takes strictly longer at the same velocity. -/
theorem Tt_strictMono_L {L₁ L₂ V : ℝ} (hV : 0 < V) (h : L₁ < L₂) : Tt L₁ V < Tt L₂ V := by
  unfold Tt; gcongr

/-- Faster flow over the same reach takes strictly less time. -/
theorem Tt_strictAnti_V {L V₁ V₂ : ℝ} (hL : 0 < L) (hV : 0 < V₁) (h : V₁ < V₂) :
    Tt L V₂ < Tt L V₁ := by
  unfold Tt; gcongr

/-- Travel times of two pieces of a reach with the same velocity add up:
`Tt (L₁ + L₂) V = Tt L₁ V + Tt L₂ V`. -/
theorem Tt_add_L (L₁ L₂ V : ℝ) : Tt (L₁ + L₂) V = Tt L₁ V + Tt L₂ V := by
  unfold Tt; ring

/-- Multiplying the velocity by `k > 0` divides the travel time by `k`. -/
theorem Tt_scale_V {L V k : ℝ} (hV : 0 < V) (hk : 0 < k) : Tt L (k * V) = Tt L V / k := by
  unfold Tt; field_simp

/-- Multiplying the length by `k` multiplies the travel time by `k`. -/
theorem Tt_scale_L (L V k : ℝ) : Tt (k * L) V = k * Tt L V := by
  unfold Tt; ring

/-! ## Time of concentration as a sum of segment travel times (TR-55 Eq. 3-2) -/

/-- Time of concentration of a flow path given the travel times of its segments:
`Tc = Tt₁ + ⋯ + Ttₘ` (TR-55 Eq. 3-2). -/
def TcSum (ts : List ℝ) : ℝ := ts.sum

/-- A path with no segments has zero travel time. -/
@[simp] theorem TcSum_nil : TcSum [] = 0 := rfl

/-- Adding a segment at the top of a path adds its travel time. -/
@[simp] theorem TcSum_cons (t : ℝ) (ts : List ℝ) : TcSum (t :: ts) = t + TcSum ts := by
  simp [TcSum]

/-- **Additivity.** The time of concentration of two paths joined end to end is the sum of
their times: `Tc (p₁ ++ p₂) = Tc p₁ + Tc p₂`. -/
theorem TcSum_append (ts₁ ts₂ : List ℝ) : TcSum (ts₁ ++ ts₂) = TcSum ts₁ + TcSum ts₂ := by
  simp [TcSum]

/-- The order in which segments are listed does not matter. -/
theorem TcSum_perm {ts₁ ts₂ : List ℝ} (h : ts₁.Perm ts₂) : TcSum ts₁ = TcSum ts₂ :=
  h.sum_eq

/-- `Tc` is never negative when no segment has a negative travel time. -/
theorem TcSum_nonneg {ts : List ℝ} (h : ∀ t ∈ ts, 0 ≤ t) : 0 ≤ TcSum ts :=
  List.sum_nonneg h

/-- `Tc` is strictly positive for a non-empty path whose segments all take positive time. -/
theorem TcSum_pos {ts : List ℝ} (hne : ts ≠ []) (h : ∀ t ∈ ts, 0 < t) : 0 < TcSum ts :=
  List.sum_pos ts h hne

/-- No single segment takes longer than the whole path. -/
theorem le_TcSum_of_mem {ts : List ℝ} {t : ℝ} (h : ∀ x ∈ ts, 0 ≤ x) (ht : t ∈ ts) :
    t ≤ TcSum ts :=
  List.single_le_sum h t ht

/-- **Monotonicity.** If every segment of a path gets slower (its travel time does not
decrease), the time of concentration does not decrease. -/
theorem TcSum_map_le {α : Type*} {f g : α → ℝ} (p : List α) (h : ∀ x ∈ p, f x ≤ g x) :
    TcSum (p.map f) ≤ TcSum (p.map g) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [List.map_cons, TcSum_cons]
    exact add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

/-- Multiplying every segment's travel time by the same factor multiplies `Tc` by it. -/
theorem TcSum_map_mul {α : Type*} (f : α → ℝ) (c : ℝ) (p : List α) :
    TcSum (p.map fun x => c * f x) = c * TcSum (p.map f) := by
  induction p with
  | nil => simp
  | cons a p ih => simp only [List.map_cons, TcSum_cons, ih]; ring

/-! ## Paths of reaches with known velocities -/

/-- Time of concentration of a path of reaches, each given as `(length L, velocity V)`. -/
noncomputable def reachTc (p : List (ℝ × ℝ)) : ℝ := TcSum (p.map fun r => Tt r.1 r.2)

/-- Total flow length of a path of reaches. -/
def totalLength (p : List (ℝ × ℝ)) : ℝ := (p.map Prod.fst).sum

/-- **Velocity bounds.** If every reach has non-negative length and a velocity between
`Vmin > 0` and `Vmax`, then the time of concentration lies between
`(total length)/(3600 Vmax)` and `(total length)/(3600 Vmin)`. -/
theorem reachTc_bounds {p : List (ℝ × ℝ)} {Vmin Vmax : ℝ} (hmin : 0 < Vmin)
    (h : ∀ r ∈ p, 0 ≤ r.1 ∧ Vmin ≤ r.2 ∧ r.2 ≤ Vmax) :
    Tt (totalLength p) Vmax ≤ reachTc p ∧ reachTc p ≤ Tt (totalLength p) Vmin := by
  induction p with
  | nil => simp [reachTc, totalLength, Tt]
  | cons r p ih =>
    obtain ⟨hL, h1, h2⟩ := h r (by simp)
    obtain ⟨ih1, ih2⟩ := ih fun x hx => h x (by simp [hx])
    have hTL : totalLength (r :: p) = r.1 + totalLength p := by simp [totalLength]
    have hR : reachTc (r :: p) = Tt r.1 r.2 + reachTc p := by simp [reachTc]
    rw [hTL, hR, Tt_add_L, Tt_add_L]
    have hV : 0 < r.2 := lt_of_lt_of_le hmin h1
    constructor
    · have : Tt r.1 Vmax ≤ Tt r.1 r.2 := by unfold Tt; gcongr
      linarith
    · have : Tt r.1 r.2 ≤ Tt r.1 Vmin := by unfold Tt; gcongr
      linarith

/-- **Uniform speed-up.** Multiplying every reach's velocity by `k > 0` divides `Tc` by `k`. -/
theorem reachTc_scale_V {p : List (ℝ × ℝ)} {k : ℝ} (hk : 0 < k) (hp : ∀ r ∈ p, 0 < r.2) :
    reachTc (p.map fun r => (r.1, k * r.2)) = reachTc p / k := by
  induction p with
  | nil => simp [reachTc]
  | cons r p ih =>
    have h1 := ih fun x hx => hp x (by simp [hx])
    simp only [reachTc, List.map_cons, List.map_map, TcSum_cons] at h1 ⊢
    simp only [Function.comp_def] at h1 ⊢
    rw [h1, Tt_scale_V (hp r (by simp)) hk]
    ring

end Tc
