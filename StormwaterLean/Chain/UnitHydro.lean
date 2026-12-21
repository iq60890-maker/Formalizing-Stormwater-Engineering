/-
Chain (Stage B) — Step 3: the unit hydrograph of a watershed, read from the NRCS dimensionless
unit hydrograph (Table 16-2) with the table lookup of Stage A.

Source: USDA-NRCS, National Engineering Handbook Part 630, Chapter 16, Hydrographs
        (210-VI-NEH, March 2007): Table 16-1 / Table 16-2 column 3 (the dimensionless unit
        hydrograph `q/qp` at `t/Tp = 0, 0.1, …, 5.0`), Eq. 16-4 (`qp = 484 A Q / Tp`),
        Eq. 16-5 (`Tp = ΔD/2 + 0.6 Tc`), and Example 16-1, step 3 and Table 16-4(a)
        (the unit hydrograph read at 0.3-h steps, ordinates summing to 9,914).

The NRCS unit hydrograph of a watershed is the dimensionless curve stretched by the time to peak
`Tp` (hours) and the peak discharge `qp` (ft³/s for one inch of runoff):

  `q(t) = qp · r(t / Tp)`,

where `r` is read from the dimensionless table by straight-line interpolation between its rows.
Design software needs `q` at the routing time step `Δt`: `q(0), q(Δt), q(2Δt), …`. That is what
this file computes. It is the second link of the chain rain → runoff → **unit hydrograph** →
pond; Step 4 convolves it with the step runoffs of Steps 1–2.

The definitions are written once for any number type with `+ − × ÷`, comparisons and whole
numbers, so they run over exact fractions `ℚ` (used below for Example 16-1), over `ℝ` (the theory;
`uhVal_cast` shows the fraction values are the real ones) and later over `Float`.

Main results (any dimensionless table with rising times; for the bounds, values in `[0, 1]`):
* no ordinate is negative and none exceeds `qp` (`uhVal_nonneg`, `uhVal_le_qp`);
* at the table's own times the ordinate is exactly `qp ×` the tabulated ratio (`uhVal_node`); for
  the NRCS table the ordinate at `t = Tp` is exactly `qp` (`neh_peak`);
* every watershed's unit hydrograph is the same curve, stretched (`uhVal_scale`);
* after the table ends the ordinate is zero (`uhVal_above`);
* the ordinates can change by at most `K qp / Tp` per hour, where `K` is the steepest slope of
  the table (`uhVal_lipschitz`); for the NRCS table `K = 1.9` (`neh_lipschitz`), so a reading-time
  error of `δ` hours changes an ordinate by at most `1.9 qp δ / Tp`;
* a check that refuses `Tp ≤ 0`, `Δt ≤ 0` and unusable tables with a named reason
  (`uhOrdinates`, `uhOrdinates_ok`);
* NEH 630 Example 16-1: the computed unit hydrograph against Table 16-4(a) (`ex161_*`).

Units: time in hours, discharge in ft³/s, area in mi², runoff in inches.
-/
import StormwaterLean.Chain.Guard
import StormwaterLean.UnitHydrograph.Example
import StormwaterLean.UnitHydrograph.Dimensionless

namespace Chain

open Routing.Table

variable {α : Type*}

/-! ## Definitions (any number type) -/

/-- **Time to peak** (NEH 630 Eq. 16-5): `Tp = ΔD/2 + 0.6 Tc`, written `ΔD/2 + 3 Tc/5` so that it
needs no decimal constants. Over `ℝ` it is Module 3's `timeToPeakTc` (`tpOf_real`). -/
def tpOf [Add α] [Mul α] [Div α] [OfNat α 2] [OfNat α 3] [OfNat α 5] (dD Tc : α) : α :=
  dD / 2 + 3 * Tc / 5

/-- **Peak discharge** (NEH 630 Eq. 16-4): `qp = PRF · A · Q / Tp`, with peak rate factor `PRF`
(484 for the standard curve), area `A` (mi²), runoff `Q` (in) and time to peak `Tp` (h). Over `ℝ`
with `PRF = 484` it is Module 3's `peak484` (`qpOf_real`). -/
def qpOf [Mul α] [Div α] (prf A Q Tp : α) : α := prf * A * Q / Tp

/-- **One unit hydrograph ordinate**: `q(t) = qp · r(t / Tp)`, with `r` read from the
dimensionless table `tab` (rows `(t/Tp, q/qp)`) by straight-line interpolation. After the last
row the value is `0` (the NRCS table ends at `q/qp = 0`); the other refusals of `lookup` (before
the first row, too few rows) also give `0` here, and `uhOrdinates` rules them out before any
number is produced. -/
def uhVal [Add α] [Sub α] [Mul α] [Div α] [LE α] [DecidableLE α] [LT α] [DecidableLT α]
    [OfNat α 0] (tab : List (α × α)) (Tp qp t : α) : α :=
  match lookup tab (t / Tp) with
  | .ok r => qp * r
  | .error _ => 0

/-- Why a unit hydrograph was refused. -/
inductive UHError
  /-- The time to peak is not positive. -/
  | nonPositiveTp
  /-- The time step is not positive. -/
  | nonPositiveStep
  /-- The dimensionless table has fewer than two rows. -/
  | tooFewRows
  /-- The dimensionless table starts after `t = 0`, so the first ordinate cannot be read. -/
  | startsAfterZero
  deriving DecidableEq, Repr

/-- **The unit hydrograph at the routing time step**: the ordinates `q(0), q(Δt), …, q((n−1)Δt)`,
or the reason they cannot be computed. Refuses `Tp ≤ 0`, `Δt ≤ 0`, a table of fewer than two rows
and a table starting after `t = 0`. -/
def uhOrdinates [Add α] [Sub α] [Mul α] [Div α] [LE α] [DecidableLE α] [LT α] [DecidableLT α]
    [OfNat α 0] [NatCast α] (tab : List (α × α)) (Tp qp dt : α) (n : ℕ) :
    Except UHError (List α) :=
  if ¬ 0 < Tp then .error .nonPositiveTp
  else if ¬ 0 < dt then .error .nonPositiveStep
  else match tab with
    | p :: _ :: _ =>
      if p.1 ≤ 0 then .ok ((List.range n).map fun k : ℕ => uhVal tab Tp qp ((k : α) * dt))
      else .error .startsAfterZero
    | _ => .error .tooFewRows

/-! ## Interpolation stays between the rows -/

section Field

variable [Field α] [LinearOrder α] [IsStrictOrderedRing α]

/-- **A straight line between two rows stays between their bounds**: if both rows' values lie in
`[a, b]`, so does every point of the line between them. -/
theorem lerp_mem_Icc {x₀ y₀ x₁ y₁ x a b : α} (hx : x₀ < x₁) (h0 : x₀ ≤ x) (h1 : x ≤ x₁)
    (ha0 : a ≤ y₀) (hb0 : y₀ ≤ b) (ha1 : a ≤ y₁) (hb1 : y₁ ≤ b) :
    a ≤ lerp x₀ y₀ x₁ y₁ x ∧ lerp x₀ y₀ x₁ y₁ x ≤ b := by
  have hd : 0 < x₁ - x₀ := sub_pos.2 hx
  set s := (x - x₀) / (x₁ - x₀) with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hd.le
  have hs1 : s ≤ 1 := (div_le_one hd).2 (by linarith)
  have : lerp x₀ y₀ x₁ y₁ x = (1 - s) * y₀ + s * y₁ := by unfold lerp; rw [← hs]; ring
  rw [this]
  constructor <;> nlinarith

/-- **A reading of the table lies between any lower and upper bound of the tabulated values**
(reading at or after the first row). This holds for any table with rising levels, also one whose
values rise and then fall, like a hydrograph. -/
theorem seg_mem_Icc {a b : α} {p : α × α} {t : List (α × α)}
    (hX : StrictX (p :: t)) (hab : ∀ z ∈ p :: t, a ≤ z.2 ∧ z.2 ≤ b) {x y : α} (hx : p.1 ≤ x)
    (h : seg (p :: t) x = some y) : a ≤ y ∧ y ≤ b := by
  induction t generalizing p with
  | nil => simp at h
  | cons q r ih =>
    have hX' := List.isChain_cons_cons.1 hX
    rw [seg_cons_cons] at h
    split_ifs at h with hle
    · simp only [Option.some.injEq] at h
      subst h
      have hp := hab p (List.mem_cons_self ..)
      have hq := hab q (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      exact lerp_mem_Icc hX'.1 hx hle hp.1 hp.2 hq.1 hq.2
    · exact ih hX'.2 (fun z hz => hab z (List.mem_cons_of_mem _ hz)) (not_le.1 hle).le h

/-! ## Properties of one ordinate -/

omit [IsStrictOrderedRing α] in
/-- What a successful reading means: the ordinate is `qp ×` the reading. -/
theorem uhVal_of_lookup {tab : List (α × α)} {Tp qp t r : α} (h : lookup tab (t / Tp) = .ok r) :
    uhVal tab Tp qp t = qp * r := by
  simp [uhVal, h]

omit [IsStrictOrderedRing α] in
/-- An unsuccessful reading gives the ordinate 0. -/
theorem uhVal_of_lookup_error {tab : List (α × α)} {Tp qp t : α} {e : LookupError}
    (h : lookup tab (t / Tp) = .error e) : uhVal tab Tp qp t = 0 := by
  simp [uhVal, h]

omit [IsStrictOrderedRing α] in
/-- **Self-similarity**: every NRCS unit hydrograph is the same dimensionless curve, stretched in
time by `Tp` and in discharge by `qp`: `q(t) = qp · q₁(t / Tp)`, where `q₁` is the curve with
`Tp = 1` and `qp = 1`. -/
theorem uhVal_scale (tab : List (α × α)) (Tp qp t : α) :
    uhVal tab Tp qp t = qp * uhVal tab 1 1 (t / Tp) := by
  unfold uhVal
  rw [div_one]
  split <;> simp

omit [IsStrictOrderedRing α] in
/-- **The ordinate is proportional to the peak discharge**: doubling `qp` (for example, doubling
the area or the runoff depth in `qp = 484 A Q / Tp`) doubles every ordinate. -/
theorem uhVal_mul_qp (tab : List (α × α)) (Tp qp c t : α) :
    uhVal tab Tp (c * qp) t = c * uhVal tab Tp qp t := by
  unfold uhVal
  split <;> simp [mul_assoc]

/-- **Every ordinate lies between `qp · a` and `qp · b`** when every tabulated ratio lies in
`[a, b]` with `a ≤ 0 ≤ b` (0 is allowed because the ordinate is 0 outside the table). -/
theorem uhVal_mem {a b : α} {tab : List (α × α)} (hX : StrictX tab)
    (hab : ∀ z ∈ tab, a ≤ z.2 ∧ z.2 ≤ b) (ha : a ≤ 0) (hb : 0 ≤ b) {Tp qp : α} (hqp : 0 ≤ qp)
    (t : α) : qp * a ≤ uhVal tab Tp qp t ∧ uhVal tab Tp qp t ≤ qp * b := by
  unfold uhVal
  split
  · rename_i r hr
    rcases tab with _ | ⟨p, _ | ⟨q, r'⟩⟩
    · simp [lookup] at hr
    · simp [lookup] at hr
    · rw [lookup_eq_ok_iff] at hr
      have h := seg_mem_Icc hX hab hr.1 hr.2
      exact ⟨mul_le_mul_of_nonneg_left h.1 hqp, mul_le_mul_of_nonneg_left h.2 hqp⟩
  · exact ⟨mul_nonpos_of_nonneg_of_nonpos hqp ha, mul_nonneg hqp hb⟩

/-- **No negative ordinate**: if the tabulated ratios are never negative and `qp ≥ 0`, no
ordinate of the unit hydrograph is negative. -/
theorem uhVal_nonneg {tab : List (α × α)} (hX : StrictX tab) (h0 : ∀ z ∈ tab, 0 ≤ z.2 ∧ z.2 ≤ 1)
    {Tp qp : α} (hqp : 0 ≤ qp) (t : α) : 0 ≤ uhVal tab Tp qp t := by
  simpa using (uhVal_mem hX h0 le_rfl zero_le_one hqp t).1

/-- **No ordinate above the peak discharge**: if the tabulated ratios lie in `[0, 1]`, every
ordinate lies in `[0, qp]`. -/
theorem uhVal_le_qp {tab : List (α × α)} (hX : StrictX tab) (h0 : ∀ z ∈ tab, 0 ≤ z.2 ∧ z.2 ≤ 1)
    {Tp qp : α} (hqp : 0 ≤ qp) (t : α) : uhVal tab Tp qp t ≤ qp := by
  simpa using (uhVal_mem hX h0 le_rfl zero_le_one hqp t).2

omit [IsStrictOrderedRing α] in
/-- **At the table's own times the ordinate is exact**: at `t = (t/Tp)ᵢ · Tp` the unit hydrograph
is `qp · (q/qp)ᵢ`, the tabulated ratio times the peak (NEH Table 16-2, column 4). -/
theorem uhVal_node {tab : List (α × α)} (hX : StrictX tab) (h2 : 2 ≤ tab.length) {z : α × α}
    (hz : z ∈ tab) {Tp : α} (hTp : 0 < Tp) (qp : α) : uhVal tab Tp qp (z.1 * Tp) = qp * z.2 := by
  rcases tab with _ | ⟨p, _ | ⟨q, r⟩⟩
  · simp at h2
  · simp at h2
  · apply uhVal_of_lookup
    rw [mul_div_assoc, div_self hTp.ne', mul_one, lookup_eq_ok_iff]
    refine ⟨?_, seg_node hX h2 hz⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact le_rfl
    · exact (StrictX.lt_of_mem hX z hz).le

omit [IsStrictOrderedRing α] in
/-- **After the table ends the ordinate is zero**: past the last tabulated time
(`t/Tp` beyond every row), `q(t) = 0`. -/
theorem uhVal_above {p q : α × α} {r : List (α × α)} {Tp qp t : α}
    (h : ∀ z ∈ p :: q :: r, z.1 < t / Tp) : uhVal (p :: q :: r) Tp qp t = 0 :=
  uhVal_of_lookup_error ((lookup_eq_above_iff p q r _).2
    ⟨(h p (List.mem_cons_self ..)).le, fun z hz => h z (List.mem_cons_of_mem _ hz)⟩)

omit [IsStrictOrderedRing α] in
/-- **Reading clipped at the end of the table.** If the table ends at a row `e` with value 0, then
for every time at or after the first row, `q(t) = qp · y`, where `y` is the table's reading at
`min(t/Tp, e)`: past the end, the curve stays at its final value 0. -/
theorem uhVal_eq_min {p q : α × α} {r : List (α × α)} (hX : StrictX (p :: q :: r))
    {e : α × α} (he : e ∈ p :: q :: r) (he0 : e.2 = 0) (hmax : ∀ z ∈ p :: q :: r, z.1 ≤ e.1)
    {Tp qp t : α} (ht : p.1 ≤ t / Tp) :
    ∃ y, seg (p :: q :: r) (min (t / Tp) e.1) = some y ∧ uhVal (p :: q :: r) Tp qp t = qp * y := by
  have hX' := List.isChain_cons_cons.1 hX
  have hq : q.1 ≤ e.1 := hmax q (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have heq : e ∈ q :: r := by
    rcases List.mem_cons.1 he with rfl | h
    · exact absurd hq (not_le.2 hX'.1)
    · exact h
  by_cases hx : t / Tp ≤ e.1
  · rw [min_eq_left hx]
    obtain ⟨y, hy⟩ := (lookup_ok_iff_mem p q r (t / Tp)).2 ⟨ht, e, heq, hx⟩
    exact ⟨y, ((lookup_eq_ok_iff p q r _ _).1 hy).2, uhVal_of_lookup hy⟩
  · rw [not_le] at hx
    rw [min_eq_right hx.le]
    refine ⟨0, ?_, ?_⟩
    · rw [← he0]; exact seg_node hX (by simp) he
    · rw [mul_zero]
      exact uhVal_above fun z hz => (hmax z hz).trans_lt hx

/-- **The unit hydrograph never changes faster than `K qp / Tp`** (Lipschitz): when no segment of
the dimensionless table is steeper than `K` and the table ends at 0, two ordinates at times
`t, t'` (at or after the first row) differ by at most `qp · K / Tp · |t − t'|`. So a reading
time that is off by `δ` hours changes an ordinate by at most `K qp δ / Tp`, and the curve has
no jumps, also where it reaches zero. -/
theorem uhVal_lipschitz {K : α} {p q : α × α} {r : List (α × α)} (hX : StrictX (p :: q :: r))
    (hK : SlopeLE K (p :: q :: r)) {e : α × α} (he : e ∈ p :: q :: r) (he0 : e.2 = 0)
    (hmax : ∀ z ∈ p :: q :: r, z.1 ≤ e.1) {Tp qp t t' : α} (hTp : 0 < Tp) (hqp : 0 ≤ qp)
    (ht : p.1 ≤ t / Tp) (ht' : p.1 ≤ t' / Tp) :
    |uhVal (p :: q :: r) Tp qp t - uhVal (p :: q :: r) Tp qp t'| ≤ qp * K / Tp * |t - t'| := by
  obtain ⟨y, hy, hv⟩ := uhVal_eq_min (qp := qp) hX he he0 hmax ht
  obtain ⟨y', hy', hv'⟩ := uhVal_eq_min (qp := qp) hX he he0 hmax ht'
  rw [hv, hv', ← mul_sub, abs_mul, abs_of_nonneg hqp]
  have h1 := seg_lipschitz hX hK hy hy'
  have h2 : |min (t / Tp) e.1 - min (t' / Tp) e.1| ≤ |t / Tp - t' / Tp| := by
    have := abs_min_sub_min_le_max (t / Tp) e.1 (t' / Tp) e.1
    rwa [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at this
  have hK0 : 0 ≤ K := by
    have := (List.isChain_cons_cons.1 hK).1
    have hd : 0 < q.1 - p.1 := sub_pos.2 (List.isChain_cons_cons.1 hX).1
    by_contra hc
    push Not at hc
    linarith [abs_nonneg (q.2 - p.2), mul_neg_of_neg_of_pos hc hd]
  have h3 : |t / Tp - t' / Tp| = |t - t'| / Tp := by
    rw [← sub_div, abs_div, abs_of_pos hTp]
  calc qp * |y - y'| ≤ qp * (K * |t - t'| / Tp) := by
        apply mul_le_mul_of_nonneg_left _ hqp
        calc |y - y'| ≤ K * |min (t / Tp) e.1 - min (t' / Tp) e.1| := h1
          _ ≤ K * |t / Tp - t' / Tp| := mul_le_mul_of_nonneg_left h2 hK0
          _ = K * |t - t'| / Tp := by rw [h3, mul_div_assoc]
    _ = qp * K / Tp * |t - t'| := by ring

/-! ## The ordinates at the routing time step -/

omit [IsStrictOrderedRing α] in
/-- **What a successful run means**: `Tp > 0`, `Δt > 0`, the table has at least two rows and
starts at or before `t = 0`, and the result is `q(0), q(Δt), …, q((n−1)Δt)`. -/
theorem uhOrdinates_ok {tab : List (α × α)} {Tp qp dt : α} {n : ℕ} {l : List α}
    (h : uhOrdinates tab Tp qp dt n = .ok l) :
    0 < Tp ∧ 0 < dt ∧ (∃ p q r, tab = p :: q :: r ∧ p.1 ≤ 0) ∧
      l = (List.range n).map fun k : ℕ => uhVal tab Tp qp ((k : α) * dt) := by
  unfold uhOrdinates at h
  split_ifs at h with h1 h2
  rcases tab with _ | ⟨p, _ | ⟨q, r⟩⟩
  · simp at h
  · simp at h
  · simp only at h
    split_ifs at h with h3
    simp only [Except.ok.injEq] at h
    exact ⟨h1, h2, ⟨p, q, r, rfl, h3⟩, h.symm⟩

omit [IsStrictOrderedRing α] in
/-- **The run succeeds on good input**: with `Tp > 0`, `Δt > 0` and a table of at least two rows
starting at or before `t = 0`, the ordinates are computed. -/
theorem uhOrdinates_eq {p q : α × α} {r : List (α × α)} {Tp qp dt : α} (n : ℕ)
    (hTp : 0 < Tp) (hdt : 0 < dt) (hp : p.1 ≤ 0) :
    uhOrdinates (p :: q :: r) Tp qp dt n =
      .ok ((List.range n).map fun k : ℕ => uhVal (p :: q :: r) Tp qp ((k : α) * dt)) := by
  simp [uhOrdinates, hTp, hdt, hp]

omit [IsStrictOrderedRing α] in
/-- The run gives `n` ordinates, and ordinate `k` is `q(kΔt)`. -/
theorem uhOrdinates_getD {tab : List (α × α)} {Tp qp dt : α} {n : ℕ} {l : List α}
    (h : uhOrdinates tab Tp qp dt n = .ok l) :
    l.length = n ∧ ∀ k < n, l.getD k 0 = uhVal tab Tp qp ((k : α) * dt) := by
  obtain ⟨-, -, -, rfl⟩ := uhOrdinates_ok h
  refine ⟨by simp, fun k hk => ?_⟩
  simp [List.getD_eq_getElem?_getD, hk]

/-- **Every computed ordinate lies in `[0, qp]`** when the tabulated ratios lie in `[0, 1]` and
`qp ≥ 0`. -/
theorem uhOrdinates_mem {tab : List (α × α)} (hX : StrictX tab)
    (h01 : ∀ z ∈ tab, 0 ≤ z.2 ∧ z.2 ≤ 1) {Tp qp dt : α} (hqp : 0 ≤ qp) {n : ℕ} {l : List α}
    (h : uhOrdinates tab Tp qp dt n = .ok l) : ∀ v ∈ l, 0 ≤ v ∧ v ≤ qp := by
  obtain ⟨-, -, -, rfl⟩ := uhOrdinates_ok h
  intro v hv
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hv
  exact ⟨uhVal_nonneg hX h01 hqp _, uhVal_le_qp hX h01 hqp _⟩

end Field

/-! ## Exact fractions are real numbers -/

/-- A table row of fractions, read as real numbers. -/
def castRow (z : ℚ × ℚ) : ℝ × ℝ := ((z.1 : ℝ), (z.2 : ℝ))

/-- Reading a table commutes with turning fractions into real numbers. -/
theorem seg_cast (t : List (ℚ × ℚ)) (x : ℚ) :
    (seg t x).map (fun y : ℚ => (y : ℝ)) = seg (t.map castRow) (x : ℝ) := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    cases t with
    | nil => rfl
    | cons q r =>
      rw [List.map_cons, List.map_cons, seg_cons_cons, seg_cons_cons]
      simp only [castRow, Rat.cast_le]
      split_ifs
      · simp [lerp]
      · simpa [castRow] using ih

/-- The lookup commutes with turning fractions into real numbers. -/
theorem lookup_cast (t : List (ℚ × ℚ)) (x : ℚ) :
    lookup (t.map castRow) (x : ℝ) = (lookup t x).map (fun y : ℚ => (y : ℝ)) := by
  rcases t with _ | ⟨p, _ | ⟨q, r⟩⟩
  · rfl
  · rfl
  · have hs := seg_cast (p :: q :: r) x
    simp only [List.map_cons, castRow] at hs
    simp only [List.map_cons, lookup_cons_cons, le_refl, not_true_eq_false, ite_false, castRow,
      Rat.cast_lt]
    split_ifs
    · rfl
    · rw [← hs]
      cases seg (p :: q :: r) x <;> rfl

/-- **The fraction value is the real value**: an ordinate computed over exact fractions, read as a
real number, is the ordinate of the same table over the real numbers. So every theorem proved over
`ℝ` applies to the numbers computed over `ℚ`, with no rounding in between. -/
theorem uhVal_cast (tab : List (ℚ × ℚ)) (Tp qp t : ℚ) :
    ((uhVal tab Tp qp t : ℚ) : ℝ) = uhVal (tab.map castRow) (Tp : ℝ) (qp : ℝ) (t : ℝ) := by
  unfold uhVal
  rw [← Rat.cast_div, lookup_cast]
  cases lookup tab (t / Tp) <;> simp [Except.map]

/-- Over `ℝ`, `tpOf` is Module 3's time to peak `ΔD/2 + 0.6 Tc`. -/
theorem tpOf_real (dD Tc : ℝ) : tpOf dD Tc = UH.timeToPeakTc dD Tc := by
  rw [tpOf, UH.timeToPeakTc_eq]; ring

/-- Over `ℝ`, `qpOf` with `PRF = 484` is Module 3's peak discharge `484 A Q / Tp`. -/
theorem qpOf_real (A Q Tp : ℝ) : qpOf 484 A Q Tp = UH.peak484 A Q Tp := rfl

/-! ## The NRCS dimensionless unit hydrograph (NEH 630 Table 16-2) -/

/-- **NEH 630 Table 16-2, columns 1 and 3**: rows `(t/Tp, q/qp)` at `t/Tp = 0, 0.1, …, 5.0`. The
ratios are Module 3's `UH.duhRatios`, so this is the same table, not a second copy. -/
def nehDUH : List (ℚ × ℚ) := ((List.range 51).map fun i : ℕ => (i / 10 : ℚ)).zip UH.duhRatios

/-- **The NRCS table is a valid dimensionless unit hydrograph**: 51 rows; times rise strictly from
`(0, 0)` to `(5, 0)`; every ratio lies in `[0, 1]`; the peak row is `(1, 1)`; and the steepest
segment has slope `1.9`, on the rising limb (from `0.47` at `0.5 Tp` to `0.66` at `0.6 Tp`; the
steepest part of the recession, `0.68` to `0.56` from `1.5` to `1.6 Tp`, has slope `1.2`). -/
theorem neh_table :
    nehDUH.length = 51 ∧ StrictX nehDUH ∧ nehDUH.head? = some (0, 0) ∧
      nehDUH.getLast? = some (5, 0) ∧ (∀ z ∈ nehDUH, 0 ≤ z.2 ∧ z.2 ≤ 1) ∧
      ((1 : ℚ), (1 : ℚ)) ∈ nehDUH ∧ maxSlope nehDUH = 19 / 10 := by
  unfold StrictX
  decide +kernel

/-- The table as rows of real numbers. -/
noncomputable def nehDUHR : List (ℝ × ℝ) := nehDUH.map castRow

/-- The NRCS table read over `ℝ` has the same properties: times rise strictly, ratios lie in
`[0, 1]`, the peak row is `(1, 1)`, the last row `(5, 0)` is the latest, and no segment is steeper
than `1.9`. -/
theorem nehR_table :
    StrictX nehDUHR ∧ (∀ z ∈ nehDUHR, 0 ≤ z.2 ∧ z.2 ≤ 1) ∧ ((1 : ℝ), (1 : ℝ)) ∈ nehDUHR ∧
      ((5 : ℝ), (0 : ℝ)) ∈ nehDUHR ∧ (∀ z ∈ nehDUHR, z.1 ≤ 5) ∧ SlopeLE (19 / 10 : ℝ) nehDUHR := by
  obtain ⟨-, hX, -, hlast, h01, h11, hK⟩ := neh_table
  have h5 : ((5 : ℚ), (0 : ℚ)) ∈ nehDUH := List.mem_of_getLast? hlast
  have hle5 : ∀ z ∈ nehDUH, z.1 ≤ 5 := by unfold nehDUH; decide +kernel
  have hS : SlopeLE (19 / 10 : ℚ) nehDUH := hK ▸ slopeLE_maxSlope hX
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [nehDUHR, StrictX, List.isChain_map, castRow] using hX
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    have := h01 w hw
    simp only [castRow]
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  · exact List.mem_map.2 ⟨_, h11, by simp [castRow]⟩
  · exact List.mem_map.2 ⟨_, h5, by simp [castRow]⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    simp only [castRow]
    exact_mod_cast hle5 w hw
  · unfold SlopeLE at hS ⊢
    rw [nehDUHR, List.isChain_map]
    refine hS.imp fun a b h => ?_
    have := (Rat.cast_le (K := ℝ)).2 h
    push_cast at this
    simpa [castRow] using this

/-- The first two rows of the NRCS table (so the table can be read). -/
theorem nehDUHR_eq : ∃ r, nehDUHR = ((0 : ℝ), (0 : ℝ)) :: ((1 / 10 : ℝ), (3 / 100 : ℝ)) :: r := by
  refine ⟨(nehDUH.drop 2).map castRow, ?_⟩
  have : nehDUH = ((0 : ℚ), (0 : ℚ)) :: ((1 / 10 : ℚ), (3 / 100 : ℚ)) :: nehDUH.drop 2 := by
    decide +kernel
  rw [nehDUHR, this]
  simp [castRow]

/-- **The NRCS unit hydrograph peaks at exactly `qp`, at `t = Tp`.** -/
theorem neh_peak {Tp : ℝ} (hTp : 0 < Tp) (qp : ℝ) : uhVal nehDUHR Tp qp Tp = qp := by
  have h := uhVal_node nehR_table.1 (by simp [nehDUHR, neh_table.1]) nehR_table.2.2.1 hTp qp
  simpa using h

/-- **No NRCS unit hydrograph ordinate is negative or above `qp`.** -/
theorem neh_bounds {Tp qp : ℝ} (hqp : 0 ≤ qp) (t : ℝ) :
    0 ≤ uhVal nehDUHR Tp qp t ∧ uhVal nehDUHR Tp qp t ≤ qp :=
  ⟨uhVal_nonneg nehR_table.1 nehR_table.2.1 hqp t, uhVal_le_qp nehR_table.1 nehR_table.2.1 hqp t⟩

/-- **The NRCS unit hydrograph is zero from `t = 5 Tp` on** (strictly after the last row). -/
theorem neh_zero_after {Tp qp t : ℝ} (hTp : 0 < Tp) (ht : 5 * Tp < t) :
    uhVal nehDUHR Tp qp t = 0 := by
  obtain ⟨r, hr⟩ := nehDUHR_eq
  have hle5 := nehR_table.2.2.2.2.1
  have hlt : 5 < t / Tp := by rw [lt_div_iff₀ hTp]; linarith
  rw [hr] at hle5 ⊢
  exact uhVal_above fun z hz => (hle5 z hz).trans_lt hlt

/-- **The NRCS unit hydrograph changes by at most `1.9 qp / Tp` per hour**: for any times
`t, t' ≥ 0`, `|q(t) − q(t')| ≤ 1.9 · qp / Tp · |t − t'|`. A reading time that is off by `δ`
hours changes an ordinate by at most `1.9 qp δ / Tp`. -/
theorem neh_lipschitz {Tp qp t t' : ℝ} (hTp : 0 < Tp) (hqp : 0 ≤ qp) (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    |uhVal nehDUHR Tp qp t - uhVal nehDUHR Tp qp t'| ≤ qp * (19 / 10) / Tp * |t - t'| := by
  obtain ⟨r, hr⟩ := nehDUHR_eq
  obtain ⟨hX, -, -, h5, hle5, hK⟩ := nehR_table
  rw [hr] at hX h5 hK hle5 ⊢
  exact uhVal_lipschitz (e := (5, 0)) hX hK h5 rfl hle5 hTp hqp (div_nonneg ht hTp.le)
    (div_nonneg ht' hTp.le)

/-! ## Check: NEH 630 Example 16-1, Table 16-4(a) -/

/-- Example 16-1: `Tp = 0.3/2 + 0.6 × 2.3 = 1.53` h (`ΔD = 0.3` h, `Tc = 2.3` h). -/
def ex161Tp : ℚ := tpOf (3 / 10) (23 / 10)

/-- Example 16-1: `qp = 484 × 4.6 × 1 / 1.53` ft³/s (one inch of runoff from 4.6 mi²). -/
def ex161qp : ℚ := qpOf 484 (46 / 10) 1 ex161Tp

/-- `Tp = 1.53` h and `qp = 222640/153 = 1455.16…` ft³/s (NEH prints 1,455). These are, as real
numbers, Module 3's `timeToPeakTc 0.3 2.3` and `peak484 4.6 1 1.53`. -/
theorem ex161_Tp_qp : ex161Tp = 153 / 100 ∧ ex161qp = 222640 / 153 ∧
    (ex161Tp : ℝ) = UH.timeToPeakTc 0.3 2.3 ∧ (ex161qp : ℝ) = UH.peak484 4.6 1 1.53 := by
  have h1 : ex161Tp = 153 / 100 := by norm_num [ex161Tp, tpOf]
  have h2 : ex161qp = 222640 / 153 := by rw [ex161qp, qpOf, h1]; norm_num
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h1, UH.timeToPeakTc_eq]; norm_num
  · rw [h2, UH.peak484]; norm_num

/-- The computed unit hydrograph of Example 16-1 at `0, 0.3, …, 7.8` h (27 ordinates, ft³/s). -/
def ex161UH : List ℚ := (List.range 27).map fun k : ℕ => uhVal nehDUH ex161Tp ex161qp (k * (3 / 10))

/-- **The chain's run on Example 16-1 succeeds** and gives these 27 ordinates. -/
theorem ex161_run : uhOrdinates nehDUH ex161Tp ex161qp (3 / 10) 27 = .ok ex161UH := by
  have : nehDUH = ((0 : ℚ), (0 : ℚ)) :: ((1 / 10 : ℚ), (3 / 100 : ℚ)) :: nehDUH.drop 2 := by
    decide +kernel
  rw [ex161UH, this, uhOrdinates_eq _ (by rw [ex161_Tp_qp.1]; norm_num) (by norm_num) le_rfl]

/-- **Against Table 16-4(a), column 2**: every computed ordinate is within 4.9 ft³/s of the
printed one (at most 0.34 % of the peak). The largest difference is at 0.9 h: 927.88 computed,
923 printed. -/
theorem ex161_close :
    (∀ k < 27, |ex161UH.getD k 0 - (UH.uhList.getD k 0 : ℚ)| < 49 / 10) ∧
      487 / 100 < |ex161UH.getD 3 0 - 923| := by
  have h : ((List.range 27).all fun k =>
      decide (|ex161UH.getD k 0 - (UH.uhList.getD k 0 : ℚ)| < 49 / 10)) = true := by
    decide +kernel
  refine ⟨fun k hk => ?_, by decide +kernel⟩
  simpa using List.all_eq_true.1 h k (List.mem_range.2 hk)

/-- **Rounded to whole ft³/s**, the computed ordinates are these. They equal the printed ones at
15 of the 27 times (0, 3.0, 3.3, 3.9, 4.2, 4.8 h and every time from 5.4 h on). Of the other 12,
eight differ by 2 to 5 ft³/s, all between 0.3 and 2.7 h (rise, peak, start of the recession, where
a straight line between the rows of Table 16-2 cuts the corner of the curve), and four by
1 ft³/s. -/
theorem ex161_round :
    ex161UH.map round = [0, 142, 437, 928, 1328, 1452, 1374, 1167, 870, 603, 436, 324, 234, 171,
      124, 89, 65, 48, 35, 25, 18, 14, 11, 7, 4, 1, 0] ∧
    ((List.range 27).filter fun k => round (ex161UH.getD k 0) = (UH.uhList.getD k 0 : ℤ)) =
      [0, 10, 11, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26] := by
  decide +kernel

/-- **Sum of the ordinates (NEH step 3)**: the computed ordinates add up to between 9,907.8 and
9,907.9 ft³/s, against the printed 9,914 (0.06 % less). -/
theorem ex161_sum : 9907.8 < ex161UH.sum ∧ ex161UH.sum < 9907.9 ∧
    (UH.uhList.map (fun n : ℕ => (n : ℚ))).sum = 9914 := by
  decide +kernel

/-- **The largest computed ordinate is at 1.5 h**: 1,452.31 ft³/s, below the true peak `qp` =
1,455.16 ft³/s, which falls at `Tp = 1.53` h, between two 0.3-h steps. The handbook prints 1,455
(that is, `qp`) at 1.5 h. -/
theorem ex161_peak : (∀ k < 27, ex161UH.getD k 0 ≤ ex161UH.getD 5 0) ∧
    1452.31 < ex161UH.getD 5 0 ∧ ex161UH.getD 5 0 < 1452.32 ∧ ex161UH.getD 5 0 < ex161qp := by
  have h : ((List.range 27).all fun k => decide (ex161UH.getD k 0 ≤ ex161UH.getD 5 0)) = true := by
    decide +kernel
  refine ⟨fun k hk => by simpa using List.all_eq_true.1 h k (List.mem_range.2 hk), ?_⟩
  decide +kernel

/-- The ordinates read as real numbers (for Module 3's convolution and volume). -/
noncomputable def ex161UHR (k : ℕ) : ℝ := (ex161UH.getD k 0 : ℝ)

/-- Each real ordinate is the unit hydrograph of the real table at `t = 0.3 k`, with Module 3's
`Tp` and `qp`: the fraction values are exactly the real ones. -/
theorem ex161UHR_eq {k : ℕ} (hk : k < 27) :
    ex161UHR k = uhVal nehDUHR (UH.timeToPeakTc 0.3 2.3) (UH.peak484 4.6 1 1.53) (k * 0.3) := by
  rw [ex161UHR, ← ex161_Tp_qp.2.2.1, ← ex161_Tp_qp.2.2.2, nehDUHR,
    show ((k : ℝ) * 0.3) = (((k : ℚ) * (3 / 10) : ℚ) : ℝ) by push_cast; norm_num, ← uhVal_cast]
  simp [ex161UH, List.getD_eq_getElem?_getD, hk]

/-- A sum of real ordinates is the real value of the sum of fraction ordinates. -/
theorem sum_range_getD_cast (l : List ℚ) :
    ∑ k ∈ Finset.range l.length, ((l.getD k 0 : ℚ) : ℝ) = ((l.sum : ℚ) : ℝ) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, Rat.cast_add, add_comm]
    simpa using ih

/-- **Volume check (NEH step 3)**, with Module 3's `volume`: the computed unit hydrograph holds
between 2,972.3 and 2,972.4 ft³/s·h, against the exact one-inch volume `645.33 × 4.6 = 2,968.53`;
it is 0.13 % too large. The printed ordinates hold `9914 × 0.3 = 2,974.2`, 0.19 % too large
(`UH.example161_uh_volume`). The excess comes from the table itself, whose area is `1.33595`
instead of `4/3` (Module 3, `UH.prf_table`). -/
theorem ex161_volume :
    2972.3 < UH.volume 0.3 ex161UHR 27 ∧ UH.volume 0.3 ex161UHR 27 < 2972.4 ∧
      UH.volume 0.3 ex161UHR 27 - UH.convFactor * 4.6 < 0.0013 * (UH.convFactor * 4.6) ∧
      UH.volume 0.3 ex161UHR 27 < UH.volume 0.3 UH.uhEx 27 := by
  have hlen : ex161UH.length = 27 := by simp [ex161UH]
  have hs : ∑ k ∈ Finset.range 27, ex161UHR k = ((ex161UH.sum : ℚ) : ℝ) := by
    rw [← sum_range_getD_cast, hlen]; rfl
  have hsum := ex161_sum
  generalize ex161UH.sum = S at hsum hs
  have h1 : (9907.8 : ℝ) < (S : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).2 hsum.1; norm_num at this; linarith
  have h2 : (S : ℝ) < 9907.9 := by
    have := (Rat.cast_lt (K := ℝ)).2 hsum.2.1; norm_num at this; linarith
  have h3 := UH.example161_uh_volume.1
  simp only [UH.volume] at h3 ⊢
  rw [hs, UH.convFactor_eq]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end Chain
