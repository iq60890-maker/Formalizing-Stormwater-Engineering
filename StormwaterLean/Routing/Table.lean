/-
Routing — Step 5: tables of stage, storage and discharge; straight-line interpolation and its
inverse (Stage A, gap 5).

Source: USDA-NRCS, National Engineering Handbook Part 630, Chapter 17, Flood Routing
        (210-VI-NEH, Amend. 69, April 2014): Examples 17-1 and 17-2 give the working curve and
        the elevation–discharge–storage relation as tables (Tables 17-5 and 17-11) and read
        values between rows by straight-line interpolation (`Routing.interp`, `Example.lean`).

A table is a list of rows `(x₀, y₀), (x₁, y₁), …, (xₙ, yₙ)`, for example (elevation, storage).
Between rows `i` and `i + 1` the value is read on the straight line through the two rows:

  f(x) = yᵢ + (x − xᵢ)/(xᵢ₊₁ − xᵢ) · (yᵢ₊₁ − yᵢ).

The code is written once for any number type with `+ − × ÷` and comparisons, so the same
definitions run over exact fractions `ℚ` (where every theorem below applies), over `ℝ` (the
theory) and over `Float` (fast, but no theorem here transfers to it: Float rounding is not field
arithmetic).

Main results: a table check that names the first bad row instead of returning a number; a lookup
that answers "below the table" or "above the table" instead of a number outside the data (the
older `interp` returns 0 above the table); the interpolated curve passes through every row, rises
when the column rises (strictly when the column rises strictly), lies between neighbouring rows,
never changes faster than the steepest segment (so it is continuous); swapping the two columns
gives the exact inverse, so for a strictly rising table each storage has exactly one stage; and
on the handbook's tables the new lookup gives exactly the numbers of `interp`.

Units: those of the table.
-/
import StormwaterLean.Routing.Example
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

namespace Routing

namespace Table

variable {α β : Type*}

/-! ## Definitions (any number type) -/

/-- **Straight-line interpolation** between rows `(x₀, y₀)` and `(x₁, y₁)`:
`y₀ + (x − x₀)/(x₁ − x₀) · (y₁ − y₀)`. -/
def lerp [Add α] [Sub α] [Mul α] [Div α] (x₀ y₀ x₁ y₁ x : α) : α :=
  y₀ + (x - x₀) / (x₁ - x₀) * (y₁ - y₀)

/-- **Reading a table**: the value at `x` on the first segment whose right end is at or beyond
`x`; `none` when `x` lies beyond every row. Below the first row it continues the first segment,
so `lookup` (below) checks that end separately. -/
def seg [Add α] [Sub α] [Mul α] [Div α] [LE α] [DecidableLE α] :
    List (α × α) → α → Option α
  | [], _ => none
  | p :: t, x =>
    match t with
    | q :: _ => if x ≤ q.1 then some (lerp p.1 p.2 q.1 q.2 x) else seg t x
    | [] => none

/-- Why a table could not be read at a level. -/
inductive LookupError
  /-- The table has fewer than two rows, so there is no segment to read. -/
  | tooFewRows
  /-- The level is below the first row. -/
  | belowTable
  /-- The level is above the last row (for a pond: water above the data, e.g. overtopping). -/
  | aboveTable
  /-- The level is not comparable with itself (`x ≤ x` fails). This never happens for real or
  rational numbers; it catches a Float `NaN`, which would otherwise read as "above the table". -/
  | notANumber
  deriving Repr, DecidableEq

/-- **Table lookup with explicit failure**: the interpolated value when `x` lies between the first
and last rows, otherwise the reason it cannot be read. Never a number outside the data. -/
def lookup [Add α] [Sub α] [Mul α] [Div α] [LE α] [DecidableLE α] [LT α] [DecidableLT α]
    (t : List (α × α)) (x : α) : Except LookupError α :=
  match t with
  | p :: _ :: _ =>
    if ¬ x ≤ x then .error .notANumber
    else if x < p.1 then .error .belowTable
    else match seg t x with
      | some y => .ok y
      | none => .error .aboveTable
  | _ => .error .tooFewRows

/-- Why a table was rejected. Rows are counted from 0. -/
inductive TableError
  /-- The two columns have different lengths. -/
  | lengthMismatch (nx ny : ℕ)
  /-- Fewer than two rows. -/
  | tooFewRows
  /-- Row `i + 1` does not lie strictly above row `i` (a repeated or decreasing level). -/
  | notIncreasing (i : ℕ)
  /-- The value column falls from row `i` to row `i + 1`. -/
  | decreasing (i : ℕ)
  deriving Repr, DecidableEq

/-- The first position `i` (counting from `start`) where neighbouring entries `l[i], l[i+1]`
fail the test `r`; `none` if every neighbouring pair passes. -/
def firstBreak (r : β → β → Bool) : List β → ℕ → Option ℕ
  | [], _ => none
  | a :: t, i =>
    match t with
    | b :: _ => if r a b then firstBreak r t (i + 1) else some i
    | [] => none

/-- **Table check**: pairs up an elevation column and a value column, or names the first defect:
unequal lengths, fewer than two rows, a level that does not rise, or a value that falls. -/
def validate [LE α] [DecidableLE α] [LT α] [DecidableLT α] (xs ys : List α) :
    Except TableError (List (α × α)) :=
  if xs.length ≠ ys.length then .error (.lengthMismatch xs.length ys.length)
  else if xs.length < 2 then .error .tooFewRows
  else match firstBreak (fun p q => decide (p.1 < q.1)) (xs.zip ys) 0 with
    | some i => .error (.notIncreasing i)
    | none =>
      match firstBreak (fun p q => decide (p.2 ≤ q.2)) (xs.zip ys) 0 with
      | some i => .error (.decreasing i)
      | none => .ok (xs.zip ys)

/-- Levels rise strictly from row to row. -/
def StrictX [LT α] (t : List (α × α)) : Prop := t.IsChain fun p q => p.1 < q.1

/-- Values never fall from row to row. -/
def MonoY [LE α] (t : List (α × α)) : Prop := t.IsChain fun p q => p.2 ≤ q.2

/-- Values rise strictly from row to row. -/
def StrictY [LT α] (t : List (α × α)) : Prop := t.IsChain fun p q => p.2 < q.2

/-- No segment is steeper than `K`: `|yᵢ₊₁ − yᵢ| ≤ K (xᵢ₊₁ − xᵢ)`. -/
def SlopeLE [Field α] [LinearOrder α] (K : α) (t : List (α × α)) : Prop :=
  t.IsChain fun p q => |q.2 - p.2| ≤ K * (q.1 - p.1)

/-- The steepest segment of a table, `max |yᵢ₊₁ − yᵢ| / (xᵢ₊₁ − xᵢ)` (0 for fewer than two
rows). -/
def maxSlope [Field α] [LinearOrder α] : List (α × α) → α
  | [] => 0
  | p :: t =>
    match t with
    | q :: _ => max (|q.2 - p.2| / (q.1 - p.1)) (maxSlope t)
    | [] => 0

/-! ## Basic facts -/

/-- Reading a table of two or more rows: first segment, or the rest of the table. -/
theorem seg_cons_cons [Add α] [Sub α] [Mul α] [Div α] [LE α] [DecidableLE α]
    (p q : α × α) (r : List (α × α)) (x : α) :
    seg (p :: q :: r) x = if x ≤ q.1 then some (lerp p.1 p.2 q.1 q.2 x) else seg (q :: r) x :=
  rfl

/-- A one-row table cannot be read. -/
@[simp] theorem seg_single [Add α] [Sub α] [Mul α] [Div α] [LE α] [DecidableLE α]
    (p : α × α) (x : α) : seg [p] x = none := rfl

/-- The empty table cannot be read. -/
@[simp] theorem seg_nil [Add α] [Sub α] [Mul α] [Div α] [LE α] [DecidableLE α] (x : α) :
    seg ([] : List (α × α)) x = none := rfl

/-- The lookup of a table of two or more rows: below the first row, or the reading. -/
theorem lookup_cons_cons [Add α] [Sub α] [Mul α] [Div α] [LE α] [DecidableLE α] [LT α]
    [DecidableLT α] (p q : α × α) (r : List (α × α)) (x : α) :
    lookup (p :: q :: r) x =
      if ¬ x ≤ x then .error .notANumber
      else if x < p.1 then .error .belowTable
      else match seg (p :: q :: r) x with
        | some y => .ok y
        | none => .error .aboveTable :=
  rfl

/-- **A table can be read at `x` exactly when some row after the first lies at or above `x`.** -/
theorem seg_isSome_iff [Add α] [Sub α] [Mul α] [Div α] [LinearOrder α] (p : α × α)
    (t : List (α × α)) (x : α) : (seg (p :: t) x).isSome ↔ ∃ z ∈ t, x ≤ z.1 := by
  induction t generalizing p with
  | nil => simp
  | cons q r ih =>
    rw [seg_cons_cons]
    split_ifs with h
    · simp only [Option.isSome_some, true_iff]
      exact ⟨q, List.mem_cons_self .., h⟩
    · rw [ih q]
      constructor
      · rintro ⟨z, hz, hxz⟩; exact ⟨z, List.mem_cons_of_mem _ hz, hxz⟩
      · rintro ⟨z, hz, hxz⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact absurd hxz h
        · exact ⟨z, hz, hxz⟩

/-- `seg` returns nothing exactly when `x` lies above every row after the first. -/
theorem seg_eq_none_iff [Add α] [Sub α] [Mul α] [Div α] [LinearOrder α] (p : α × α)
    (t : List (α × α)) (x : α) : seg (p :: t) x = none ↔ ∀ z ∈ t, z.1 < x := by
  rw [← Option.not_isSome_iff_eq_none, seg_isSome_iff]
  push Not; rfl

/-- **Below the table**: the lookup refuses exactly when `x` is below the first row. -/
theorem lookup_eq_below_iff [Add α] [Sub α] [Mul α] [Div α] [LinearOrder α] (p q : α × α)
    (r : List (α × α)) (x : α) :
    lookup (p :: q :: r) x = .error .belowTable ↔ x < p.1 := by
  rw [lookup_cons_cons, ite_eq_right (not_not.2 le_rfl)]
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]
    split <;> simp

/-- **Above the table**: the lookup refuses exactly when `x` is at or above the first row and
above every later row. -/
theorem lookup_eq_above_iff [Add α] [Sub α] [Mul α] [Div α] [LinearOrder α] (p q : α × α)
    (r : List (α × α)) (x : α) :
    lookup (p :: q :: r) x = .error .aboveTable ↔ p.1 ≤ x ∧ ∀ z ∈ q :: r, z.1 < x := by
  rw [lookup_cons_cons, ite_eq_right (not_not.2 le_rfl), ← seg_eq_none_iff p]
  split_ifs with h
  · simp [not_le.2 h]
  · rw [not_lt] at h
    simp only [h, true_and]
    split <;> simp_all

/-- **Inside the table**: the lookup succeeds exactly when `x` lies between the first row and
some later row, and its value is then the interpolated reading. -/
theorem lookup_eq_ok_iff [Add α] [Sub α] [Mul α] [Div α] [LinearOrder α] (p q : α × α)
    (r : List (α × α)) (x y : α) :
    lookup (p :: q :: r) x = .ok y ↔ p.1 ≤ x ∧ seg (p :: q :: r) x = some y := by
  rw [lookup_cons_cons, ite_eq_right (not_not.2 le_rfl)]
  split_ifs with h
  · simp [not_le.2 h]
  · rw [not_lt] at h
    simp only [h, true_and]
    split <;> simp_all

/-- A successful lookup has a reading inside the table range. -/
theorem lookup_ok_iff_mem [Add α] [Sub α] [Mul α] [Div α] [LinearOrder α] (p q : α × α)
    (r : List (α × α)) (x : α) :
    (∃ y, lookup (p :: q :: r) x = .ok y) ↔ p.1 ≤ x ∧ ∃ z ∈ q :: r, x ≤ z.1 := by
  simp only [lookup_eq_ok_iff, ← seg_isSome_iff p, Option.isSome_iff_exists]
  constructor
  · rintro ⟨y, h1, h2⟩; exact ⟨h1, y, h2⟩
  · rintro ⟨h1, y, h2⟩; exact ⟨y, h1, h2⟩

/-! ## The table check -/

/-- The check `firstBreak` finds nothing exactly when every neighbouring pair passes. -/
theorem firstBreak_eq_none_iff (r : β → β → Bool) (l : List β) (i : ℕ) :
    firstBreak r l i = none ↔ l.IsChain fun a b => r a b = true := by
  induction l generalizing i with
  | nil => simp [firstBreak]
  | cons a t ih =>
    cases t with
    | nil => simp [firstBreak]
    | cons b u =>
      rw [show firstBreak r (a :: b :: u) i =
          if r a b then firstBreak r (b :: u) (i + 1) else some i from rfl,
        List.isChain_cons_cons]
      split_ifs with h
      · rw [ih]; simp [h]
      · simp [h]

/-- **What a passed check guarantees**: if `validate` accepts two columns, the table is the
paired columns, has at least two rows, its levels rise strictly and its values never fall. -/
theorem validate_ok [LinearOrder α] {xs ys : List α} {t : List (α × α)}
    (h : validate xs ys = .ok t) :
    t = xs.zip ys ∧ xs.length = ys.length ∧ 2 ≤ t.length ∧ StrictX t ∧ MonoY t := by
  unfold validate at h
  split_ifs at h with h1 h2
  split at h
  · simp at h
  · rename_i hx
    split at h
    · simp at h
    · rename_i hy
      simp only [Except.ok.injEq] at h
      subst h
      push Not at h1 h2
      refine ⟨rfl, h1, by simp [List.length_zip]; omega, ?_, ?_⟩
      · have := (firstBreak_eq_none_iff _ _ _).1 hx
        simpa [StrictX] using this
      · have := (firstBreak_eq_none_iff _ _ _).1 hy
        simpa [MonoY] using this

/-! ## Facts about the row order -/

section Order

variable [Preorder α]

/-- In a table with strictly rising levels, every row after the first lies above the first. -/
theorem StrictX.lt_of_mem {p : α × α} {r : List (α × α)} (h : StrictX (p :: r)) :
    ∀ z ∈ r, p.1 < z.1 := by
  induction r generalizing p with
  | nil => simp
  | cons q r ih =>
    simp only [StrictX, List.isChain_cons_cons] at h
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h.1
    · exact h.1.trans (ih h.2 z hz)

/-- The tail of a table with strictly rising levels also has strictly rising levels. -/
theorem StrictX.tail {p : α × α} {r : List (α × α)} (h : StrictX (p :: r)) : StrictX r := by
  cases r with
  | nil => exact List.IsChain.nil
  | cons q r => exact ((List.isChain_cons_cons).1 h).2

/-- The tail of a table whose values never fall also has values that never fall. -/
theorem MonoY.tail {p : α × α} {r : List (α × α)} (h : MonoY (p :: r)) : MonoY r := by
  cases r with
  | nil => exact List.IsChain.nil
  | cons q r => exact ((List.isChain_cons_cons).1 h).2

/-- The tail of a table with strictly rising values also has strictly rising values. -/
theorem StrictY.tail {p : α × α} {r : List (α × α)} (h : StrictY (p :: r)) : StrictY r := by
  cases r with
  | nil => exact List.IsChain.nil
  | cons q r => exact ((List.isChain_cons_cons).1 h).2

/-- Strictly rising values never fall. -/
theorem StrictY.monoY {t : List (α × α)} (h : StrictY t) : MonoY t :=
  List.IsChain.imp (fun _ _ h => h.le) h

end Order

/-! ## Interpolation on one segment (ordered fields: `ℚ`, `ℝ`) -/

section Field

variable [Field α] [LinearOrder α] [IsStrictOrderedRing α]

omit [LinearOrder α] [IsStrictOrderedRing α] in
/-- The line passes through its left row. -/
@[simp] theorem lerp_left (x₀ y₀ x₁ y₁ : α) : lerp x₀ y₀ x₁ y₁ x₀ = y₀ := by
  simp [lerp]

omit [LinearOrder α] [IsStrictOrderedRing α] in
/-- The line passes through its right row (the two levels differ). -/
theorem lerp_right {x₀ x₁ : α} (h : x₀ ≠ x₁) (y₀ y₁ : α) : lerp x₀ y₀ x₁ y₁ x₁ = y₁ := by
  unfold lerp
  rw [div_self (sub_ne_zero.2 h.symm)]; ring

/-- The line rises (does not fall) when its right row is at least its left row. -/
theorem lerp_mono {x₀ y₀ x₁ y₁ x x' : α} (hx : x₀ < x₁) (hy : y₀ ≤ y₁) (h : x ≤ x') :
    lerp x₀ y₀ x₁ y₁ x ≤ lerp x₀ y₀ x₁ y₁ x' := by
  unfold lerp
  have : (x - x₀) / (x₁ - x₀) ≤ (x' - x₀) / (x₁ - x₀) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  have := mul_le_mul_of_nonneg_right this (sub_nonneg.2 hy)
  linarith

/-- The line rises strictly when its right row is strictly above its left row. -/
theorem lerp_strictMono {x₀ y₀ x₁ y₁ x x' : α} (hx : x₀ < x₁) (hy : y₀ < y₁) (h : x < x') :
    lerp x₀ y₀ x₁ y₁ x < lerp x₀ y₀ x₁ y₁ x' := by
  unfold lerp
  have : (x - x₀) / (x₁ - x₀) < (x' - x₀) / (x₁ - x₀) :=
    div_lt_div_of_pos_right (by linarith) (by linarith)
  have := mul_lt_mul_of_pos_right this (sub_pos.2 hy)
  linarith

/-- Left of its right row, a rising line stays at or below the right row's value. -/
theorem lerp_le_right {x₀ y₀ x₁ y₁ x : α} (hx : x₀ < x₁) (hy : y₀ ≤ y₁) (h : x ≤ x₁) :
    lerp x₀ y₀ x₁ y₁ x ≤ y₁ := by
  have := lerp_mono hx hy h
  rwa [lerp_right hx.ne] at this

/-- The line never changes faster than its slope bound `K`. -/
theorem lerp_lipschitz {x₀ y₀ x₁ y₁ K : α} (hx : x₀ < x₁) (hK : |y₁ - y₀| ≤ K * (x₁ - x₀))
    (x x' : α) : |lerp x₀ y₀ x₁ y₁ x - lerp x₀ y₀ x₁ y₁ x'| ≤ K * |x - x'| := by
  have hd : 0 < x₁ - x₀ := sub_pos.2 hx
  have h : lerp x₀ y₀ x₁ y₁ x - lerp x₀ y₀ x₁ y₁ x' = (x - x') * ((y₁ - y₀) / (x₁ - x₀)) := by
    unfold lerp; field_simp; ring
  have hs : |(y₁ - y₀) / (x₁ - x₀)| ≤ K := by
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]; exact hK
  rw [h, abs_mul, mul_comm K]
  exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)

omit [LinearOrder α] [IsStrictOrderedRing α] in
/-- Interpolating back along the swapped line returns the starting level. -/
theorem lerp_lerp {x₀ y₀ x₁ y₁ : α} (hx : x₀ ≠ x₁) (hy : y₀ ≠ y₁) (x : α) :
    lerp y₀ x₀ y₁ x₁ (lerp x₀ y₀ x₁ y₁ x) = x := by
  have h1 : x₁ - x₀ ≠ 0 := sub_ne_zero.2 hx.symm
  have h2 : y₁ - y₀ ≠ 0 := sub_ne_zero.2 hy.symm
  unfold lerp; field_simp; ring

/-! ## The whole table -/

omit [IsStrictOrderedRing α] in
/-- The tail of a table with slopes at most `K` also has slopes at most `K`. -/
theorem SlopeLE.tail {K : α} {p : α × α} {r : List (α × α)} (h : SlopeLE K (p :: r)) :
    SlopeLE K r := by
  cases r with
  | nil => exact List.IsChain.nil
  | cons q r => exact ((List.isChain_cons_cons).1 h).2

omit [IsStrictOrderedRing α] in
/-- **The curve passes through its first row** (tables of two or more rows). -/
theorem seg_head {p q : α × α} {r : List (α × α)} (h : StrictX (p :: q :: r)) :
    seg (p :: q :: r) p.1 = some p.2 := by
  rw [seg_cons_cons, ite_eq_left ((List.isChain_cons_cons.1 h).1.le), lerp_left]

/-- **At or above the first row, the reading is at least the first value** (values never
fall). -/
theorem seg_ge_head {q : α × α} {r : List (α × α)} (hX : StrictX (q :: r)) (hY : MonoY (q :: r))
    {x y : α} (hx : q.1 ≤ x) (h : seg (q :: r) x = some y) : q.2 ≤ y := by
  induction r generalizing q with
  | nil => simp at h
  | cons q' r ih =>
    have hX' := List.isChain_cons_cons.1 hX
    have hY' := List.isChain_cons_cons.1 hY
    rw [seg_cons_cons] at h
    split_ifs at h with hle
    · simp only [Option.some.injEq] at h
      have := lerp_mono hX'.1 hY'.1 hx
      rwa [lerp_left, h] at this
    · exact hY'.1.trans (ih hX'.2 hY'.2 (not_le.1 hle).le h)

/-- **Above the first row, the reading is strictly above the first value** (values rise
strictly). -/
theorem seg_gt_head {q : α × α} {r : List (α × α)} (hX : StrictX (q :: r)) (hY : StrictY (q :: r))
    {x y : α} (hx : q.1 < x) (h : seg (q :: r) x = some y) : q.2 < y := by
  induction r generalizing q with
  | nil => simp at h
  | cons q' r ih =>
    have hX' := List.isChain_cons_cons.1 hX
    have hY' := List.isChain_cons_cons.1 hY
    rw [seg_cons_cons] at h
    split_ifs at h with hle
    · simp only [Option.some.injEq] at h
      have := lerp_strictMono hX'.1 hY'.1 hx
      rwa [lerp_left, h] at this
    · exact hY'.1.trans (ih hX'.2 hY'.2 (not_le.1 hle) h)

omit [IsStrictOrderedRing α] in
/-- **The curve passes through every row** (tables of two or more rows with strictly rising
levels): reading the table at a row's level gives that row's value. -/
theorem seg_node {t : List (α × α)} (hX : StrictX t) (h2 : 2 ≤ t.length) {z : α × α}
    (hz : z ∈ t) : seg t z.1 = some z.2 := by
  induction t with
  | nil => simp at h2
  | cons p t ih =>
    cases t with
    | nil => simp at h2
    | cons q r =>
      have hX' := List.isChain_cons_cons.1 hX
      rcases List.mem_cons.1 hz with rfl | hz
      · exact seg_head hX
      · rw [seg_cons_cons]
        rcases List.mem_cons.1 hz with rfl | hzr
        · rw [ite_eq_left le_rfl, lerp_right hX'.1.ne]
        · have hq : q.1 < z.1 := StrictX.lt_of_mem (p := q) hX'.2 z hzr
          rw [ite_eq_right (not_le.2 hq)]
          exact ih hX'.2 (by cases r <;> simp_all) hz

/-- **Monotone curve**: if the values never fall, a higher level never reads a lower value. -/
theorem seg_mono {t : List (α × α)} (hX : StrictX t) (hY : MonoY t) {x x' y y' : α}
    (hxx : x ≤ x') (h : seg t x = some y) (h' : seg t x' = some y') : y ≤ y' := by
  induction t with
  | nil => simp at h
  | cons p t ih =>
    cases t with
    | nil => simp at h
    | cons q r =>
      have hX' := List.isChain_cons_cons.1 hX
      have hY' := List.isChain_cons_cons.1 hY
      rw [seg_cons_cons] at h h'
      by_cases hx' : x' ≤ q.1
      · rw [ite_eq_left (hxx.trans hx')] at h
        rw [ite_eq_left hx'] at h'
        simp only [Option.some.injEq] at h h'
        rw [← h, ← h']; exact lerp_mono hX'.1 hY'.1 hxx
      · rw [ite_eq_right hx'] at h'
        by_cases hx : x ≤ q.1
        · rw [ite_eq_left hx] at h
          simp only [Option.some.injEq] at h
          rw [← h]
          exact (lerp_le_right hX'.1 hY'.1 hx).trans
            (seg_ge_head hX'.2 hY'.2 (not_le.1 hx').le h')
        · rw [ite_eq_right hx] at h
          exact ih hX'.2 hY'.2 h h'

/-- **Strictly rising curve**: if the values rise strictly, a higher level reads a strictly
higher value. -/
theorem seg_strictMono {t : List (α × α)} (hX : StrictX t) (hY : StrictY t) {x x' y y' : α}
    (hxx : x < x') (h : seg t x = some y) (h' : seg t x' = some y') : y < y' := by
  induction t with
  | nil => simp at h
  | cons p t ih =>
    cases t with
    | nil => simp at h
    | cons q r =>
      have hX' := List.isChain_cons_cons.1 hX
      have hY' := List.isChain_cons_cons.1 hY
      rw [seg_cons_cons] at h h'
      by_cases hx' : x' ≤ q.1
      · rw [ite_eq_left (hxx.le.trans hx')] at h
        rw [ite_eq_left hx'] at h'
        simp only [Option.some.injEq] at h h'
        rw [← h, ← h']; exact lerp_strictMono hX'.1 hY'.1 hxx
      · rw [ite_eq_right hx'] at h'
        by_cases hx : x ≤ q.1
        · rw [ite_eq_left hx] at h
          simp only [Option.some.injEq] at h
          rw [← h]
          exact (lerp_le_right hX'.1 hY'.1.le hx).trans_lt
            (seg_gt_head hX'.2 hY'.2 (not_le.1 hx') h')
        · rw [ite_eq_right hx] at h
          exact ih hX'.2 hY'.2 h h'

/-- **One level per value**: on a table whose values rise strictly, two levels with the same
reading are equal. -/
theorem seg_injective {t : List (α × α)} (hX : StrictX t) (hY : StrictY t) {x x' y : α}
    (h : seg t x = some y) (h' : seg t x' = some y) : x = x' := by
  rcases lt_trichotomy x x' with hlt | heq | hgt
  · exact absurd (seg_strictMono hX hY hlt h h') (lt_irrefl y)
  · exact heq
  · exact absurd (seg_strictMono hX hY hgt h' h) (lt_irrefl y)

/-- **The reading lies between neighbouring rows** (values never fall): it is at most the value
of every row at or above `x`, and at least the value of every row at or below `x`. -/
theorem seg_between {t : List (α × α)} (hX : StrictX t) (hY : MonoY t) {x y : α}
    (h : seg t x = some y) :
    (∀ z ∈ t, x ≤ z.1 → y ≤ z.2) ∧ (∀ z ∈ t, z.1 ≤ x → z.2 ≤ y) := by
  have h2 : 2 ≤ t.length := by
    rcases t with _ | ⟨p, _ | ⟨q, r⟩⟩ <;> simp_all
  exact ⟨fun z hz hxz => seg_mono hX hY hxz h (seg_node hX h2 hz),
    fun z hz hzx => seg_mono hX hY hzx (seg_node hX h2 hz) h⟩

/-- **Steepness bound** for two levels with `x ≤ x'`: the readings differ by at most
`K (x' − x)` when no segment is steeper than `K`. -/
theorem seg_lipschitz_of_le {K : α} {t : List (α × α)} (hX : StrictX t) (hK : SlopeLE K t)
    {x x' y y' : α} (hxx : x ≤ x') (h : seg t x = some y) (h' : seg t x' = some y') :
    |y - y'| ≤ K * |x - x'| := by
  induction t generalizing x x' y y' with
  | nil => simp at h
  | cons p t ih =>
    cases t with
    | nil => simp at h
    | cons q r =>
      have hX' := List.isChain_cons_cons.1 hX
      have hK' := List.isChain_cons_cons.1 hK
      rw [seg_cons_cons] at h h'
      by_cases hx' : x' ≤ q.1
      · rw [ite_eq_left (hxx.trans hx')] at h
        rw [ite_eq_left hx'] at h'
        simp only [Option.some.injEq] at h h'
        rw [← h, ← h']; exact lerp_lipschitz hX'.1 hK'.1 x x'
      · rw [ite_eq_right hx'] at h'
        by_cases hx : x ≤ q.1
        · rw [ite_eq_left hx] at h
          simp only [Option.some.injEq] at h
          -- go through the shared row `q`
          have hr : r ≠ [] := by rintro rfl; simp at h'
          have hq : seg (q :: r) q.1 = some q.2 := by
            obtain ⟨q', r', rfl⟩ := List.exists_cons_of_ne_nil hr
            exact seg_head hX'.2
          have h1 : |y - q.2| ≤ K * |x - q.1| := by
            have := lerp_lipschitz hX'.1 hK'.1 x q.1
            rwa [lerp_right hX'.1.ne, h] at this
          have h2 : |q.2 - y'| ≤ K * |q.1 - x'| :=
            ih hX'.2 hK'.2 (not_le.1 hx').le hq h'
          have hK0 : 0 ≤ K := by
            have := hK'.1
            have hd : 0 < q.1 - p.1 := sub_pos.2 hX'.1
            by_contra hneg
            push Not at hneg
            have : K * (q.1 - p.1) < 0 := mul_neg_of_neg_of_pos hneg hd
            linarith [abs_nonneg (q.2 - p.2)]
          rw [abs_of_nonpos (by linarith : x - q.1 ≤ 0)] at h1
          rw [abs_of_nonpos (by linarith [not_le.1 hx'] : q.1 - x' ≤ 0)] at h2
          rw [abs_of_nonpos (by linarith : x - x' ≤ 0)]
          calc |y - y'| = |(y - q.2) + (q.2 - y')| := by ring_nf
            _ ≤ |y - q.2| + |q.2 - y'| := abs_add_le _ _
            _ ≤ K * -(x - q.1) + K * -(q.1 - x') := add_le_add h1 h2
            _ = K * -(x - x') := by ring
        · rw [ite_eq_right hx] at h
          exact ih hX'.2 hK'.2 hxx h h'

/-- **Steepness bound** (Lipschitz): when no segment is steeper than `K`, readings at `x` and
`x'` differ by at most `K |x − x'|`. This is what turns a level error into a storage or
discharge error. -/
theorem seg_lipschitz {K : α} {t : List (α × α)} (hX : StrictX t) (hK : SlopeLE K t)
    {x x' y y' : α} (h : seg t x = some y) (h' : seg t x' = some y') :
    |y - y'| ≤ K * |x - x'| := by
  rcases le_total x x' with hxx | hxx
  · exact seg_lipschitz_of_le hX hK hxx h h'
  · rw [abs_sub_comm y, abs_sub_comm x]
    exact seg_lipschitz_of_le hX hK hxx h' h

omit [IsStrictOrderedRing α] in
/-- The steepest segment is never negative. -/
theorem maxSlope_nonneg (t : List (α × α)) : 0 ≤ maxSlope t := by
  induction t with
  | nil => exact le_rfl
  | cons p t ih =>
    cases t with
    | nil => exact le_rfl
    | cons q r => exact le_max_of_le_right ih

/-- **Any bound at least the steepest segment is a slope bound** (levels rising strictly). -/
theorem slopeLE_of_maxSlope_le {K : α} {t : List (α × α)} (hX : StrictX t)
    (hK : maxSlope t ≤ K) : SlopeLE K t := by
  induction t with
  | nil => exact List.IsChain.nil
  | cons p t ih =>
    cases t with
    | nil => exact List.IsChain.singleton _
    | cons q r =>
      have hX' := List.isChain_cons_cons.1 hX
      have hd : 0 < q.1 - p.1 := sub_pos.2 hX'.1
      simp only [maxSlope, max_le_iff] at hK
      refine List.isChain_cons_cons.2 ⟨?_, ih hX'.2 hK.2⟩
      exact (div_le_iff₀ hd).1 hK.1

/-- **The steepest segment is a slope bound**: no segment is steeper than `maxSlope t`, so
`seg_lipschitz` holds with the constant computed from the table itself. -/
theorem slopeLE_maxSlope {t : List (α × α)} (hX : StrictX t) : SlopeLE (maxSlope t) t :=
  slopeLE_of_maxSlope_le hX le_rfl

/-! ## Inverse: reading the table backwards -/

omit [Field α] [IsStrictOrderedRing α] in
/-- Swapping the two columns turns strictly rising values into strictly rising levels. -/
theorem strictX_swap {t : List (α × α)} : StrictX (t.map Prod.swap) ↔ StrictY t := by
  simp [StrictX, StrictY, List.isChain_map]

omit [Field α] [IsStrictOrderedRing α] in
/-- Swapping the two columns turns strictly rising levels into strictly rising values. -/
theorem strictY_swap {t : List (α × α)} : StrictY (t.map Prod.swap) ↔ StrictX t := by
  simp [StrictX, StrictY, List.isChain_map]

/-- **Swapping the columns inverts the table**: on a table whose levels and values both rise
strictly, if level `x` reads value `v`, then reading the swapped table (value → level) at `v`
gives back exactly `x`. For a stage–storage table: storage → stage undoes stage → storage. -/
theorem seg_swap {t : List (α × α)} (hX : StrictX t) (hY : StrictY t) {x v : α}
    (h : seg t x = some v) : seg (t.map Prod.swap) v = some x := by
  induction t generalizing x v with
  | nil => simp at h
  | cons p t ih =>
    cases t with
    | nil => simp at h
    | cons q r =>
      have hX' := List.isChain_cons_cons.1 hX
      have hY' := List.isChain_cons_cons.1 hY
      rw [seg_cons_cons] at h
      rw [List.map_cons, List.map_cons, seg_cons_cons]
      simp only [Prod.fst_swap, Prod.snd_swap]
      split_ifs at h with hx
      · simp only [Option.some.injEq] at h
        subst h
        rw [ite_eq_left (lerp_le_right hX'.1 hY'.1.le hx), lerp_lerp hX'.1.ne hY'.1.ne]
      · have hv := seg_gt_head hX'.2 hY'.2 (not_le.1 hx) h
        rw [ite_eq_right (not_le.2 hv)]
        simpa only [List.map_cons] using ih hX'.2 hY'.2 h

/-- **Every value in the range comes from exactly one level**: on a table whose levels and
values both rise strictly, if the swapped table reads level `x` at value `v`, then the table
reads `v` at `x`, and at no other level. -/
theorem seg_swap_existsUnique {t : List (α × α)} (hX : StrictX t) (hY : StrictY t) {x v : α}
    (h : seg (t.map Prod.swap) v = some x) :
    seg t x = some v ∧ ∀ x', seg t x' = some v → x' = x := by
  have h1 := seg_swap (strictX_swap.2 hY) (strictY_swap.2 hX) h
  simp only [List.map_map, Prod.swap_swap_eq, List.map_id] at h1
  exact ⟨h1, fun x' h' => seg_injective hX hY h' h1⟩

/-- **Round trip through the lookups**: if the stage lookup at `x` succeeds with value `v`, the
value lookup (swapped table) at `v` succeeds and returns `x`. -/
theorem lookup_swap {p q : α × α} {r : List (α × α)} (hX : StrictX (p :: q :: r))
    (hY : StrictY (p :: q :: r)) {x v : α} (h : lookup (p :: q :: r) x = .ok v) :
    lookup ((p :: q :: r).map Prod.swap) v = .ok x := by
  rw [lookup_eq_ok_iff] at h
  rw [List.map_cons, List.map_cons, lookup_eq_ok_iff]
  refine ⟨seg_ge_head hX hY.monoY h.1 h.2, ?_⟩
  simpa only [List.map_cons] using seg_swap hX hY h.2

end Field


/-! ## Continuity (real numbers) -/

/-- **The interpolated curve never changes faster than its steepest segment** (Lipschitz with
constant `maxSlope t`) wherever the table can be read. -/
theorem lipschitzOnWith_seg {t : List (ℝ × ℝ)} (hX : StrictX t) :
    LipschitzOnWith (Real.toNNReal (maxSlope t)) (fun x => (seg t x).getD 0)
      {x | (seg t x).isSome} := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx x' hx' => ?_
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hx
  obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 hx'
  simp only [hy, hy', Option.getD_some, Real.dist_eq, Real.coe_toNNReal _ (maxSlope_nonneg t)]
  exact seg_lipschitz hX (slopeLE_maxSlope hX) hy hy'

/-- **No jumps between segments**: the interpolated curve is continuous wherever the table can
be read, in particular on `[x₀, xₙ]`. -/
theorem continuousOn_seg {t : List (ℝ × ℝ)} (hX : StrictX t) :
    ContinuousOn (fun x => (seg t x).getD 0) {x | (seg t x).isSome} :=
  (lipschitzOnWith_seg hX).continuousOn

/-! ## Agreement with the handbook checks -/

/-- **The new reading is the old one**: `interp`, used in `Example.lean` to reproduce NEH
Tables 17-7 and 17-12, is `seg` on the paired columns (0 where `seg` has no reading). So every
published check carries over unchanged. -/
theorem interp_eq_seg (xs ys : List ℚ) (x : ℚ) : interp xs ys x = (seg (xs.zip ys) x).getD 0 := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x₀ xs ih =>
    cases xs with
    | nil => rcases ys with _ | ⟨y₀, _⟩ <;> rfl
    | cons x₁ xs =>
      rcases ys with _ | ⟨y₀, _ | ⟨y₁, ys⟩⟩
      · rfl
      · rfl
      · rw [List.zip_cons_cons, List.zip_cons_cons, seg_cons_cons]
        show (if x ≤ x₁ then y₀ + (x - x₀) / (x₁ - x₀) * (y₁ - y₀)
          else interp (x₁ :: xs) (y₁ :: ys) x) = _
        split_ifs
        · rfl
        · rw [ih, List.zip_cons_cons]

/-- A successful lookup agrees with `interp`. -/
theorem interp_eq_of_lookup {xs ys : List ℚ} {x y : ℚ} (h : lookup (xs.zip ys) x = .ok y) :
    interp xs ys x = y := by
  rw [interp_eq_seg]
  match hzip : xs.zip ys with
  | p :: q :: r =>
    rw [hzip, lookup_eq_ok_iff] at h
    rw [h.2]; rfl
  | [] => rw [hzip] at h; simp [lookup] at h
  | [_] => rw [hzip] at h; simp [lookup] at h

/-! ## Checks on the handbook tables and on bad tables (exact arithmetic) -/

/-- **The handbook tables pass the check**: NEH Table 17-5 (outflow, working curve) and
Table 17-11 (elevation, discharge, storage, both working curves) have strictly rising levels and
values that never fall. -/
theorem neh_tables_valid :
    (validate ex171O ex171P).isOk ∧ (validate ex171P ex171O).isOk ∧
      (validate ex172E ex172St).isOk ∧ (validate ex172E ex172O).isOk ∧
      (validate ex172O ex172P5).isOk ∧ (validate ex172P5 ex172O).isOk ∧
      (validate ex172O ex172P1).isOk ∧ (validate ex172P1 ex172O).isOk := by
  decide +kernel

/-- **The overtopping case is caught**: the `Δt = 0.5`-day working curve of Table 17-11 ends at
2,549 ft³/s. At 2,600 the old `interp` reads an outflow of 0, while `lookup` answers "above the
table". -/
theorem neh_above_table :
    interp ex172P5 ex172O 2600 = 0 ∧
      lookup (ex172P5.zip ex172O) 2600 = .error .aboveTable := by
  decide +kernel

/-- **Peak of Example 17-2 read both ways**: outflow 364 ft³/s reads 7757/12 = 646.42 ft³/s-days
of storage (handbook: 646.4), and that storage reads back exactly 364 ft³/s. -/
theorem neh_round_trip :
    lookup (ex172O.zip ex172St) 364 = .ok (7757 / 12) ∧
      lookup (ex172St.zip ex172O) (7757 / 12) = .ok 364 ∧ |(7757 / 12 : ℚ) - 646.4| < 0.05 := by
  decide +kernel

/-- **Bad tables are rejected with the first defect named** (rows counted from 0). -/
theorem bad_tables :
    validate ([] : List ℚ) [] = .error .tooFewRows ∧
      validate ([1] : List ℚ) [2] = .error .tooFewRows ∧
      validate ([0, 1] : List ℚ) [0] = .error (.lengthMismatch 2 1) ∧
      validate ([0, 1, 1, 2] : List ℚ) [0, 1, 2, 3] = .error (.notIncreasing 1) ∧
      validate ([0, 2, 1] : List ℚ) [0, 1, 2] = .error (.notIncreasing 1) ∧
      validate ([0, 1, 2] : List ℚ) [0, 5, 3] = .error (.decreasing 1) := by
  decide +kernel

/-- **Lookups at and beyond the ends**: below the first row, exactly at the first and last rows,
and above the last row, on a three-row table. -/
theorem lookup_ends :
    lookup ([(0, 0), (1, 10), (3, 20)] : List (ℚ × ℚ)) (-1) = .error .belowTable ∧
      lookup ([(0, 0), (1, 10), (3, 20)] : List (ℚ × ℚ)) 0 = .ok 0 ∧
      lookup ([(0, 0), (1, 10), (3, 20)] : List (ℚ × ℚ)) 2 = .ok 15 ∧
      lookup ([(0, 0), (1, 10), (3, 20)] : List (ℚ × ℚ)) 3 = .ok 20 ∧
      lookup ([(0, 0), (1, 10), (3, 20)] : List (ℚ × ℚ)) (7 / 2) = .error .aboveTable ∧
      lookup ([(0, 0)] : List (ℚ × ℚ)) 0 = .error .tooFewRows := by
  decide +kernel

end Table

end Routing
