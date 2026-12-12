module

public import LeapsInBounds.Statements.Radical
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Erdős's minimum overlap problem

Formal statements of bounds on the constant `μ` of Erdős's minimum overlap
problem. Split `{1, …, 2n}` into two sets `A` and `B` of `n` elements each,
and let `M_k` count the pairs `a ∈ A`, `b ∈ B` with `a - b = k`. `M(n)` is the
least, over all such splits, of the largest `M_k`, and `μ = lim M(n) / n`.

The bounds are stated for the continuous form of the problem, as in Haugland
(2016) and the computer searches since: scale `{1, …, 2n}` to `[0, 2]`, so
that `A` becomes a function `h : ℝ → [0, 1]` vanishing outside `[0, 2]` with
integral 1, and `B` the function `1 - h` on `[0, 2]`. The overlap of `h` at a
shift `s` is `∫ h(t) (1_{[0, 2]}(t + s) - h(t + s)) dt`, and `μ` is the
infimum over such `h` of the largest overlap: Swinnerton-Dyer proved (in
Haugland, 1996) that this infimum is `lim M(n) / n`. The overlap is continuous
in `s` and vanishes for `|s| > 2`, so its supremum is attained.

A lower bound says that every admissible `h` has some shift with at least that
overlap, and an upper bound that some admissible `h` has at most that overlap
at every shift. The functions are measurable and bounded with compact support,
so every integral here is finite.

Bounds are stated for values that are sums of rational multiples of square
roots (see `LeapsInBounds.radical`), including rationals such as `0.380927`. A
certificate for `minimum-overlap` with lower bound `radical terms d` must prove
`RadicalLowerBound terms d`, and one with that upper bound must prove
`RadicalUpperBound terms d`.

This file is trusted: changing it changes what every certificate means.
-/

@[expose] public section

namespace LeapsInBounds.MinimumOverlap

open MeasureTheory

/-- `h` is admissible: measurable, with values in `[0, 1]`, vanishing outside
`[0, 2]`, with integral 1. -/
def IsAdmissible (h : ℝ → ℝ) : Prop :=
  Measurable h ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧
    (∀ x, x ∉ Set.Icc (0 : ℝ) 2 → h x = 0) ∧ ∫ x, h x = 1

/-- The overlap of `h` at the shift `s`: `∫ h(t) (1_{[0, 2]}(t + s) - h(t + s)) dt`. -/
noncomputable def overlap (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t, h t * ((Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 : ℝ)) (t + s) - h (t + s))

/-- `μ ≥ a`: every admissible `h` has an overlap of at least `a` at some
shift. -/
def LowerBound (a : ℝ) : Prop :=
  ∀ h, IsAdmissible h → ∃ s, a ≤ overlap h s

/-- `μ ≤ a`: some admissible `h` has an overlap of at most `a` at every
shift. -/
def UpperBound (a : ℝ) : Prop :=
  ∃ h, IsAdmissible h ∧ ∀ s, overlap h s ≤ a

/-- `μ ≥ radical terms d`. -/
def RadicalLowerBound (terms : List (ℤ × ℕ)) (d : ℕ) : Prop :=
  LowerBound (radical terms d)

/-- `μ ≤ radical terms d`. -/
def RadicalUpperBound (terms : List (ℤ × ℕ)) (d : ℕ) : Prop :=
  UpperBound (radical terms d)

/-- Sanity check on the definitions: a lower bound never exceeds an upper bound. -/
theorem LowerBound.le_of_upperBound {a b : ℝ} (hl : LowerBound a)
    (hu : UpperBound b) : a ≤ b := by
  obtain ⟨h, hh, hb⟩ := hu
  obtain ⟨s, hs⟩ := hl h hh
  exact hs.trans (hb s)

end LeapsInBounds.MinimumOverlap
