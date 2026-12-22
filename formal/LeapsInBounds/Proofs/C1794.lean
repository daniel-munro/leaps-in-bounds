module

public import LeapsInBounds.Proofs.C1794.Upper
public import LeapsInBounds.Proofs.C1794.ExcludeTwins
public import LeapsInBounds.Proofs.C1794.Last

/-!
# The covering number C(17,9,4) is 28

The lower certificate is `C1794.lower28`. The argument starts with the
minimum-degree link in E. Dwares, Hexagon 2612.05816v1, Theorem 1.
It suffices to rule out eleven points with unique supports in that link.
The proof below does this directly without assuming a classification of links.

* `Incidence`, `Minima` and `Link` give the reduction. With at most 27 blocks,
  at least twelve points have degree fourteen. In the fourteen rows through one
  of them, the other minima have unique supports.
* `Moment` forces a pair of multiplicity five or two identical columns.
  In the absence of a fivefold pair, `Traces` through `ExcludeTwins` analyze
  the identical columns. The remaining finite cases on seven rows are checked
  in `Terminal`, with completeness proved in `TerminalSpec`.
* `Project` restricts to the rows through either point of a fivefold pair.
  `Diagonal` forces two private rows on one side to overlap in four points.
  `Slice`, `Axes`, `Biclique` and `Last` then force a cross-intersection
  of at least six, contradicting the row bound of five.

`Upper` checks Rade Belic's construction independently of the lower bound.
-/

@[expose] public section
namespace C1794
open LeapsInBounds.CoveringDesign Five

theorem Link.no_five {S : Matrix} (h : Link S) (i j : Point) : multL S i j ≠ 5 := by
  intro eq
  obtain ⟨_,_,_,p⟩ := extract h eq
  exact no_pattern p

/-- The bound of ten suffices even though the paper proves eight. -/
theorem at_most_ten : Exclusion := by
  intro S h
  by_contra! many
  obtain ⟨i,j,eq⟩ := h.five_required (by omega)
  exact h.no_five i j eq

theorem lower28 : LowerBound 17 9 4 28 := lower_of_exclusion at_most_ten

theorem upper28 : UpperBound 17 9 4 28 := upper

theorem exact_value : LowerBound 17 9 4 28 ∧ UpperBound 17 9 4 28 := ⟨lower28,upper28⟩

end C1794
