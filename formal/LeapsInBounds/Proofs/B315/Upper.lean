module

public import LeapsInBounds.Proofs.B315.Words
public import LeapsInBounds.Proofs.B315.Counts
public import LeapsInBounds.Proofs.B315.Force

/-!
# Books with 3 and 15 pages

The target is `upper34` below. We suppose that the red adjacency matrix A
on 34 vertices has red page bound 2 and blue page bound 14. A full edge
has two red pages. In the structural part, high and low mean red degrees
12 and 11 respectively. A tile is a triangle of high vertices with a
full edge.

## Forcing a full high-high edge

Count ordered induced subgraphs on six distinct vertices. `Root` extends
the unrooted counts of `BookRamseyMore` to counts with the **last** vertex
in a specified set S. Inserting a new vertex at the front preserves that
mark. `Charts` checks the extension tables, with 119 unmarked and 418
marked representatives at order six. A rejected extension has a red
edge with at least three pages.

`Costs` gives linear tests with a known sign on these counts, obtained
from degree and page bounds, total degree, squares of sums of functions
of one or two extensions, and squares multiplied by remaining page
budgets. `Below` and `Above` exclude a vertex of degree at most 8 or at
least 14. `Global` and `Nine` exclude degree sums of at least 416 in
general and at least 410 in the presence of a vertex of degree 9. With
parity and the deficit identity this gives `ranges` and `mass_low`.

`Force` couples five marked problems, S the vertices of each degree
9 through 13, to an unmarked one. A single sum is evaluated in two
ways. Grouping by the initial pair or triangle, count the possible
masks of the remaining four or three vertices, sampling without
replacement. `Prices` and `Faces` give the identities. Under the
hypothesis of no full high-high edge, the sum is nonnegative by
`Checks`, after symmetrizing over pair and triangle orderings. On
each marked problem `Bridge` and `Terms` with the corresponding degree
suffix bound its share above by the same linear form on the marked
counts. Forgetting the mark and adding gives the unmarked form.
`BridgeU` and `TermsU` show this form is strictly negative.

`Packed`, `Weights` and `Extension` read integer data and generate
declarations. All identities used for the sign checks are proved by
the kernel. Finding the integers used numerical optimization, which
plays no part in checking them.

## From an edge to a tile

`Ground` studies a full edge with endpoint degree sum 24, using the
two-page inequality and its equality conditions. If there is no tile,
`Incidences` propagates triangles of degrees 12,12,11 with three full
edges. The active neighbors around a high vertex form an alternating
octagon. `Strips` pairs high vertices with identical active high
neighbors. Each of eight low vertices makes a binary choice in each
successive pair. Any three consecutive choices label the eight lows
bijectively, and parity forces period four. This gives eight pairs of
high vertices. In `Counts` the ten remaining vertices must contribute
at least 96 incidences to the 16 highs and 8 lows, weighting an edge
to a low by four. They can contribute at most 80.

## Excluding the tile

`Panel` studies the other pages of a tile. Exactly two are high. The
four vertices missing the tile match bijectively with four tips of
the adjacent tiles. Hence we can keep crossing to a new tile without
immediate backtracking. `March` labels each step by whether the pivot
stays or changes. The labels on vertices need not be distinct.

`Trace` builds ordinary proofs from the local implications and a small
set of weighted sums. `Words` excludes 23 mixed windows, the alternating
window and the two constant windows. For a fixed pivot, equality of
rim labels forces the short cycle cases. The remaining seven-cycle is
excluded by six inequalities on pairs of matched vertices, applied
also after rotations and reflections. `noWalk` uses only the forbidden
windows, passage to a suffix and the two possible one-step extensions.
No eventual periodicity is assumed.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.B315
open Finset LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 30000

section

theorem tile_required {A : M} (h : Avoid A) : Tile A := by
  by_contra no
  have q : Quiet A := ⟨h,ranges h,no⟩
  obtain ⟨a,b,x,g⟩ := active_of_high h q.g no (Sample.high_required h)
  obtain ⟨s⟩ := g.strip q
  exact s.impossible q

end

/-! No red–blue coloring of 34 vertices avoids both books. -/
section

theorem noWalk {A : M} (q : Law A) : Unseen A [] := by
  close_words q

theorem noAvoiding (A : M) (h : Avoid A) : False := by
  let q : Law A := ⟨h,ranges h⟩
  obtain ⟨m⟩ := walk q (tile_required h)
  exact noWalk q m 0 (by intro i hi; simp at hi)

theorem upper34 : LeapsInBounds.BookRamsey.UpperBound 3 15 34 :=
  upperBound_of_no_avoiding (r:=2) (b:=14) (by decide) (by decide) noAvoiding

end

end LeapsInBounds.Proofs.B315
