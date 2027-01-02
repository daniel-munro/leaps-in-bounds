module

public import LeapsInBounds.Proofs.BookRamsey719.Cases

@[expose] public section

/-!
# R(B₇,B₁₉) ≤ 53
-/

namespace LeapsInBounds.Proofs.BookRamsey719

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

open LeapsInBounds.BookRamsey

/-- At a vertex of maximum red degree we look at the neighbours of degree
23 sharing six pages with the vertex. Their induced graph has degrees three
and four and contains no triangle or quadrilateral. The row search includes
every such graph satisfying the local capacity bounds. For every surviving
graph the Gram inequality fails on an explicit collection of integer vectors. -/
theorem impossible (A : Graph) (h : Avoiding 6 18 A) (nr : Nonregular A) : False := by
  obtain ⟨mx,o,ho⟩ := max_degree h nr
  let n := (good A o).card
  obtain ⟨f,b,ord⟩ := label_order A o (rfl : (good A o).card = n)
  obtain ⟨m,w,d⟩ := indexes h mx ho b ord
  have l := layout h mx ho b d ord w
  obtain ⟨g,hg,e⟩ := complete_search l
  exact all_cases n m w g hg (link A f) e (gram h mx ho b)

theorem book_ramsey_7_19_upper : UpperBound 7 19 53 := by
  classical
  intro G
  by_cases hr : HasBook G 7
  · exact Or.inl hr
  right
  by_contra hb
  exact impossible _ (avoiding_graphMatrix (r:=6) (b:=18) (by decide) (by decide) G hr hb)
    (not_regular G hr hb)
end LeapsInBounds.Proofs.BookRamsey719
