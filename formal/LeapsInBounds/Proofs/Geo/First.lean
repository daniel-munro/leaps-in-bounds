import LeapsInBounds.Proofs.Geo.Center
import LeapsInBounds.Proofs.Geo.ClassOne

namespace C1584.Geo
open Finset Matrix StarTable.ClassOne

def OneCatalog : Prop :=
  ∀ x y X r c, Scan.Side x y X r → Aligned 0 x y r c →
    ∃ s : J → Block, univ.image s = X \ through X {y} ∧
      FromCatalog (fun j => privateCode s (c j))

/-- All forced-row equality cases are covered for any pair of sides
arising from the Class 1 catalog, including independent row orders. -/
theorem first_of_catalog (h : OneCatalog) : First := by
  have part (z : Ctr) (hz : z ∈ reps) : AtOne z := by
    refine centerRule_of_match (matchesShared z hz) ?_ (checked z hz)
    intro x y X r c side al
    obtain ⟨s,hs,cat⟩ := h _ _ _ _ _ side al
    exact ⟨s,hs,fitsPrivate_of_template cat z hz⟩
  apply first_of_seven <;> apply part <;> decide

end C1584.Geo
