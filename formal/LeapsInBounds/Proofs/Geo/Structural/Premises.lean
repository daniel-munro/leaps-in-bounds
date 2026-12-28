import LeapsInBounds.Proofs.Geo.Structural.Return
import LeapsInBounds.Proofs.Geo.First
import LeapsInBounds.Proofs.Geo.ClassTwo
import LeapsInBounds.Proofs.Geo.ClassFour
import LeapsInBounds.Proofs.Geo.ClassSix
import LeapsInBounds.Proofs.Geo.Dominance

namespace C1584.Geo.Structural
open StarTable Packed Matrix
open LeapsInBounds.CoveringDesign
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000000
set_option Elab.async false

abbrev Checked (k : Fin 6) (ts : Table) := Done (representatives k) ts (roster (representatives k))

theorem oneOf (d : Checked 0 ClassOne.catalog) : OneCatalog :=
  catalogue (k := 0) (ts := ClassOne.catalog) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) d
theorem twoOf (d : Checked 1 catalogTwo) : CatalogOf 1 catalogTwo :=
  catalogue (by decide +kernel) (by decide +kernel) (by decide +kernel) d
theorem threeOf (d : Checked 2 catalog) : CatalogOf 2 catalog :=
  catalogue (by decide +kernel) (by decide +kernel) (by decide +kernel) d
theorem fourOf (d : Checked 3 catalogFour) : CatalogOf 3 catalogFour :=
  catalogue (by decide +kernel) (by decide +kernel) (by decide +kernel) d
theorem sixOf (d : Checked 5 catalogSix) : CatalogOf 5 catalogSix :=
  catalogue (by decide +kernel) (by decide +kernel) (by decide +kernel) d

theorem fromThree (d : CatalogOf 2 catalog) :
    ∀ x y X r c, Scan.Side x y X r → Aligned 2 x y r c →
    ∃ s : J → Block, Finset.univ.image s = X \ through X {y} ∧
      StarTable.FromCatalog (fun j => privateCode s (c j)) := d

theorem fitThree (d : CatalogOf 2 catalog) : FitsThree := by
  apply fitsThree_of_private
  intro x y X r c h a
  obtain ⟨s,im,w⟩ := fromThree d x y X r c h a
  exact ⟨s,im,StarTable.fitsPrivate_of_template w⟩

theorem discharge (one : OneCatalog) (two : CatalogOf 1 catalogTwo)
    (three : CatalogOf 2 catalog) (four : CatalogOf 3 catalogFour)
    (six : CatalogOf 5 catalogSix) : LowerBound 15 8 4 30 :=
  lower30_forced_if (first_of_catalog one) (otherTwo_of_catalog two)
    (fitThree three) (otherFour_of_catalog four) (otherSix_of_catalog six)
end C1584.Geo.Structural
