import LeapsInBounds.Proofs.Geo.Structural.Fillings
import LeapsInBounds.Proofs.Geo.Structural.Group1
import LeapsInBounds.Proofs.Geo.Structural.Group2
import LeapsInBounds.Proofs.Geo.Structural.Group3
import LeapsInBounds.Proofs.Geo.Structural.Group4
import LeapsInBounds.Proofs.Geo.Structural.Group6

namespace C1584.Geo
open StarTable Structural LeapsInBounds.CoveringDesign

theorem structuralOne : OneCatalog := oneOf solved1
theorem structuralTwo : CatalogOf 1 catalogTwo := twoOf solved2
theorem structuralThree : CatalogOf 2 catalog := threeOf solved3
theorem structuralFour : CatalogOf 3 catalogFour := fourOf solved4
theorem structuralSix : CatalogOf 5 catalogSix := sixOf solved6

theorem structuralFitsThree : FitsThree := fitThree structuralThree

theorem fitsThree_complete : FitsThree := structuralFitsThree

theorem lower30 : LowerBound 15 8 4 30 :=
  discharge structuralOne structuralTwo structuralThree structuralFour structuralSix

example : ∀ B : Finset (Finset (Fin 15)), IsCovering 15 8 4 B → 30 ≤ B.card := lower30

end C1584.Geo
