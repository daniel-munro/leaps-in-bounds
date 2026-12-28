import LeapsInBounds.Proofs.Geo.StarTest
namespace C1584.Geo
open StarTable
set_option maxHeartbeats 1000000000
set_option maxRecDepth 65536
set_option Elab.async false

private theorem short : ∀ t ∈ catalogFour, t.length ≤ 8 := by decide +kernel

local macro "strictAt " n:ident i:num : command =>
  `(private theorem $n (h : CatalogOf 3 catalogFour) : Strict 3 $i :=
      certifyEncoded h short $i (by decide +kernel) (by decide +kernel))
strictAt p0 0
strictAt p6 6
strictAt p7 7
strictAt p9 9

theorem otherFour_of_catalog (h : CatalogOf 3 catalogFour) : Other 3 :=
  fourth_of_four (p0 h) (p6 h) (p7 h) (p9 h)

end C1584.Geo
