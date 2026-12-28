import LeapsInBounds.Proofs.Geo.ClassTwo
import LeapsInBounds.Proofs.Geo.StarTest
namespace C1584.Geo
open StarTable
set_option maxHeartbeats 1000000000
set_option maxRecDepth 65536
set_option Elab.async false

private theorem short : ∀ t ∈ catalogSix, t.length ≤ 8 := by decide +kernel

local macro "strictAt " n:ident i:num : command =>
  `(private theorem $n (h : CatalogOf 5 catalogSix) : Strict 5 $i :=
      certifyEncoded h short $i (by decide +kernel) (by decide +kernel))
strictAt p0 0
strictAt p4 4
strictAt p5 5
strictAt p7 7

theorem otherSix_of_catalog (h : CatalogOf 5 catalogSix) : Other 5 :=
  sixth_of_four (p0 h) (p4 h) (p5 h) (p7 h)

end C1584.Geo
