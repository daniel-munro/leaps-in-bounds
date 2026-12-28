import LeapsInBounds.Proofs.Geo.StarTest
namespace C1584.Geo
open StarTable
set_option maxHeartbeats 1000000000
set_option maxRecDepth 65536
set_option Elab.async false

private theorem short : ∀ t ∈ catalogTwo, t.length ≤ 8 := by decide +kernel

local macro "strictAt " n:ident i:num : command =>
  `(private theorem $n (h : CatalogOf 1 catalogTwo) : Strict 1 $i :=
      certifyEncoded h short $i (by decide +kernel) (by decide +kernel))
strictAt p0 0
strictAt p2 2
strictAt p4 4
strictAt p6 6
strictAt p7 7
strictAt p9 9
strictAt p10 10
strictAt p11 11
strictAt p12 12

theorem otherTwo_of_catalog (h : CatalogOf 1 catalogTwo) : Other 1 :=
  second_of_nine (p0 h) (p2 h) (p4 h) (p6 h) (p7 h) (p9 h) (p10 h) (p11 h) (p12 h)

end C1584.Geo
