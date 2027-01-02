import LeapsInBounds.Proofs.ZThreeCaps
import LeapsInBounds.Proofs.ZThreeCert
import LeapsInBounds.Proofs.ZarankiewiczProjection

namespace LeapsInBounds.Proofs.ZarankiewiczProjection.Z.Tighter
open LeapsInBounds.Zarankiewicz

theorem upper25 : UpperBound 25 3 262 :=
  translate (viaLinear 25 263 14 147 1 (reg25 path0_0) (by decide))

theorem upper26 : UpperBound 26 3 278 :=
  translate (viaLinear 26 279 14 150 1 (reg26 path0_0) (by decide))

#print axioms upper25
#print axioms upper26
end LeapsInBounds.Proofs.ZarankiewiczProjection.Z.Tighter
