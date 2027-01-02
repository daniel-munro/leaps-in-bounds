import LeapsInBounds.Proofs.TripleOrders

namespace LeapsInBounds.Proofs.TripleLinks
open Finset LeapsInBounds.CoveringDesign LeapsInBounds.Proofs.CoveringDesignCounts
set_option maxHeartbeats 1600000

attribute [local instance 2500] Finset.decidableDforallFinset
set_option maxRecDepth 100000
def price17 : Price := [
  ⟨2,3,7,1⟩,⟨2,3,8,1⟩,⟨2,3,10,1⟩,⟨2,3,11,1⟩,⟨2,4,7,1⟩,⟨2,4,8,1⟩,
  ⟨2,4,10,1⟩,⟨2,4,11,1⟩,⟨2,5,7,1⟩,⟨2,5,8,1⟩,⟨2,5,10,1⟩,⟨2,5,11,1⟩,
  ⟨2,6,7,1⟩,⟨2,6,8,1⟩,⟨2,6,10,1⟩,⟨2,6,11,1⟩,⟨2,9,12,1⟩,⟨3,4,5,1⟩,
  ⟨3,4,6,1⟩,⟨3,5,6,1⟩,⟨3,7,9,1⟩,⟨3,7,12,1⟩,⟨3,8,9,1⟩,⟨3,8,12,1⟩,
  ⟨3,9,10,1⟩,⟨3,9,11,1⟩,⟨3,10,12,1⟩,⟨3,11,12,1⟩,⟨4,5,6,1⟩,⟨4,7,9,1⟩,
  ⟨4,7,12,1⟩,⟨4,8,9,1⟩,⟨4,8,12,1⟩,⟨4,9,10,1⟩,⟨4,9,11,1⟩,⟨4,10,12,1⟩,
  ⟨4,11,12,1⟩,⟨5,7,9,1⟩,⟨5,7,12,1⟩,⟨5,8,9,1⟩,⟨5,8,12,1⟩,⟨5,9,10,1⟩,
  ⟨5,9,11,1⟩,⟨5,10,12,1⟩,⟨5,11,12,1⟩,⟨6,7,9,1⟩,⟨6,7,12,1⟩,⟨6,8,9,1⟩,
  ⟨6,8,12,1⟩,⟨6,9,10,1⟩,⟨6,9,11,1⟩,⟨6,10,12,1⟩,⟨6,11,12,1⟩,⟨7,8,10,1⟩,
  ⟨7,8,11,1⟩,⟨7,10,11,1⟩,⟨8,10,11,1⟩]

set_option maxHeartbeats 14000000 in
theorem pays17 : Check price17 4 := by decide +kernel

def orbit17 : List OrderData := [
  ((3,4),(6,5),(7,8,9),(10,11,12)),
  ((3,4),(6,5),(8,7,9),(11,10,12)),
  ((4,3),(5,6),(7,8,9),(11,10,12)),
  ((4,3),(5,6),(8,7,9),(10,11,12))]

set_option maxHeartbeats 8000000 in
theorem cert17 : ∀ c ∈ orbit17, Certified c := by
  have r : ∀ c ∈ orbit17, ValidFor price17 c := by decide +kernel
  exact fun c hc => ⟨price17,_,pays17,r c hc⟩

end LeapsInBounds.Proofs.TripleLinks
