module
public import LeapsInBounds.Proofs.TripleSix.Auto

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem part61_0 : checkType 61 0 3 = true := by decide +kernel

theorem part61_3 : checkType 61 3 3 = true := by decide +kernel

end LeapsInBounds.Proofs.TripleSix
