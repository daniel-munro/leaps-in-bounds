module
public import LeapsInBounds.Proofs.TripleSix.Auto

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem part61_18 : checkType 61 18 3 = true := by decide +kernel

theorem part61_21 : checkType 61 21 3 = true := by decide +kernel

theorem part61_24 : checkType 61 24 1 = true := by decide +kernel

end LeapsInBounds.Proofs.TripleSix
