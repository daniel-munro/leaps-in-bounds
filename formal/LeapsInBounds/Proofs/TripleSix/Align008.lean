module
public import LeapsInBounds.Proofs.TripleSix.Auto

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem part61_6 : checkType 61 6 3 = true := by decide +kernel

theorem part61_9 : checkType 61 9 3 = true := by decide +kernel

end LeapsInBounds.Proofs.TripleSix
