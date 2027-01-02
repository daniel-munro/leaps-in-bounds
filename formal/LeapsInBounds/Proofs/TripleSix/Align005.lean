module
public import LeapsInBounds.Proofs.TripleSix.Auto

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem part59_0 : checkType 59 0 17 = true := by decide +kernel

theorem part59_17 : checkType 59 17 4 = true := by decide +kernel

end LeapsInBounds.Proofs.TripleSix
