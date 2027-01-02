module
public import LeapsInBounds.Proofs.TripleSix.Auto

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem part64_69 : checkType 64 69 16 = true := by decide +kernel

theorem part65_0 : checkType 65 0 23 = true := by decide +kernel

end LeapsInBounds.Proofs.TripleSix
