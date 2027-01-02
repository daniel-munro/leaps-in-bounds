module
public import LeapsInBounds.Proofs.TripleSix.Auto

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem part64_23 : checkType 64 23 23 = true := by decide +kernel

theorem part64_46 : checkType 64 46 23 = true := by decide +kernel

end LeapsInBounds.Proofs.TripleSix
