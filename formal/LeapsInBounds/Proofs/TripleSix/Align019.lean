module
public import LeapsInBounds.Proofs.TripleSix.Auto

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem part63_42 : checkType 63 42 2 = true := by decide +kernel

theorem part64_0 : checkType 64 0 23 = true := by decide +kernel

end LeapsInBounds.Proofs.TripleSix
