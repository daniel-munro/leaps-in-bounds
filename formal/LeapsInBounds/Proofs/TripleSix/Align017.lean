module
public import LeapsInBounds.Proofs.TripleSix.Auto

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem part63_30 : checkType 63 30 3 = true := by decide +kernel

theorem part63_33 : checkType 63 33 3 = true := by decide +kernel

end LeapsInBounds.Proofs.TripleSix
