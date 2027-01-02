module
public import LeapsInBounds.Proofs.TripleSix.Auto

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem part63_18 : checkType 63 18 3 = true := by decide +kernel

theorem part63_21 : checkType 63 21 3 = true := by decide +kernel

end LeapsInBounds.Proofs.TripleSix
