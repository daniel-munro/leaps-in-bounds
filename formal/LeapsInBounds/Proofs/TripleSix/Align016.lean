module
public import LeapsInBounds.Proofs.TripleSix.Auto

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem part63_24 : checkType 63 24 3 = true := by decide +kernel

theorem part63_27 : checkType 63 27 3 = true := by decide +kernel

end LeapsInBounds.Proofs.TripleSix
