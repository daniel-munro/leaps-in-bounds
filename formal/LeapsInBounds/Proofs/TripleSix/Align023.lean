module
public import LeapsInBounds.Proofs.TripleSix.Auto

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem part65_69 : checkType 65 69 23 = true := by decide +kernel

end LeapsInBounds.Proofs.TripleSix
