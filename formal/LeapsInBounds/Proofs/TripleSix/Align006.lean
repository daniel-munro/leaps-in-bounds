module
public import LeapsInBounds.Proofs.TripleSix.Auto

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem part60_0 : checkType 60 0 8 = true := by decide +kernel

theorem part60_8 : checkType 60 8 8 = true := by decide +kernel

theorem part60_16 : checkType 60 16 1 = true := by decide +kernel

end LeapsInBounds.Proofs.TripleSix
