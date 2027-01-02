module
public import LeapsInBounds.Proofs.TripleSix.Auto

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem part57_0 : checkType 57 0 11 = true := by decide +kernel

theorem part57_11 : checkType 57 11 3 = true := by decide +kernel

theorem part58_0 : checkType 58 0 25 = true := by decide +kernel

end LeapsInBounds.Proofs.TripleSix
