module
public import LeapsInBounds.Proofs.TripleSix.Auto

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem part50_0 : checkType 50 0 11 = true := by decide +kernel

theorem part51_0 : checkType 51 0 2 = true := by decide +kernel

theorem part51_2 : checkType 51 2 2 = true := by decide +kernel

end LeapsInBounds.Proofs.TripleSix
