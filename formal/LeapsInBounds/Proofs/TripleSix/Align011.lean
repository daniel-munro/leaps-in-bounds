module
public import LeapsInBounds.Proofs.TripleSix.Auto

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem part62_0 : checkType 62 0 46 = true := by decide +kernel

theorem part62_46 : checkType 62 46 46 = true := by decide +kernel

end LeapsInBounds.Proofs.TripleSix
