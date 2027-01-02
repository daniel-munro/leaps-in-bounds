module
public import LeapsInBounds.Proofs.TripleSix.Auto

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem part62_92 : checkType 62 92 18 = true := by decide +kernel

theorem part63_0 : checkType 63 0 3 = true := by decide +kernel

theorem part63_3 : checkType 63 3 3 = true := by decide +kernel

end LeapsInBounds.Proofs.TripleSix
