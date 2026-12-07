module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block093 : List ℕ :=
  [3442793293120, 5641816548400, 4615319364880, 5787845435920, 4834312364560, 1544382096160, 3743405351440, 6973202932240]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block093_count : totals block093 = 169 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
