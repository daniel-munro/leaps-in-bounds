import LeapsInBounds.Proofs.GridProof13
import LeapsInBounds.Proofs.GridTest14

namespace LeapsInBounds.Proofs.FlagGrid
open LeapsInBounds.Proofs.FlagSeven

theorem upper10_15 : Ramsey.UpperBound 10 15 284160 := from_pass ok52 step53
theorem ok53 : Good chain53 := include_upper ok52 upper10_15

end LeapsInBounds.Proofs.FlagGrid
