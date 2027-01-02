import LeapsInBounds.Proofs.ZJEnd
import LeapsInBounds.Proofs.ZJAll

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
namespace Span
set_option maxHeartbeats 5000000
set_option maxRecDepth 25000

variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}

theorem upper_17_5 : UpperBound 17 5 211 :=
  upper_from_rectangles ⟨Hint.r8, Hint.r9, Hint.r10, Hint.r11, Hint.r12⟩

#print axioms upper_17_5

end Span

end LeapsInBounds.Proofs.EdgeNeighborhood
