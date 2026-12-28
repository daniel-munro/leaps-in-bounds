import LeapsInBounds.Proofs.Geo.Structural.K4N00
import LeapsInBounds.Proofs.Geo.Structural.K4N01
import LeapsInBounds.Proofs.Geo.Structural.K4N02
import LeapsInBounds.Proofs.Geo.Structural.K4N03
import LeapsInBounds.Proofs.Geo.Structural.K4N04
import LeapsInBounds.Proofs.Geo.Structural.K4N05
import LeapsInBounds.Proofs.Geo.Structural.K4N06
import LeapsInBounds.Proofs.Geo.Structural.K4N07
namespace C1584.Geo.Structural
open Packed StarTable
set_option maxRecDepth 131072
set_option maxHeartbeats 1500000000
set_option Elab.async false

theorem layout4 : roster (representatives 3) = ticketsK4N00 ++ ticketsK4N01 ++ ticketsK4N02 ++ ticketsK4N03 ++ ticketsK4N04 ++ ticketsK4N05 ++ ticketsK4N06 ++ ticketsK4N07 := by decide +kernel
theorem solved4 : Done (representatives 3) catalogFour (roster (representatives 3)) := by
  rw [layout4]
  exact (((((((doneK4N00.join doneK4N01).join doneK4N02).join doneK4N03).join doneK4N04).join doneK4N05).join doneK4N06).join doneK4N07)
end C1584.Geo.Structural
