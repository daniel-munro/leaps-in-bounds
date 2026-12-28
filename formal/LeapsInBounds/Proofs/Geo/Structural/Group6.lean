import LeapsInBounds.Proofs.Geo.Structural.K6N00
import LeapsInBounds.Proofs.Geo.Structural.K6N01
import LeapsInBounds.Proofs.Geo.Structural.K6N02
import LeapsInBounds.Proofs.Geo.Structural.K6N03
import LeapsInBounds.Proofs.Geo.Structural.K6N04
import LeapsInBounds.Proofs.Geo.Structural.K6N05
import LeapsInBounds.Proofs.Geo.Structural.K6N06
import LeapsInBounds.Proofs.Geo.Structural.K6N07
namespace C1584.Geo.Structural
open Packed StarTable
set_option maxRecDepth 131072
set_option maxHeartbeats 1500000000
set_option Elab.async false

theorem layout6 : roster (representatives 5) = ticketsK6N00 ++ ticketsK6N01 ++ ticketsK6N02 ++ ticketsK6N03 ++ ticketsK6N04 ++ ticketsK6N05 ++ ticketsK6N06 ++ ticketsK6N07 := by decide +kernel
theorem solved6 : Done (representatives 5) catalogSix (roster (representatives 5)) := by
  rw [layout6]
  exact (((((((doneK6N00.join doneK6N01).join doneK6N02).join doneK6N03).join doneK6N04).join doneK6N05).join doneK6N06).join doneK6N07)
end C1584.Geo.Structural
