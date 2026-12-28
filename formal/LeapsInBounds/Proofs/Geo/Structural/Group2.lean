import LeapsInBounds.Proofs.Geo.Structural.K2N00
import LeapsInBounds.Proofs.Geo.Structural.K2N01
import LeapsInBounds.Proofs.Geo.Structural.K2N02
import LeapsInBounds.Proofs.Geo.Structural.K2N03
namespace C1584.Geo.Structural
open Packed StarTable
set_option maxRecDepth 131072
set_option maxHeartbeats 1500000000
set_option Elab.async false

theorem layout2 : roster (representatives 1) = ticketsK2N00 ++ ticketsK2N01 ++ ticketsK2N02 ++ ticketsK2N03 := by decide +kernel
theorem solved2 : Done (representatives 1) catalogTwo (roster (representatives 1)) := by
  rw [layout2]
  exact (((doneK2N00.join doneK2N01).join doneK2N02).join doneK2N03)
end C1584.Geo.Structural
