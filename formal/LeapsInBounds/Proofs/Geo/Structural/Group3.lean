import LeapsInBounds.Proofs.Geo.Structural.K3N00
import LeapsInBounds.Proofs.Geo.Structural.K3N01
import LeapsInBounds.Proofs.Geo.Structural.K3N02
import LeapsInBounds.Proofs.Geo.Structural.K3N03
import LeapsInBounds.Proofs.Geo.Structural.K3N04
import LeapsInBounds.Proofs.Geo.Structural.K3N05
import LeapsInBounds.Proofs.Geo.Structural.K3N06
import LeapsInBounds.Proofs.Geo.Structural.K3N07
namespace C1584.Geo.Structural
open Packed StarTable
set_option maxRecDepth 131072
set_option maxHeartbeats 1500000000
set_option Elab.async false

theorem layout3 : roster (representatives 2) = ticketsK3N00 ++ ticketsK3N01 ++ ticketsK3N02 ++ ticketsK3N03 ++ ticketsK3N04 ++ ticketsK3N05 ++ ticketsK3N06 ++ ticketsK3N07 := by decide +kernel
theorem solved3 : Done (representatives 2) catalog (roster (representatives 2)) := by
  rw [layout3]
  exact (((((((doneK3N00.join doneK3N01).join doneK3N02).join doneK3N03).join doneK3N04).join doneK3N05).join doneK3N06).join doneK3N07)
end C1584.Geo.Structural
