import LeapsInBounds.Proofs.Geo.Structural.K1N00
import LeapsInBounds.Proofs.Geo.Structural.K1N01
import LeapsInBounds.Proofs.Geo.Structural.K1N02
import LeapsInBounds.Proofs.Geo.Structural.K1N03
import LeapsInBounds.Proofs.Geo.Structural.K1N04
import LeapsInBounds.Proofs.Geo.Structural.K1N05
import LeapsInBounds.Proofs.Geo.Structural.K1N06
import LeapsInBounds.Proofs.Geo.Structural.K1N07
import LeapsInBounds.Proofs.Geo.Structural.K1N08
import LeapsInBounds.Proofs.Geo.Structural.K1N09
import LeapsInBounds.Proofs.Geo.Structural.K1N10
import LeapsInBounds.Proofs.Geo.Structural.K1N11
namespace C1584.Geo.Structural
open Packed StarTable
set_option maxRecDepth 131072
set_option maxHeartbeats 1500000000
set_option Elab.async false

theorem layout1 : roster (representatives 0) = ticketsK1N00 ++ ticketsK1N01 ++ ticketsK1N02 ++ ticketsK1N03 ++ ticketsK1N04 ++ ticketsK1N05 ++ ticketsK1N06 ++ ticketsK1N07 ++ ticketsK1N08 ++ ticketsK1N09 ++ ticketsK1N10 ++ ticketsK1N11 := by decide +kernel
theorem solved1 : Done (representatives 0) ClassOne.catalog (roster (representatives 0)) := by
  rw [layout1]
  exact (((((((((((doneK1N00.join doneK1N01).join doneK1N02).join doneK1N03).join doneK1N04).join doneK1N05).join doneK1N06).join doneK1N07).join doneK1N08).join doneK1N09).join doneK1N10).join doneK1N11)
end C1584.Geo.Structural
