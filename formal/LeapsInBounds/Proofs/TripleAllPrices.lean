import LeapsInBounds.Proofs.TriplePrice00
import LeapsInBounds.Proofs.TriplePrice01
import LeapsInBounds.Proofs.TriplePrice02
import LeapsInBounds.Proofs.TriplePrice03
import LeapsInBounds.Proofs.TriplePrice04
import LeapsInBounds.Proofs.TriplePrice05
import LeapsInBounds.Proofs.TriplePrice06
import LeapsInBounds.Proofs.TriplePrice07
import LeapsInBounds.Proofs.TriplePrice08
import LeapsInBounds.Proofs.TriplePrice09
import LeapsInBounds.Proofs.TriplePrice10
import LeapsInBounds.Proofs.TriplePrice11
import LeapsInBounds.Proofs.TriplePrice12
import LeapsInBounds.Proofs.TriplePrice13
import LeapsInBounds.Proofs.TriplePrice14
import LeapsInBounds.Proofs.TriplePrice15
import LeapsInBounds.Proofs.TriplePrice16
import LeapsInBounds.Proofs.TriplePrice17
import LeapsInBounds.Proofs.TriplePrice18
import LeapsInBounds.Proofs.TriplePrice19
import LeapsInBounds.Proofs.TriplePrice20
import LeapsInBounds.Proofs.TriplePrice21
import LeapsInBounds.Proofs.TriplePrice22
import LeapsInBounds.Proofs.TriplePrice23
import LeapsInBounds.Proofs.TriplePrice24
import LeapsInBounds.Proofs.TriplePrice25
import LeapsInBounds.Proofs.TriplePrice26
import LeapsInBounds.Proofs.TriplePrice27
import LeapsInBounds.Proofs.TriplePrice28
import LeapsInBounds.Proofs.TriplePrice29
import LeapsInBounds.Proofs.TriplePrice30
import LeapsInBounds.Proofs.TriplePrice31
import LeapsInBounds.Proofs.TriplePrice32
import LeapsInBounds.Proofs.TriplePrice33
import LeapsInBounds.Proofs.TriplePrice34
import LeapsInBounds.Proofs.TriplePrice35

namespace LeapsInBounds.Proofs.TripleLinks
open Finset LeapsInBounds.CoveringDesign LeapsInBounds.Proofs.CoveringDesignCounts
set_option maxHeartbeats 1600000

set_option maxRecDepth 100000
set_option synthInstance.maxSize 1024
attribute [local instance 2400] List.decidableBAll
def orbits : List OrderData :=
  (orbit0 ++ (orbit1 ++ (orbit2 ++ (orbit3 ++ (orbit4 ++ (orbit5 ++ (orbit6 ++ (orbit7 ++ (orbit8 ++ (orbit9 ++ (orbit10 ++ (orbit11 ++ (orbit12 ++ (orbit13 ++ (orbit14 ++ (orbit15 ++ (orbit16 ++ (orbit17 ++ (orbit18 ++ (orbit19 ++ (orbit20 ++ (orbit21 ++ (orbit22 ++ (orbit23 ++ (orbit24 ++ (orbit25 ++ (orbit26 ++ (orbit27 ++ (orbit28 ++ (orbit29 ++ (orbit30 ++ (orbit31 ++ (orbit32 ++ (orbit33 ++ (orbit34 ++ orbit35)))))))))))))))))))))))))))))))))))

theorem checked (c : OrderData) (h : c ∈ orbits) : Certified c := by
  simp only [orbits,List.mem_append] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact cert0 c h
  · exact cert1 c h
  · exact cert2 c h
  · exact cert3 c h
  · exact cert4 c h
  · exact cert5 c h
  · exact cert6 c h
  · exact cert7 c h
  · exact cert8 c h
  · exact cert9 c h
  · exact cert10 c h
  · exact cert11 c h
  · exact cert12 c h
  · exact cert13 c h
  · exact cert14 c h
  · exact cert15 c h
  · exact cert16 c h
  · exact cert17 c h
  · exact cert18 c h
  · exact cert19 c h
  · exact cert20 c h
  · exact cert21 c h
  · exact cert22 c h
  · exact cert23 c h
  · exact cert24 c h
  · exact cert25 c h
  · exact cert26 c h
  · exact cert27 c h
  · exact cert28 c h
  · exact cert29 c h
  · exact cert30 c h
  · exact cert31 c h
  · exact cert32 c h
  · exact cert33 c h
  · exact cert34 c h
  · exact cert35 c h

def orders : List OrderData :=
  leftPairs.flatMap fun a => rightPairs.flatMap fun b =>
    leftTri.flatMap fun c => rightTri.map fun d => (a,b,c,d)

set_option maxHeartbeats 15000000 in
theorem catalog : ∀ p ∈ orders, p ∈ orbits := by decide +kernel

theorem covered {g : Label} (h : Compatible g) : Certified (encode g) := by
  obtain ⟨a,b,c,d⟩ := listed h
  apply checked
  apply catalog
  exact List.mem_flatMap.mpr ⟨_,a,List.mem_flatMap.mpr ⟨_,b,
    List.mem_flatMap.mpr ⟨_,c,List.mem_map.mpr ⟨_,d,rfl⟩⟩⟩⟩


end LeapsInBounds.Proofs.TripleLinks
