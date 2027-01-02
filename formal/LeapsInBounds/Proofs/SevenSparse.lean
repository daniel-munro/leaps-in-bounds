import LeapsInBounds.Proofs.SevenThin12G0
import LeapsInBounds.Proofs.SevenThin12G1
import LeapsInBounds.Proofs.SevenThin12G2
import LeapsInBounds.Proofs.SevenThin12G3
import LeapsInBounds.Proofs.SevenThin12G4
import LeapsInBounds.Proofs.SevenThin12G5
import LeapsInBounds.Proofs.SevenThin12G6
import LeapsInBounds.Proofs.SevenThin12G7
import LeapsInBounds.Proofs.SevenThin12G8
import LeapsInBounds.Proofs.SevenThin12G9
import LeapsInBounds.Proofs.SevenThin13G0

namespace LeapsInBounds.Proofs.Seven
set_option maxHeartbeats 500000000
set_option maxRecDepth 140000

theorem scarce12 : (pool12.all (scarce 4)) = true := by
  simp only [pool12, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨thin12_0,thin12_1,thin12_2,thin12_3,thin12_4,thin12_5,thin12_6,thin12_7,thin12_8,thin12_9,True.intro⟩

theorem scarce13 : (pool13.all (scarce 3)) = true := by
  simp only [pool13, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨thin13_0,True.intro⟩


end LeapsInBounds.Proofs.Seven
