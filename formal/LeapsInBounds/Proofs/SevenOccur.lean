import LeapsInBounds.Proofs.SevenBase
import LeapsInBounds.Proofs.SevenLinkG2
import LeapsInBounds.Proofs.SevenLinkG0
import LeapsInBounds.Proofs.SevenLinkG1
import LeapsInBounds.Proofs.SevenLinkG5
import LeapsInBounds.Proofs.SevenLinkG3
import LeapsInBounds.Proofs.SevenLinkG4
import LeapsInBounds.Proofs.SevenLinkG6
import LeapsInBounds.Proofs.SevenLinkG7
import LeapsInBounds.Proofs.SevenLinkG8
import LeapsInBounds.Proofs.SevenLinkG9

namespace LeapsInBounds.Proofs.Seven
set_option maxHeartbeats 500000000
set_option maxRecDepth 140000

theorem pairs12 : pool12.all excludes = true := by
  simp only [pool12,List.all_cons,List.all_nil,Bool.and_eq_true]
  exact ⟨LinkG0,LinkG1,LinkG2,LinkG3,LinkG4,LinkG5,LinkG6,LinkG7,LinkG8,LinkG9,True.intro⟩

end LeapsInBounds.Proofs.Seven
