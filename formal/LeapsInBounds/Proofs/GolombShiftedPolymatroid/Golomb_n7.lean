import LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
import LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace LeapsInBounds.Proofs.GolombShiftedPolymatroid.Golomb_n7
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

private def subLbs_7 : List (Nat × Nat) := []
private theorem subLbs_7_valid : SubLbsValid subLbs_7 := by
  intro s _ g _; exact Nat.zero_le _

abbrev p := decPacked 64 0
abbrev dl := CertTree.dual
private def a0 := p 0xc6303
private def a1 := p 0xd14a50a1082
private def a2 := p 0x14a50a1082
private def a3 := p 0x1a58e1882
private def a4 := p 0x1238a1082
private def a5 := p 0xd14830e1882
private def a6 := p 0x10840a1082
private def a7 := p 0xe1882
private def b0 := dl 10000 [(5000,p 0x6922106)] []
private def b1 := dl 10002 [(1667,p 0x1a314818a3122082)] []
private def b2 := dl 10000 [(5000,p 0x48a1082)] []
private def b3 := dl 1 [] []
private def b4 := dl 10000 [(2500,a7)] []

private def t0 : CertTree := (.branch false (dl 10000 [(2500,p 0x69a48e1882)] []) [(1,(.advance 0 2 (.branch false (dl 10000 [(10000,p 0x59218c6)] []) [(2,(dl 10000 [(5000,p 0x1a2108)] [])),(3,(.branch false (dl 10000 [(10000,p 0x529418c6)] []) [(2,(.branch false b3 [(4,.conflictDup 1 4 3 6)])),(4,(.branch false b3 [(2,.conflictDup 0 3 3 5)]))])),(4,(dl 10000 [(10000,p 0x1218c6)] []))]))),(2,(.branch false (dl 10000 [(2500,p 0x34d10830e1882)] []) [(1,b0),(3,b1),(4,(.branch false (dl 10000 [(1250,a5),(1250,p 0xb10830e1882)] []) [(1,.conflictDup 0 2 4 6),(3,(dl 10000 [(1250,a7),(1250,a7)] []))]))])),(3,(.branch false (dl 10000 [(2500,p 0x34629048e1882)] []) [(1,(.advance 0 2 (.branch false (dl 10000 [(2500,p 0x1a314824318818c2)] []) [(2,(.branch false (dl 10000 [(2500,p 0x1a3148)] []) [(4,.conflictDup 1 3 3 5)])),(4,(.branch false (dl 10000 [(2500,p 0x24318818c2)] []) [(2,.conflictDup 1 3 3 6)]))]))),(2,b1),(4,b2)])),(4,(.branch false (dl 10002 [(1667,a4),(1667,a3)] []) [(1,.conflictDup 0 2 4 6),(2,(.advance 4 6 (.branch false (dl 10002 [(1667,a6),(1667,a5)] []) [(1,(.advance 0 2 (.branch false b3 [(3,.conflictDup 0 3 3 5)]))),(3,(.branch false b4 [(1,.conflictDup 1 3 3 6)]))]))),(3,b2)]))])
private theorem t0_ok : checkTreeNode 7 25 3 [1,0,0,0,0,2] [] subLbs_7 t0 = true := by
  decide

private def t1 : CertTree := (.branch false (dl 10000 [(2500,p 0x1a69a48e1882)] []) [(1,(dl 10000 [(2500,p 0x318c),(2500,p 0x6962108),(2500,p 0xd34b24318818c2)] [])),(2,(.branch false (dl 10000 [(2500,p 0xd34b14830e1882)] []) [(1,(dl 10000 [(2500,p 0x1a6962906)] [])),(3,(dl 10000 [(2500,p 0x69a294814a30e1882)] [])),(4,(dl 10000 [(2500,p 0x68c628b14830e1882)] [])),(5,(.branch false (dl 10000 [(2500,p 0x34b14830e1882)] []) [(1,b0),(3,b1),(4,(.branch false (dl 10000 [(2500,p 0xb14830e1882)] []) [(1,.conflictDup 1 3 4 6),(3,.conflictDup 2 4 4 6)]))]))])),(3,(.branch false (dl 9996 [(882,p 0xd34629048a1082),(588,a1),(1176,p 0xd3462905922082)] []) [(1,(dl 9996 [(882,p 0xd34629020c6),(588,p 0x1a294a),(1176,p 0x69a31482c418820c2)] [])),(2,(dl 9996 [(882,p 0x34d18a40a1082),(588,a1),(1176,p 0x69a314814a3122082)] [])),(4,(dl 9996 [(882,p 0x68c628631048a1082),(588,p 0x18c60a1082),(1176,p 0x68c62863105922082)] [])),(5,(.branch false (dl 9996 [(882,p 0x34629048a1082),(588,a2),(1176,p 0x3462905922082)] []) [(1,(.advance 0 2 (.branch false (dl 10003 [(1429,p 0x1a31482c418820c2)] []) [(2,(dl 7145 [(1429,p 0x3462902946)] [])),(4,(.branch false (dl 10003 [(1429,p 0x2c418820c2)] []) [(2,.conflictDup 1 3 3 6)]))]))),(2,(dl 9996 [(882,p 0xd18a40a1082),(588,a2),(1176,p 0x1a314814a3122082)] [])),(4,b2)]))])),(4,(.branch false (dl 10002 [(1667,p 0xd18c51a58e1882),(1667,p 0xd18c51238a1082)] []) [(1,(dl 10000 [(2000,p 0xd18c51218c6),(2000,p 0x68c628d24318818c2)] [])),(2,(dl 10000 [(1250,p 0x68c628d14830e1882),(1250,p 0x68c628b10830e1882)] [])),(3,(dl 10002 [(1667,p 0x68c628631058e1882),(1667,p 0x34631438a1082)] [])),(5,(.branch false (dl 10002 [(1667,a3),(1667,a4)] []) [(1,.conflictDup 0 2 4 6),(2,(.advance 4 6 (.branch false (dl 10002 [(1667,a5),(1667,a6)] []) [(1,(.advance 0 2 (.branch false b3 [(3,.conflictDup 1 3 3 5)]))),(3,b4)]))),(3,(dl 10002 [(1667,p 0x58e1882),(1667,p 0x38a1082)] []))]))])),(5,t0)])
private theorem t1_ok : checkTreeNode 7 25 2 [1,0,0,0,0,0] [] subLbs_7 t1 = true := by
  dsimp only [t1, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t0_ok]; decide

private def t2 : CertTree := (.branch true (dl 10000 [(2500,p 0x34d3491c7),(2500,a0)] []) [(0,t1),(1,(dl 10003 [(1429,p 0x1a5884205),(1429,p 0x1a6923863105),(1429,p 0x1a69a4883107)] [])),(2,(dl 9999 [(2222,a0),(1111,p 0x1a69a3106247),(1111,p 0x1a69221061c7),(1111,p 0x68a5283)] []))])
private theorem t2_ok : checkTreeNode 7 25 1 [0,0,0,0,0,0] [] subLbs_7 t2 = true := by
  dsimp only [t2, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t1_ok]; decide

private def root_7 : CertTree := t2
private theorem root_7_ok : checkTree 7 25 subLbs_7 root_7 = true := by
  unfold checkTree root_7; have hr := t2_ok; simpa [fgInit] using hr

/-- Certified shifted-rank polymatroid lower bound `G(7) >= 25` (`103` tree nodes). -/
theorem gap_lower_7 : GolombGapLowerBound 7 25 :=
  golombGapLowerBound_of_checkTree subLbs_7_valid root_7_ok

/-- Official `LeapsInBounds.Golomb.LowerBound 7 25` theorem. -/
theorem lower_7 : LowerBound 7 25 :=
  lowerBound_of_golombGapLowerBound (by decide) gap_lower_7

end LeapsInBounds.Proofs.GolombShiftedPolymatroid.Golomb_n7
