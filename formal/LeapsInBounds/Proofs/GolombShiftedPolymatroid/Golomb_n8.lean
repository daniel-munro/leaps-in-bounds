import LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
import LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace LeapsInBounds.Proofs.GolombShiftedPolymatroid.Golomb_n8
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

private def subLbs_8 : List (Nat × Nat) := []
private theorem subLbs_8_valid : SubLbsValid subLbs_8 := by
  intro s _ g _; exact Nat.zero_le _

abbrev p := decPacked 64 0
abbrev dl := CertTree.dual
private def a0 := p 0xe7383
private def a1 := p 0x1e6962108
private def a2 := p 0x6962108
private def a3 := p 0x1a294a
private def a4 := p 0x1e318a
private def a5 := p 0x63182108
private def a6 := p 0xf18c5162106
private def a7 := p 0x1e318c
private def a8 := p 0x1e39cc3cb10830e1882
private def a9 := p 0x1e39cc34910830e1882
private def a10 := p 0x3cb10830e1882
private def a11 := p 0xf1cc60a1082
private def a12 := p 0x39ce
private def a13 := p 0xf1ce60a1082
private def a14 := p 0x3c72905922082
private def a15 := p 0xf3c72905922082
private def a16 := p 0x1cc60a1082
private def a17 := p 0x79e2948
private def a18 := p 0x3c73143988
private def a19 := p 0x78e62873105922082
private def a20 := p 0x1ce70a1082
private def a21 := p 0x18c60a1082
private def a22 := p 0x1238a1082
private def a23 := p 0xe1882
private def a24 := p 0x122082
private def a25 := p 0xb10830e1882
private def a26 := p 0x1e394814a3122082
private def a27 := p 0xa1082
private def a28 := p 0x1e294a
private def a29 := p 0x1e398a1cc4122082
private def a30 := p 0x79a5884205
private def a31 := p 0x1a5884205
private def b0 := dl 10000 [(2500,p 0x1e318a24318818c2)] []
private def b1 := dl 7500 [(2500,a4)] []
private def b2 := dl 10000 [(10000,p 0x529418c6)] []
private def b3 := dl 1 [] []
private def b4 := dl 9999 [(3333,p 0xb1c318818c2)] []
private def b5 := dl 10000 [(1000,p 0xf3cb10830e1882),(1000,p 0xf3cd1483122082)] []
private def b6 := dl 9999 [(1111,p 0x79e68a41842082102),(2222,p 0x7962108)] []
private def b7 := dl 10002 [(1667,p 0x79e314814a3122082)] []
private def b8 := dl 10000 [(2500,p 0x78e628b14830e1882)] []
private def b9 := dl 10000 [(1000,a10),(1000,p 0x3cd1483122082)] []
private def b10 := dl 10000 [(2500,p 0xb14830e1882)] []
private def b11 := dl 10003 [(1429,a14)] []
private def b12 := dl 10003 [(1429,p 0x1e39482c418820c2)] []
private def b13 := dl 10003 [(1429,p 0x3c72902946)] []
private def b14 := dl 10003 [(1429,p 0x2c418820c2)] []
private def b15 := dl 10003 [(1429,p 0x79e39482c418820c2)] []
private def b16 := dl 10003 [(1429,p 0x3c731439882c418820c2)] []
private def b17 := dl 8574 [(1429,a18)] []
private def b18 := dl 10003 [(1429,a19),(714,a16)] []
private def b19 := dl 10000 [(2500,p 0xf1cc5162906)] []
private def b20 := dl 10002 [(1667,a18)] []
private def b21 := dl 10000 [(5000,p 0x58e18c4)] []
private def b22 := dl 10000 [(5000,p 0x38a1082)] []
private def b23 := dl 9996 [(833,p 0x79648e1882),(833,p 0x79e5922082),(833,p 0x59238a1082)] []
private def b24 := dl 10000 [(2500,a10)] []
private def b25 := dl 10000 [(5000,p 0x6922106)] []
private def b26 := dl 10000 [(2500,p 0xf14a40e1882)] []
private def b27 := dl 10000 [(5000,p 0x314a)] []
private def b28 := dl 10002 [(1667,a24)] []
private def b29 := dl 10000 [(1250,a14),(1250,p 0x529438a1082)] []
private def b30 := dl 10003 [(1429,a26)] []
private def b31 := dl 10000 [(5000,p 0x7962948)] []
private def b32 := dl 10000 [(2500,p 0x1e398a24318818c2)] []
private def b33 := dl 10000 [(2500,p 0x24318818c2)] []
private def b34 := dl 10000 [(2500,p 0x78e628b24318818c2)] []
private def b35 := dl 10000 [(10000,p 0x59218c6)] []
private def b36 := dl 10002 [(1667,a29)] []
private def b37 := dl 10000 [(2000,p 0x1e398a24418818c2)] []
private def b38 := dl 10000 [(2000,p 0x24418818c2)] []

private def t0 : CertTree := (.branch false (dl 10003 [(1429,a15),(714,a16)] []) [(1,(.advance 0 2 (.branch false b15 [(2,(dl 10000 [(2500,a17)] [])),(4,(.branch false b16 [(2,b17),(5,(.advance 3 5 (.branch false b14 [(2,.conflictDup 1 4 3 6)])))])),(5,(.branch false b12 [(2,.conflictDup 2 4 5 7),(4,.conflictDup 3 5 5 7)]))]))),(2,(dl 10003 [(1429,p 0x79e394814a3122082),(714,a16)] [])),(4,b18),(5,(.branch false b11 [(1,(.advance 0 2 (.advance 5 7 (.branch false b12 [(2,(.branch false b13 [(4,.conflictDup 1 4 3 6)])),(4,(.branch false b14 [(2,.conflictDup 1 3 3 6)]))])))),(2,.conflictDup 2 4 5 7),(4,.conflictDup 3 5 5 7)]))])
private theorem t0_ok : checkTreeNode 8 34 4 [1,0,0,2,0,0,3] [] subLbs_8 t0 = true := by
  decide

private def t1 : CertTree := (.branch false (dl 10003 [(1429,p 0x3cf3c72905922082),(714,a11)] []) [(1,(dl 10003 [(1429,p 0x1e79e39482c418820c2),(4286,a12)] [])),(2,(dl 10003 [(1429,p 0x1e79e394814a3122082),(714,a11)] [])),(4,(dl 10003 [(1429,p 0x1e78e62873105922082),(714,a11)] [])),(5,(.branch false (dl 10003 [(1429,p 0x1e39cc3c72905922082),(714,a13)] []) [(1,(dl 10003 [(1429,p 0xf1ce61e39482c418820c2),(714,p 0x1e39cc)] [])),(2,(dl 10003 [(1429,p 0xf1ce61e394814a3122082),(714,a13)] [])),(4,(dl 10003 [(1429,p 0xf1ce60e72873905922082),(714,a13)] [])),(6,(.branch false b11 [(1,(.advance 0 2 (.advance 5 7 (.branch false b12 [(2,(.branch false b13 [(4,.conflictDup 0 3 3 6)])),(4,(.branch false b14 [(2,.conflictDup 0 4 3 7)]))])))),(2,.conflictDup 2 4 5 7),(4,.conflictDup 3 5 5 7)]))])),(6,t0)])
private theorem t1_ok : checkTreeNode 8 34 3 [1,0,0,2,0,0,0] [] subLbs_8 t1 = true := by
  dsimp only [t1, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t0_ok]; decide

private def t2 : CertTree := (.branch false b23 [(1,.conflictDup 0 2 5 7),(2,(.advance 5 7 (.branch false b24 [(1,b25),(3,(.branch false b26 [(1,(.advance 0 2 (.branch false b27 [(4,.conflictDup 1 4 3 6)]))),(4,(.branch false b28 [(1,.conflictDup 0 4 2 6)]))])),(4,(.branch false (dl 10000 [(2500,p 0xd10830e1882)] []) [(1,.conflictDup 0 2 4 6),(3,.conflictDup 2 4 4 7)]))]))),(3,(.advance 5 7 (.branch false b29 [(1,(.advance 0 2 (.branch false b2 [(2,(.branch false b3 [(4,.conflictDup 0 3 3 6)])),(4,(.branch false b3 [(2,.conflictDup 2 4 4 7)]))]))),(2,(.branch false b30 [(1,(.advance 0 2 (.branch false b13 [(4,.conflictDup 1 3 3 5)]))),(4,(dl 8574 [(1429,a24)] []))])),(4,b22)]))),(4,(dl 10001 [(3333,a22),(1667,p 0x1a48a1082)] []))])
private theorem t2_ok : checkTreeNode 8 34 4 [1,0,0,0,0,2,3] [] subLbs_8 t2 = true := by
  decide

private def t3 : CertTree := (.branch false (dl 9996 [(833,p 0x3c739879648e1882),(833,p 0x3c739879e5922082),(833,p 0x3c739859238a1082)] []) [(1,(dl 9999 [(2222,p 0x3c739859218c6),(1111,p 0x1e39cc3cd24418820c2),(1111,p 0x3c739869218c6)] [])),(2,(.branch false (dl 9996 [(714,a8),(714,a9),(714,p 0x1e39cc3cf1883122082)] []) [(1,(dl 9996 [(714,p 0x3c73987962106),(714,p 0x3c73986922106),(714,p 0xf1ce61e78c41842082102)] [])),(3,(dl 9996 [(714,p 0x78e730f14a40e1882),(714,p 0x1e39cc18a50e1882),(714,p 0xf1ce61e394818a3122082)] [])),(4,(dl 9996 [(714,p 0xf1ce60e728b10830e1882),(714,p 0x78e730910830e1882),(714,p 0xf1ce60e728f1883122082)] [])),(6,(.branch false (dl 9996 [(714,a10),(714,p 0x34910830e1882),(714,p 0x3cf1883122082)] []) [(1,.conflictDup 0 2 5 7),(3,(.advance 5 7 (.branch false (dl 10000 [(1000,p 0x18a50e1882),(1000,p 0x1e394818a3122082)] []) [(1,.conflictDup 0 2 2 4),(4,(dl 10000 [(1000,a23),(1000,a24)] []))]))),(4,(dl 9996 [(714,a25),(714,p 0x910830e1882),(714,p 0xf1883122082)] []))]))])),(3,(.branch false (dl 10002 [(1667,p 0x1e39cc3c72904922082)] []) [(1,(dl 10002 [(1667,p 0xf1ce61e394824418820c2)] [])),(2,(dl 10002 [(1667,p 0x78e730f1ca4122082)] [])),(4,(dl 10002 [(1667,p 0xf1ce60e72873904922082)] [])),(6,(.branch false (dl 10002 [(1667,p 0x3c72904922082)] []) [(1,.conflictDup 0 2 5 7),(2,(dl 10003 [(1429,a26),(714,a27)] [])),(4,b22)]))])),(4,(dl 10005 [(1364,p 0x1e39cc1ce51648e1882),(455,p 0x1e39cc1ce51e68e1882),(1364,p 0x1e39cc1ce51638a1082)] [])),(6,t2)])
private theorem t3_ok : checkTreeNode 8 34 3 [1,0,0,0,0,2,0] [] subLbs_8 t3 = true := by
  dsimp only [t3, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t2_ok]; decide

private def t4 : CertTree := (.branch false (dl 10000 [(1250,a15),(1250,p 0x3c529438a1082)] []) [(1,(.advance 0 2 (.branch false b15 [(2,b31),(4,(.branch false b16 [(2,b17),(5,.conflictDup 3 5 5 7)])),(5,(.branch false b12 [(2,(.advance 5 7 (.branch false (dl 9999 [(3333,p 0x1a2948)] []) [(4,.conflictDup 0 3 3 5)]))),(4,(.advance 5 7 (.branch false b14 [(2,.conflictDup 1 4 3 6)])))]))]))),(2,(.branch false b7 [(1,(dl 10003 [(1429,p 0xf3c62902946),(1429,a28)] [])),(4,b36),(5,.conflictDup 2 4 5 7)])),(4,(.branch false b18 [(1,(.advance 0 2 (.advance 3 5 (.branch false b16 [(2,b17),(5,(.branch false b14 [(2,.conflictDup 0 3 3 6)]))])))),(2,(dl 10002 [(1429,a29),(714,a16)] [])),(5,.conflictDup 3 5 5 7)])),(5,(.branch false b29 [(1,.conflictDup 0 2 5 7),(2,(.advance 5 7 (.branch false (dl 10000 [(1250,a26),(1250,p 0x14a50a1082)] []) [(1,.conflictDup 0 2 2 4),(4,(dl 10000 [(1250,a24),(1250,a27)] []))]))),(4,(dl 10000 [(2500,p 0x48e1882)] []))]))])
private theorem t4_ok : checkTreeNode 8 34 4 [1,0,0,3,0,0,2] [] subLbs_8 t4 = true := by
  decide

private def t5 : CertTree := (.advance 0 2 (.branch false (dl 9996 [(833,p 0xf3cb24318818c2),(833,p 0xf3cf2c418820c2),(833,p 0x1e59218c6)] []) [(2,(dl 10000 [(10000,a2)] [])),(3,(.branch false (dl 10000 [(2500,p 0x79e294824318818c2)] []) [(2,b31),(4,(.branch false b32 [(2,.conflictDup 0 3 3 5),(5,(.branch false b33 [(2,.conflictDup 1 3 3 5)]))])),(5,(.branch false b2 [(2,(.advance 5 7 (.branch false b3 [(4,.conflictDup 1 4 4 6)]))),(4,(.advance 5 7 (.branch false b3 [(2,.conflictDup 1 3 3 5)])))]))])),(4,(.branch false b34 [(2,(.branch false (dl 9999 [(3333,a6)] []) [(3,(.branch false (dl 9999 [(3333,a4)] []) [(5,.conflictDup 0 5 3 7)])),(5,.conflictDup 1 3 5 7)])),(3,(.branch false b32 [(2,.conflictDup 0 3 3 5),(5,(.branch false b33 [(2,.conflictDup 1 3 3 5)]))])),(5,(.branch false (dl 10000 [(10000,p 0x1218c6)] []) [(2,.conflictDup 0 3 4 6),(3,(.advance 5 7 (.branch false b3 [(2,.conflictDup 1 3 3 5)])))]))])),(5,b35)]))
private theorem t5_ok : checkTreeNode 8 34 4 [1,3,0,0,0,0,2] [] subLbs_8 t5 = true := by
  decide

private def t6 : CertTree := (.branch false (dl 10003 [(1207,p 0xf1cc51648e1882),(690,p 0xf1cc51e5922082),(172,p 0x10840a1082),(345,p 0xf18c51638a1082)] []) [(1,(.advance 0 2 (.branch false b34 [(2,(.branch false (dl 10000 [(2500,p 0xf1cc5162106)] []) [(3,.conflictDup 1 3 3 5),(5,.conflictDup 1 3 4 6)])),(3,(.branch false b32 [(2,(.branch false b20 [(5,.conflictDup 1 4 3 6)])),(5,.conflictDup 3 5 5 7)])),(5,b21)]))),(2,(.branch false b8 [(1,(.advance 0 2 (.branch false b19 [(3,.conflictDup 0 3 3 5),(5,.conflictDup 0 3 4 6)]))),(3,b36),(5,(.branch false b10 [(1,.conflictDup 1 3 4 7),(3,.conflictDup 2 4 4 7)]))])),(3,(.branch false (dl 10004 [(1364,a19),(455,p 0x3c631438a1082),(455,a21)] []) [(1,(.advance 0 2 (.advance 3 5 (.branch false b16 [(2,b17),(5,(.branch false b14 [(2,.conflictDup 0 3 3 6)]))])))),(2,b36),(5,.conflictDup 3 5 5 7)])),(5,(dl 10000 [(5000,p 0x1638a1082)] []))])
private theorem t6_ok : checkTreeNode 8 34 4 [1,0,0,0,3,0,2] [] subLbs_8 t6 = true := by
  decide

private def t7 : CertTree := (.branch false b23 [(1,.conflictDup 0 2 5 7),(2,(.advance 5 7 (.branch false b24 [(1,b25),(3,(.branch false b26 [(1,(.advance 0 2 (.branch false b27 [(4,.conflictDup 0 4 3 6)]))),(4,.conflictDup 2 4 4 6)])),(4,(.branch false (dl 10000 [(2500,a25)] []) [(1,.conflictDup 1 3 4 7),(3,.conflictDup 2 4 4 7)]))]))),(3,(.advance 5 7 (.branch false b29 [(1,(.advance 0 2 (.branch false b2 [(2,(.branch false b3 [(4,.conflictDup 1 4 3 7)])),(4,(.branch false b3 [(2,.conflictDup 1 3 3 6)]))]))),(2,(.branch false b30 [(1,(.advance 0 2 (.branch false b13 [(4,.conflictDup 1 3 3 5)]))),(4,.conflictDup 2 4 4 6)])),(4,(dl 10000 [(5000,p 0x48a1082)] []))]))),(4,(dl 10000 [(2500,a22),(2500,p 0x1648a1082)] []))])
private theorem t7_ok : checkTreeNode 8 34 4 [1,0,0,0,0,3,2] [] subLbs_8 t7 = true := by
  decide

private def t8 : CertTree := (.branch false (dl 9996 [(833,p 0x1e79648e1882),(833,p 0x1e79e5922082),(833,p 0x1e59238a1082)] []) [(1,t5),(2,(.branch false b5 [(1,b6),(3,(.branch false b7 [(1,(dl 10000 [(5000,a28)] [])),(4,b36),(5,.conflictDup 2 4 5 7)])),(4,(.branch false b8 [(1,(.advance 0 2 (.branch false b19 [(3,(dl 10000 [(2500,p 0x1e398a)] [])),(5,.conflictDup 0 3 5 7)]))),(3,b36),(5,(.branch false b10 [(1,.conflictDup 1 3 4 6),(3,.conflictDup 2 4 4 6)]))])),(5,(.branch false b9 [(1,.conflictDup 0 2 5 7),(3,(.advance 5 7 (.branch false (dl 10002 [(1667,p 0x1e314814a3122082)] []) [(1,.conflictDup 0 2 2 4),(4,b28)]))),(4,(.advance 5 7 (.branch false (dl 10000 [(1250,a25),(1250,p 0xd14830e1882)] []) [(1,.conflictDup 0 3 4 7),(3,(.branch false (dl 10000 [(2500,a23)] []) [(1,.conflictDup 0 4 2 6)]))])))]))])),(3,t4),(4,t6),(5,t7)])
private theorem t8_ok : checkTreeNode 8 34 3 [1,0,0,0,0,0,2] [] subLbs_8 t8 = true := by
  dsimp only [t8, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t4_ok, t5_ok, t6_ok, t7_ok]; decide

private def t9 : CertTree := (.advance 0 2 (.branch false (dl 10000 [(2500,a1),(2500,p 0x3cf34b24318818c2)] []) [(2,(dl 10000 [(2500,a1),(2500,p 0x79e6962106)] [])),(3,(dl 10000 [(2500,p 0x79a294a),(2500,p 0x1e79a294824318818c2)] [])),(4,(dl 10000 [(2500,p 0x3c63182108),(2500,p 0x1e78c628b24318818c2)] [])),(5,(dl 10000 [(2500,p 0x1ce7162108),(2500,p 0x1e39cc34b24318818c2)] [])),(6,(.branch false (dl 10000 [(2500,a2),(2500,p 0xf34b24318818c2)] []) [(2,(dl 10000 [(2500,a2),(2500,p 0x1e6962106)] [])),(3,(.branch false (dl 10000 [(2500,a3),(2500,p 0x79a294824318818c2)] []) [(2,(dl 10000 [(2500,a3),(2500,p 0x79a2948)] [])),(4,(.branch false b0 [(2,b1),(5,.conflictDup 3 5 5 7)])),(5,(.branch false b2 [(2,.conflictDup 0 3 5 7),(4,(.branch false b3 [(2,.conflictDup 1 5 3 7)]))]))])),(4,(.branch false (dl 10000 [(2500,a5),(2500,p 0x78c628b24318818c2)] []) [(2,(dl 10000 [(2500,a5),(2500,a6)] [])),(3,(.branch false b0 [(2,b1),(5,.conflictDup 3 5 5 7)])),(5,b4)])),(5,(.branch false (dl 9999 [(3333,p 0x162108),(3333,p 0x3491c318818c2)] []) [(2,.conflictDup 0 3 5 7),(3,(.branch false b2 [(2,.conflictDup 1 3 5 7),(4,(.branch false b3 [(2,.conflictDup 1 4 4 7)]))])),(4,(dl 9999 [(3333,p 0x2108),(3333,p 0x91c318818c2)] []))]))]))]))
private theorem t9_ok : checkTreeNode 8 34 3 [1,2,0,0,0,0,0] [] subLbs_8 t9 = true := by
  decide

private def t10 : CertTree := (.branch false (dl 9996 [(833,p 0x79e79648e1882),(833,p 0x79e79e5922082),(833,p 0x79e59238a1082)] []) [(1,t9),(2,(.branch false (dl 10000 [(1000,p 0x3cf3cb10830e1882),(1000,a7),(1000,p 0x3cf3cd1483122082)] []) [(1,(dl 10000 [(1000,p 0x79e7962106),(1000,a7),(1000,p 0x1e79e68a41842082102)] [])),(3,(dl 10000 [(1000,p 0xf3cf14a40e1882),(1000,a7),(1000,p 0x1e79e314814a3122082)] [])),(4,(dl 10000 [(1000,p 0x1e78e628b10830e1882),(1000,a7),(1000,p 0x1e78e628d1483122082)] [])),(5,(dl 9998 [(833,a8),(417,a9),(833,p 0x1e39cc3cd1883122082)] [])),(6,(.branch false b5 [(1,b6),(3,b7),(4,b8),(5,(.branch false b9 [(1,.conflictDup 1 3 5 7),(3,.conflictDup 2 4 5 7),(4,b10)]))]))])),(3,t1),(4,(.branch false (dl 10000 [(1000,a20),(2000,p 0x3cf1cc51a58e1882)] []) [(1,(dl 10000 [(4000,a12),(2000,p 0x1e78e628d2c318818c2)] [])),(2,(dl 10000 [(1000,a20),(2000,p 0x1e78e628d14830e1882)] [])),(3,(dl 10000 [(1000,a20),(2000,p 0x1e78e628631058e1882)] [])),(5,(dl 10000 [(1000,a20),(2000,p 0x1e39cc1ce51a58e1882)] [])),(6,(.branch false (dl 10000 [(2000,p 0xf1cc51a58e1882)] []) [(1,(.advance 0 2 (.branch false (dl 10000 [(2000,p 0x78e628d2c318818c2)] []) [(2,(.branch false b19 [(3,b20),(5,.conflictDup 1 3 5 7)])),(3,(.branch false (dl 10000 [(2000,p 0x3c731431882c318818c2)] []) [(2,(dl 10000 [(2000,p 0x3c73143188)] [])),(5,(dl 10000 [(10000,p 0x18c6)] []))])),(5,b21)]))),(2,b8),(3,(dl 10003 [(1154,a19),(385,p 0x78e628731058e1882),(769,a21)] [])),(5,(dl 10002 [(1667,p 0x1a58e1882),(1667,a22)] []))]))])),(5,t3),(6,t8)])
private theorem t10_ok : checkTreeNode 8 34 2 [1,0,0,0,0,0,0] [] subLbs_8 t10 = true := by
  dsimp only [t10, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t1_ok, t3_ok, t8_ok, t9_ok]; decide

private def t11 : CertTree := (.branch true (dl 9997 [(833,p 0xf3cf2c91c7),(833,p 0xf3cf3cb249),(833,p 0xf3cb247145),(2500,a0)] []) [(0,t10),(1,(.branch false (dl 10000 [(2000,p 0x79e7964883107),(2000,a30)] []) [(0,(dl 10000 [(2000,p 0x3cf3cb24418818c2),(2000,a1),(2000,a12)] [])),(2,(dl 10000 [(2000,p 0x3cf3cb1083084107),(2000,a30)] [])),(3,(dl 10000 [(1250,p 0x3cf3c72905883109),(1250,p 0x3cf14a5063185),(2500,a0)] [])),(4,(dl 10002 [(667,p 0xf18c6084205),(1333,p 0x3cf1cc5164863107),(667,p 0x3cf1cc51e5883109),(2000,a0)] [])),(5,(dl 10004 [(667,p 0x3c73987964863107),(667,p 0x3c739879e5883109),(2667,p 0xf1ce6164863185)] [])),(6,(.branch false (dl 10000 [(2000,p 0x1e7964883107),(2000,a31)] []) [(0,(.advance 0 2 (.branch false (dl 10000 [(2000,p 0xf3cb24418818c2),(2000,a2)] []) [(2,(dl 10000 [(2000,p 0x3cf2c420c2104),(2000,a2)] [])),(3,(.branch false (dl 10000 [(2000,p 0x79e294824418818c2),(2000,a3)] []) [(2,(dl 10000 [(2000,a17),(2000,a3)] [])),(4,(.branch false b37 [(2,.conflictDup 0 3 3 5),(5,(.branch false b38 [(2,.conflictDup 1 5 3 7)]))])),(5,(.branch false b2 [(2,.conflictDup 1 3 5 7),(4,(.advance 5 7 (.branch false b3 [(2,.conflictDup 0 4 3 6)])))]))])),(4,(.branch false (dl 10000 [(2000,p 0x78e628b24418818c2),(2000,a5)] []) [(2,(dl 10000 [(2000,p 0x1e398a2c420c2104),(2000,a5)] [])),(3,(.branch false b37 [(2,.conflictDup 0 3 3 5),(5,(.branch false b38 [(2,.conflictDup 0 4 3 6)]))])),(5,b4)])),(5,b35)]))),(2,(dl 10000 [(2000,p 0xf3cb1083084107),(2000,a31)] [])),(3,(dl 10002 [(1667,p 0xf3c72904883109)] [])),(4,(dl 9998 [(417,p 0xf1cc5163863105),(833,p 0xf1cc51e58a3109),(833,p 0xf1cc5163863107)] [])),(5,(dl 10000 [(2000,p 0x7964883107),(2000,p 0x5884205)] []))]))])),(2,(dl 10000 [(2000,a0),(2000,p 0x78c6303),(2000,p 0x79e7962906247)] [])),(3,(dl 10003 [(1429,p 0x79e78e520b249),(2857,a0),(714,p 0x1e398c145)] []))])
private theorem t11_ok : checkTreeNode 8 34 1 [0,0,0,0,0,0,0] [] subLbs_8 t11 = true := by
  dsimp only [t11, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t10_ok]; decide

private def root_8 : CertTree := t11
private theorem root_8_ok : checkTree 8 34 subLbs_8 root_8 = true := by
  unfold checkTree root_8; have hr := t11_ok; simpa [fgInit] using hr

/-- Certified shifted-rank polymatroid lower bound `G(8) >= 34` (`464` tree nodes). -/
theorem gap_lower_8 : GolombGapLowerBound 8 34 :=
  golombGapLowerBound_of_checkTree subLbs_8_valid root_8_ok

/-- Official `LeapsInBounds.Golomb.LowerBound 8 34` theorem. -/
theorem lower_8 : LowerBound 8 34 :=
  lowerBound_of_golombGapLowerBound (by decide) gap_lower_8

end LeapsInBounds.Proofs.GolombShiftedPolymatroid.Golomb_n8
