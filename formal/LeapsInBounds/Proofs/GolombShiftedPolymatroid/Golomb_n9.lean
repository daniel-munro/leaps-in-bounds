import LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
import LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace LeapsInBounds.Proofs.GolombShiftedPolymatroid.Golomb_n9
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

private def subLbs_9 : List (Nat × Nat) := []
private theorem subLbs_9_valid : SubLbsValid subLbs_9 := by
  intro s _ g _; exact Nat.zero_le _

abbrev p := decPacked 64 0
abbrev dl := CertTree.dual
private def a0 := p 0x108403
private def a1 := p 0x114513cd24418820c2
private def a2 := p 0x111ce7162108
private def a3 := p 0x1144f34b1c318818c2
private def a4 := p 0x1ce7162108
private def a5 := p 0x739c294a
private def a6 := p 0x1e318c
private def a7 := p 0x1120e61e314824418820c2
private def a8 := p 0x1e314824418820c2
private def a9 := p 0x739c2108
private def a10 := p 0x2278c628b1c318818c2
private def a11 := p 0x3c63182108
private def a12 := p 0x113c63142908
private def a13 := p 0x1144831468a41852082902
private def a14 := p 0x88e730b1c318818c2
private def a15 := p 0x4473982908
private def a16 := p 0x44839841ca2c418820c2
private def a17 := p 0x78c628b1c318818c2
private def a18 := p 0xb1c318818c2
private def a19 := p 0x111ce70a1082
private def a20 := p 0x114513c72905922082
private def a21 := p 0x2239ce
private def a22 := p 0x21080a1082
private def a23 := p 0x4210
private def a24 := p 0x1ce70a1082
private def a25 := p 0x2289e31482c418820c2
private def a26 := p 0x4513c62902946
private def a27 := p 0x89a294a
private def a28 := p 0x1144831441882c518828c2
private def a29 := p 0x1120e62239482c418820c2
private def a30 := p 0x2241cc3c62902946
private def a31 := p 0x839c294a
private def a32 := p 0x890730839441c834518828c2
private def a33 := p 0x2239482c418820c2
private def a34 := p 0x1e31482c418820c2
private def a35 := p 0x89e31482c418820c2
private def a36 := p 0x44631838a1082
private def a37 := p 0x2241cc3c62904922082
private def a38 := p 0x39ce
private def a39 := p 0x1a294a
private def a40 := p 0x890839120c51658e1882
private def a41 := p 0x44841c890628b14830e1882
private def a42 := p 0x22420e44831458e1882
private def a43 := p 0x44841c420c21051658e1882
private def a44 := p 0x1120c51658e1882
private def a45 := p 0x890628f2c518828c2
private def a46 := p 0x1120c5162906
private def a47 := p 0x18c6
private def a48 := p 0x113463142908
private def a49 := p 0x1144831439882c518828c2
private def a50 := p 0x1134631418c6
private def a51 := p 0x1120e610728d2c318818c2
private def a52 := p 0x1120e610728f34518828c2
private def a53 := p 0x890730839478c41852082902
private def a54 := p 0x44839841ca2c318818c2
private def a55 := p 0x890730839439c834518828c2
private def a56 := p 0xd2c318818c2
private def a57 := p 0xf34518828c2
private def a58 := p 0x8a2418a18c4122082
private def a59 := p 0x1120e610728d1483122082
private def a60 := p 0x1120e610728d14830e1882
private def a61 := p 0x2241cc20e51a5922082
private def a62 := p 0x890628d1483162882
private def a63 := p 0xa1082
private def a64 := p 0x88e628b14830e1882
private def a65 := p 0x22418a18c4162882
private def a66 := p 0x22418a18c4122082
private def a67 := p 0xd1483162882
private def a68 := p 0xb14830e1882
private def a69 := p 0x8a2314814a3122082
private def a70 := p 0x631838a1082
private def a71 := p 0x1121071238a1082
private def a72 := p 0x1120c51e5922082
private def a73 := p 0x1238a1082
private def a74 := p 0x10840a1082
private def a75 := p 0x89062873105922082
private def a76 := p 0x38a1082
private def a77 := p 0x1e5922082
private def a78 := p 0x1658e1882
private def a79 := p 0x22314814a3122082
private def a80 := p 0x122082
private def a81 := p 0x18c60a1082
private def a82 := p 0x24318818c2
private def a83 := p 0x59238a1082
private def a84 := p 0x226962108
private def a85 := p 0x1120e61a3148
private def a86 := p 0x22890628d2c418820c2
private def a87 := p 0x1120e610728d2c418820c2
private def a88 := p 0x1a294824318818c2
private def a89 := p 0x2108
private def a90 := p 0x113463142108
private def a91 := p 0xb10830e1882
private def a92 := p 0xe1882
private def a93 := p 0x44631818c6
private def a94 := p 0x22318c
private def a95 := p 0x1120e61e3148
private def a96 := p 0x448314418818c3162882
private def a97 := p 0x41ce
private def a98 := p 0x4463182108
private def a99 := p 0x890730839468a41842082102
private def a100 := p 0x44839841ca
private def a101 := p 0x1120e61a2948
private def a102 := p 0x2241cc4462902946
private def a103 := p 0x108405
private def a104 := p 0x2289a5884205
private def a105 := p 0x89a5884205
private def a106 := p 0x2289a314824418820c2
private def a107 := p 0x2239ce143
private def a108 := p 0x39ce143
private def a109 := p 0x739c1084
private def b0 := dl 10002 [(1667,a7),(1667,a5)] []
private def b1 := dl 10002 [(1667,p 0x24418820c2)] []
private def b2 := dl 10002 [(1667,a8)] []
private def b3 := dl 10003 [(1429,a16)] []
private def b4 := dl 9999 [(3333,a17)] []
private def b5 := dl 9999 [(3333,a18)] []
private def b6 := dl 10000 [(10000,p 0x1a59218c6)] []
private def b7 := dl 10000 [(10000,p 0x34529418c6)] []
private def b8 := dl 10000 [(10000,p 0x631818c6)] []
private def b9 := dl 10000 [(10000,p 0x318c)] []
private def b10 := dl 10000 [(10000,p 0x529418c6)] []
private def b11 := dl 1 [] []
private def b12 := dl 9999 [(3333,p 0x34b1c318818c2)] []
private def b13 := dl 10003 [(1429,p 0x113c72905922082)] []
private def b14 := dl 10000 [(5000,p 0x7962948)] []
private def b15 := dl 10000 [(1000,a32)] []
private def b16 := dl 9996 [(714,a33),(714,a34)] []
private def b17 := dl 10003 [(1429,p 0x2c418820c2)] []
private def b18 := dl 10003 [(1429,a39),(1429,a35)] []
private def b19 := dl 10000 [(5000,p 0x2c529048a1082)] []
private def b20 := dl 9996 [(714,p 0x1120c51e5962882),(714,a44)] []
private def b21 := dl 9996 [(714,a45),(714,p 0x890628b2c318818c2)] []
private def b22 := dl 9996 [(714,p 0x44831478a41852082902),(714,a46)] []
private def b23 := dl 10000 [(1250,p 0x4483143988)] []
private def b24 := dl 10000 [(10000,a47)] []
private def b25 := dl 10000 [(10000,p 0x1218c6)] []
private def b26 := dl 10000 [(2500,p 0x78e628b14830e1882)] []
private def b27 := dl 10000 [(5000,p 0x3463142908)] []
private def b28 := dl 10000 [(5000,a48)] []
private def b29 := dl 10000 [(2500,a18),(2500,p 0x1618c6)] []
private def b30 := dl 10000 [(5000,p 0xf2c529048a1082)] []
private def b31 := dl 10002 [(1111,a69),(556,p 0x89a294814a3122082)] []
private def b32 := dl 10000 [(1000,a70),(1000,p 0x89062883105962882)] []
private def b33 := dl 10000 [(1250,p 0x2289a5922082),(1250,p 0x1a59238a1082)] []
private def b34 := dl 10002 [(1667,p 0x1144b1483122082)] []
private def b35 := dl 10000 [(10000,p 0x6962108)] []
private def b36 := dl 10000 [(10000,a39)] []
private def b37 := dl 9996 [(833,a66),(833,p 0x111cc5122082)] []
private def b38 := dl 10002 [(1667,p 0x890628b1483122082)] []
private def b39 := dl 10000 [(2500,p 0x1118c5162106)] []
private def b40 := dl 10000 [(2500,p 0x22318a)] []
private def b41 := dl 10002 [(1667,p 0x1120c5122082)] []
private def b42 := dl 10000 [(2500,a68)] []
private def b43 := dl 10000 [(2500,p 0x3cb10830e1882)] []
private def b44 := dl 10002 [(1667,p 0x89e314814a3122082)] []
private def b45 := dl 10000 [(1250,a75),(1250,a76)] []
private def b46 := dl 10000 [(1250,p 0x5922082),(1250,a76)] []
private def b47 := dl 9998 [(714,a72),(714,a44),(1429,a73)] []
private def b48 := dl 10000 [(10000,p 0x18c61218c6)] []
private def b49 := dl 10002 [(1667,a46)] []
private def b50 := dl 9999 [(1111,p 0x22418a20c4162882)] []
private def b51 := dl 9999 [(1111,p 0x4483144188)] []
private def b52 := dl 9998 [(714,a77),(714,a78),(1429,a73)] []
private def b53 := dl 10003 [(1429,a27),(1429,a25)] []
private def b54 := dl 10003 [(1429,a27),(1429,a26)] []
private def b55 := dl 10003 [(1429,p 0x1144831431882c418820c2)] []
private def b56 := dl 10003 [(1429,p 0x44831431882c418820c2)] []
private def b57 := dl 10002 [(1667,p 0x1a314824418820c2)] []
private def b58 := dl 10000 [(10000,p 0x63182108)] []
private def b59 := dl 10002 [(1667,p 0x2241cc44d24418820c2)] []
private def b60 := dl 10002 [(1667,p 0x1120e622314824418820c2)] []
private def b61 := dl 10000 [(2500,a85)] []
private def b62 := dl 10002 [(1667,p 0x44839841ca24418820c2)] []
private def b63 := dl 10002 [(1667,p 0x1120e610728d24418820c2)] []
private def b64 := dl 9996 [(833,p 0x228a2314814a3122082),(833,p 0x2289a314814a3122082)] []
private def b65 := dl 10000 [(2500,p 0x88c628b14830e1882)] []
private def b66 := dl 10000 [(1000,p 0x2241cc44d1483122082),(1000,p 0x2241cc34b10830e1882)] []
private def b67 := dl 10002 [(1667,a80)] []
private def b68 := dl 10000 [(2000,a95)] []
private def b69 := dl 9998 [(1667,a36),(833,p 0x2289062883106962882)] []
private def b70 := dl 10000 [(1250,p 0x890730839441c834418820c2)] []
private def b71 := dl 10000 [(1250,p 0x114462905922082),(1250,p 0x34529438a1082)] []
private def b72 := dl 9998 [(1667,a81),(833,a96)] []
private def b73 := dl 9998 [(1667,a70),(833,p 0x89062883106962882)] []
private def b74 := dl 9998 [(1667,a76),(833,p 0x6962882)] []
private def b75 := dl 9998 [(1667,p 0x839c18c6),(833,a32)] []
private def b76 := dl 9998 [(1667,a97),(833,p 0x890730839441c8)] []
private def b77 := dl 10002 [(1111,a87),(556,p 0x1120e610728d24318818c2)] []
private def b78 := dl 10002 [(1667,a100)] []
private def b79 := dl 10003 [(1429,p 0x4483143188)] []
private def b80 := dl 10000 [(2500,p 0x1120e61a314824318818c2)] []
private def b81 := dl 10000 [(2500,p 0x2241cc24318818c2)] []
private def b82 := dl 10000 [(1250,p 0x1144831431882c518820c2),(1250,a94)] []
private def b83 := dl 10000 [(1250,p 0x44839841ca2c518820c2)] []
private def b84 := dl 10000 [(1250,p 0x2c518820c2)] []
private def b85 := dl 10000 [(1250,p 0x44831431882c518820c2)] []

private def t0 : CertTree := (.branch false b6 [(2,.conflictDup 0 3 6 8),(3,(.branch false b7 [(2,.conflictDup 1 3 6 8),(4,(.branch false b8 [(2,b9),(5,.conflictDup 3 5 5 7)])),(5,(.branch false b10 [(2,.conflictDup 1 4 5 8),(4,(.advance 6 8 (.branch false b11 [(2,.conflictDup 1 5 3 7)])))]))])),(4,(.branch false b4 [(2,.conflictDup 1 3 6 8),(3,(.branch false b8 [(2,b9),(5,.conflictDup 3 5 5 7)])),(5,b5)])),(5,b12)])
private theorem t0_ok : checkTreeNode 9 44 6 [1,2,0,0,0,0,5,4] [] subLbs_9 t0 = true := by
  decide

private def t1 : CertTree := (.branch false (dl 9999 [(1111,p 0x4513cd24418820c2),(1111,a4),(1111,p 0x44f34b1c318818c2)] []) [(2,(dl 9999 [(1111,p 0x2289e68841842082102),(1111,a4),(1111,p 0x2279a2908)] [])),(3,(.branch false (dl 10002 [(1667,p 0x2289e314824418820c2),(1667,a5)] []) [(2,(dl 10002 [(1667,p 0x2289e3148),(1667,a5)] [])),(4,(dl 10003 [(1429,a6),(1429,p 0x1144731431882c418820c2)] [])),(5,b0),(6,(.branch false (dl 10002 [(1667,p 0x89e314824418820c2)] []) [(2,.conflictDup 0 3 6 8),(4,(.branch false (dl 10002 [(1667,p 0x447314318824418820c2)] []) [(2,.conflictDup 1 3 6 8),(5,(.branch false b1 [(2,.conflictDup 0 3 3 5)]))])),(5,b2)]))])),(4,(.branch false (dl 10005 [(556,a9),(1667,a10),(1111,a11),(556,p 0x22890628d2c518828c2)] []) [(2,(dl 10005 [(556,a9),(1667,a12),(1111,a11),(556,a13)] [])),(3,(dl 9999 [(2222,a6),(1111,p 0x1144831431882c518828c2)] [])),(5,(.branch false (dl 10005 [(1667,a9),(1667,a14),(556,p 0x1120e610728d2c518828c2)] []) [(2,(dl 10005 [(1667,a9),(1667,a15),(556,p 0x890730839468a41852082902)] [])),(3,(.branch false b3 [(2,.conflictDup 0 4 3 6),(6,.conflictDup 3 6 5 8)])),(6,.conflictDup 4 6 6 8)])),(6,(.branch false b4 [(2,.conflictDup 0 3 6 8),(3,(.branch false (dl 9999 [(3333,p 0x1e318a1c318818c2)] []) [(2,.conflictDup 1 3 6 8),(5,(.branch false (dl 9999 [(3333,p 0x1c318818c2)] []) [(2,.conflictDup 0 3 3 5)]))])),(5,b5)]))])),(5,(dl 9999 [(1111,p 0x2241cc3cd24418820c2),(1111,a4),(1111,p 0x2239cc34b1c318818c2)] [])),(6,t0)])
private theorem t1_ok : checkTreeNode 9 44 5 [1,2,0,0,0,0,0,4] [] subLbs_9 t1 = true := by
  dsimp only [t1, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t0_ok]; decide

private def t2 : CertTree := (.branch false (dl 9999 [(1111,a1),(1111,a2),(1111,a3)] []) [(2,(dl 9999 [(1111,p 0x8a289e68841842082102),(1111,a2),(1111,p 0x8a279a2908)] [])),(3,(dl 9999 [(1111,p 0x8a289e314824418820c2),(1111,p 0x44739c294a),(1111,p 0x8a279a29481c318818c2)] [])),(4,(dl 9999 [(1111,p 0x8a288e628d24418820c2),(1111,p 0x44739c2108),(1111,p 0x8a278c628b1c318818c2)] [])),(5,(dl 9999 [(1111,p 0x8a241cc3cd24418820c2),(1111,a2),(1111,p 0x8a239cc34b1c318818c2)] [])),(6,(dl 9999 [(1111,p 0x89083913cd24418820c2),(1111,p 0x2108162108),(1111,p 0x890838f34b1c318818c2)] [])),(7,t1)])
private theorem t2_ok : checkTreeNode 9 44 4 [1,2,0,0,0,0,0,0] [] subLbs_9 t2 = true := by
  dsimp only [t2, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t1_ok]; decide

private def t3 : CertTree := (.advance 0 2 t2)
private theorem t3_ok : checkTreeNode 9 44 3 [1,2,0,0,0,0,0,0] [] subLbs_9 t3 = true := by
  dsimp only [t3, checkTreeNode]; rw [t2_ok]; decide

private def t4 : CertTree := (.advance 0 2 (.branch false (dl 9996 [(714,p 0x228a239482c418820c2),(714,a25)] []) [(2,(dl 10003 [(1429,a26),(1429,a27)] [])),(4,(dl 9999 [(1111,a28)] [])),(5,(.branch false (dl 9996 [(714,a29),(714,p 0x1120e61e31482c418820c2)] []) [(2,(dl 10003 [(1429,a30),(1429,a31)] [])),(4,b15),(6,(.branch false b16 [(2,.conflictDup 0 3 5 7),(4,.conflictDup 3 6 5 8)]))])),(6,(.branch false (dl 9996 [(714,p 0x8a239482c418820c2),(714,a35)] []) [(2,.conflictDup 2 4 6 8),(4,.conflictDup 3 5 6 8),(5,(.branch false b16 [(2,.conflictDup 0 3 5 7),(4,(.advance 6 8 (.advance 3 5 (.branch false b17 [(2,.conflictDup 1 4 3 6)]))))]))]))]))
private theorem t4_ok : checkTreeNode 9 44 5 [1,4,0,2,0,0,0,3] [] subLbs_9 t4 = true := by
  decide

private def t5 : CertTree := (.branch false (dl 10003 [(714,a24),(1429,p 0x4513c72905922082)] []) [(1,t4),(2,(dl 10000 [(1250,p 0x2289e394814a3122082),(1250,p 0x44d14a50a1082)] [])),(4,(dl 10000 [(1250,p 0x2288e62873105922082),(1250,a36)] [])),(5,(.branch false (dl 10000 [(263,a24),(526,p 0x2241cc4482905922082),(1053,a37)] []) [(1,(dl 10000 [(263,a38),(526,p 0x1120e62241482c418820c2),(1053,a7)] [])),(2,(dl 10000 [(263,a24),(526,p 0x1120e622414814a3122082),(1053,p 0x890730f18a4122082)] [])),(4,(dl 10000 [(263,a24),(526,p 0x1120e61072883905922082),(1053,p 0x89073073944922082)] [])),(6,(.branch false (dl 10000 [(526,p 0x4482905922082),(1053,p 0x3c62904922082)] []) [(1,(.advance 0 2 (.advance 6 8 (.advance 5 7 (.branch false (dl 10000 [(526,p 0x2241482c418820c2),(1053,a8)] []) [(2,.conflictDup 2 4 5 8),(4,.conflictDup 3 5 5 8)]))))),(2,.conflictDup 2 4 6 8),(4,.conflictDup 3 6 5 8)]))])),(6,(.branch false b13 [(1,(.advance 0 2 (.advance 6 8 (.branch false b18 [(2,b14),(4,(.branch false b8 [(2,b9),(5,(.advance 3 5 (.branch false b11 [(2,.conflictDup 0 4 3 6)])))])),(5,(.branch false (dl 10003 [(1429,a34)] []) [(2,.conflictDup 0 3 5 8),(4,(.branch false b17 [(2,.conflictDup 1 5 3 8)]))]))])))),(2,.conflictDup 2 4 6 8),(4,.conflictDup 3 5 6 8),(5,b19)]))])
private theorem t5_ok : checkTreeNode 9 44 4 [1,0,0,2,0,0,0,3] [] subLbs_9 t5 = true := by
  dsimp only [t5, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t4_ok]; decide

private def t6 : CertTree := (.branch false (dl 10003 [(714,a19),(1429,a20),(714,a21)] []) [(1,(dl 10003 [(714,a21),(1429,p 0x8a289e39482c418820c2),(714,a21)] [])),(2,(dl 10003 [(714,a19),(1429,p 0x8a289e394814a3122082),(714,a21)] [])),(4,(dl 10003 [(714,a19),(1429,p 0x8a288e62873105922082),(714,a21)] [])),(5,(dl 10003 [(714,a19),(1429,p 0x8a241cc3c72905922082),(714,a21)] [])),(6,(.branch false (dl 10003 [(714,a22),(1429,p 0x89083913c72905922082)] []) [(1,(dl 10003 [(714,a23),(1429,p 0x44841c89e39482c418820c2)] [])),(2,(dl 10003 [(714,a22),(1429,p 0x44841c89e394814a3122082)] [])),(4,(dl 10003 [(714,a22),(1429,p 0x44841c88e62873105922082)] [])),(5,(dl 10003 [(714,a22),(1429,p 0x44841c420c3c72905922082)] [])),(7,(.branch false b13 [(1,(.advance 0 2 (.advance 6 8 (.branch false (dl 10003 [(1429,p 0x89e39482c418820c2)] []) [(2,b14),(4,(.branch false b8 [(2,b9),(5,(.advance 3 5 (.branch false b11 [(2,.conflictDup 0 4 3 6)])))])),(5,(.branch false (dl 10003 [(1429,p 0x1e39482c418820c2)] []) [(2,.conflictDup 2 4 5 7),(4,.conflictDup 3 5 5 7)]))])))),(2,.conflictDup 2 4 6 8),(4,.conflictDup 3 5 6 8),(5,(dl 10003 [(1429,p 0x3c72905922082)] []))]))])),(7,t5)])
private theorem t6_ok : checkTreeNode 9 44 3 [1,0,0,2,0,0,0,0] [] subLbs_9 t6 = true := by
  dsimp only [t6, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t5_ok]; decide

private def t7 : CertTree := (.branch false b20 [(1,(.advance 0 2 (.advance 6 8 (.branch false b21 [(2,(.branch false b22 [(3,(.branch false b23 [(5,.conflictDup 0 5 3 7)])),(5,.conflictDup 1 3 5 7)])),(3,(.branch false b8 [(2,(.advance 3 5 (.branch false b11 [(5,.conflictDup 0 5 3 7)]))),(5,b24)])),(5,b29)])))),(2,(.branch false (dl 9996 [(588,a62),(294,a63),(1176,a64)] []) [(1,.conflictDup 0 2 6 8),(3,(dl 9996 [(714,a65),(714,a66)] [])),(5,(dl 9996 [(588,a67),(294,a63),(1176,a68)] []))])),(3,.conflictDup 3 5 6 8),(5,.conflictDup 4 6 6 8)])
private theorem t7_ok : checkTreeNode 9 44 5 [1,0,0,0,2,0,4,3] [] subLbs_9 t7 = true := by
  decide

private def t8 : CertTree := (.branch false (dl 9996 [(714,a24),(714,p 0x45120c51e5962882),(714,p 0x45120c51658e1882)] []) [(1,(.advance 0 2 (.branch false (dl 10000 [(625,p 0x22890628f2c518828c2),(1250,a10),(625,p 0x44d18c51618c6)] []) [(2,(dl 10000 [(625,p 0x1144831478a41852082902),(1250,a12),(625,a48)] [])),(3,(dl 10000 [(1000,a49),(1000,a50)] [])),(5,(.branch false (dl 9996 [(357,a14),(1071,a51),(357,a52)] []) [(2,(dl 9997 [(2105,a15),(526,a53)] [])),(3,(dl 9996 [(357,p 0x2239cc1c318818c2),(1071,a54),(357,a55)] [])),(6,(dl 9996 [(357,a18),(1071,a56),(357,a57)] []))])),(6,(.branch false (dl 10000 [(625,a45),(1250,a17),(625,p 0xd18c51618c6)] []) [(2,b27),(3,.conflictDup 3 5 6 8),(5,.conflictDup 4 6 6 8)]))]))),(2,(.branch false (dl 10000 [(2500,p 0x2278e628b14830e1882)] []) [(1,b28),(3,(dl 10000 [(1250,a58),(1250,p 0x1118c60a1082)] [])),(5,(dl 9996 [(833,a59),(833,a60)] [])),(6,(.branch false b26 [(1,(.advance 0 2 (.advance 6 8 (.branch false (dl 10000 [(2500,p 0xf1cc5162906)] []) [(3,.conflictDup 0 3 3 5),(5,.conflictDup 0 3 4 6)])))),(3,.conflictDup 3 5 6 8),(5,.conflictDup 4 6 6 8)]))])),(3,(dl 10002 [(870,p 0x2289062873105962882),(1087,a36),(217,p 0x22890628831058e1882)] [])),(5,(dl 10002 [(1250,a61),(417,p 0x2241cc20e51a38e1882)] [])),(6,t7)])
private theorem t8_ok : checkTreeNode 9 44 4 [1,0,0,0,2,0,0,3] [] subLbs_9 t8 = true := by
  dsimp only [t8, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t7_ok]; decide

private def t9 : CertTree := (.branch false (dl 9996 [(714,a19),(714,p 0x1145120c51e5962882),(714,p 0x1145120c51658e1882)] []) [(1,(dl 10003 [(1429,a21),(1429,p 0x8a2890628d2c418820c2),(2857,a23)] [])),(2,(dl 9996 [(714,a19),(714,p 0x8a2890628f1483162882),(714,p 0x8a2890628b14830e1882)] [])),(3,(dl 9996 [(714,a19),(714,p 0x8a289062873105962882),(714,p 0x45144831458e1882)] [])),(5,(dl 9996 [(714,a19),(714,p 0x8a241cc20e51e5962882),(714,p 0x8a241cc20e51658e1882)] [])),(6,(.branch false (dl 9996 [(714,a22),(714,p 0x890839120c51e5962882),(714,a40)] []) [(1,(dl 9996 [(714,a23),(714,p 0x44841c890628f2c518828c2),(714,p 0x44841c890628b2c318818c2)] [])),(2,(dl 9996 [(714,a22),(714,p 0x44841c890628f1483162882),(714,a41)] [])),(3,(dl 9996 [(714,a22),(714,p 0x44841c89062873105962882),(714,a42)] [])),(5,(dl 9996 [(714,a22),(714,p 0x44841c420c21051e5962882),(714,a43)] [])),(7,(.branch false b20 [(1,(.advance 0 2 (.advance 6 8 (.branch false b21 [(2,(.branch false b22 [(3,(.branch false b23 [(5,.conflictDup 1 5 3 7)])),(5,.conflictDup 0 3 4 7)])),(3,(.branch false b8 [(2,(.advance 3 5 (.branch false b11 [(5,.conflictDup 1 5 3 7)]))),(5,b24)])),(5,b25)])))),(2,b26),(3,.conflictDup 3 5 6 8),(5,.conflictDup 4 6 6 8)]))])),(7,t8)])
private theorem t9_ok : checkTreeNode 9 44 3 [1,0,0,0,2,0,0,0] [] subLbs_9 t9 = true := by
  dsimp only [t9, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t8_ok]; decide

private def t10 : CertTree := (.advance 6 8 (.branch false b30 [(1,(.advance 0 2 (.branch false b7 [(2,(.branch false (dl 9999 [(3333,p 0x8962948)] []) [(4,(.branch false b11 [(5,.conflictDup 0 5 3 8)])),(5,.conflictDup 1 3 5 8)])),(4,(.branch false b8 [(2,(.branch false b11 [(5,.conflictDup 1 5 3 8)])),(5,(.branch false b11 [(2,.conflictDup 0 4 3 6)]))])),(5,b10)]))),(2,(.branch false b44 [(1,b14),(4,(.branch false b37 [(1,(.advance 0 2 (.advance 2 4 (.advance 3 5 (.branch false b11 [(5,.conflictDup 1 5 3 7)]))))),(5,.conflictDup 2 5 4 7)])),(5,(dl 10000 [(5000,p 0xb14a40a1082)] []))])),(4,(.branch false b45 [(1,(.advance 0 2 (.branch false b8 [(2,(.advance 3 5 (.branch false b11 [(5,.conflictDup 0 4 3 6)]))),(5,b24)]))),(2,(.branch false (dl 10000 [(1000,p 0x22418a1cc4122082),(2000,a81)] []) [(1,(.advance 0 2 (.advance 3 5 (.advance 2 4 (.branch false b11 [(5,.conflictDup 0 4 4 7)]))))),(5,.conflictDup 3 5 5 7)])),(5,b46)])),(5,b19)]))
private theorem t10_ok : checkTreeNode 9 44 5 [1,0,0,4,0,0,2,3] [] subLbs_9 t10 = true := by
  decide

private def t11 : CertTree := (.advance 6 8 (.branch false b47 [(1,(.advance 0 2 (.branch false b48 [(2,(.branch false (dl 10002 [(1667,p 0x1120c5162106)] []) [(3,(.branch false b11 [(5,.conflictDup 1 4 3 6)])),(5,.conflictDup 0 3 4 7)])),(3,(.branch false b8 [(2,(.branch false b11 [(5,.conflictDup 0 4 3 7)])),(5,(dl 10000 [(2500,a82)] []))])),(5,b25)]))),(2,(.branch false (dl 10000 [(1000,a74),(2000,a64)] []) [(1,(.advance 0 2 (.branch false b49 [(3,.conflictDup 1 3 3 5),(5,.conflictDup 1 3 4 6)]))),(3,(.branch false (dl 10000 [(2000,p 0x111cc50e1882)] []) [(1,(.advance 0 2 (.branch false (dl 10000 [(2000,p 0x22398a)] []) [(5,.conflictDup 1 4 3 6)]))),(5,.conflictDup 2 5 4 8)])),(5,(dl 10000 [(1000,a74),(2000,a68)] []))])),(3,(.branch false b45 [(1,(.advance 0 2 (.branch false b8 [(2,(.advance 3 5 (.branch false b11 [(5,.conflictDup 0 4 3 7)]))),(5,b24)]))),(2,(.branch false b50 [(1,(.advance 0 2 (.advance 3 5 (.branch false b51 [(5,.conflictDup 1 4 3 6)])))),(5,.conflictDup 2 5 4 8)])),(5,b46)])),(5,b52)]))
private theorem t11_ok : checkTreeNode 9 44 5 [1,0,0,0,4,0,2,3] [] subLbs_9 t11 = true := by
  decide

private def t12 : CertTree := (.branch false b33 [(1,.conflictDup 0 2 6 8),(2,(.advance 6 8 (.branch false b34 [(1,b35),(3,(.branch false (dl 10002 [(1667,p 0x8a2294814a3122082)] []) [(1,b36),(4,(.branch false b37 [(1,.conflictDup 0 3 3 5),(5,.conflictDup 2 5 4 7)])),(5,(.branch false (dl 10000 [(1250,a79),(1250,p 0x14a50a1082)] []) [(1,.conflictDup 0 2 5 7),(4,(dl 10000 [(1250,a80),(1250,a63)] []))]))])),(4,(.branch false b38 [(1,(.advance 0 2 (.branch false b39 [(3,(.branch false b40 [(5,.conflictDup 0 5 3 7)])),(5,.conflictDup 1 3 5 7)]))),(3,(.branch false b41 [(1,.conflictDup 0 3 3 5),(5,.conflictDup 3 5 5 8)])),(5,b42)])),(5,b43)]))),(3,t10),(4,t11),(5,(dl 10000 [(1250,p 0x89a5922082),(1250,a83)] []))])
private theorem t12_ok : checkTreeNode 9 44 4 [1,0,0,0,0,0,2,3] [] subLbs_9 t12 = true := by
  dsimp only [t12, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t10_ok, t11_ok]; decide

private def t13 : CertTree := (.branch false (dl 10000 [(1250,p 0x1121072289a5922082),(1250,p 0x1121071a59238a1082)] []) [(1,(dl 10000 [(1000,p 0x890839144d2c418820c2),(3000,p 0x1121071a59218c6)] [])),(2,(dl 10000 [(625,p 0x890839144b14830e1882),(1250,p 0x89083913cb1483122082)] [])),(3,(.branch false (dl 10000 [(5000,p 0x890838f2c529048a1082)] []) [(1,(dl 10003 [(1429,p 0x44841c8a231482c418820c2),(4286,a23)] [])),(2,(dl 10000 [(1250,p 0x44841c8a2314814a3122082),(1250,p 0x890838d14a50a1082)] [])),(4,(dl 10000 [(1250,p 0x44841c89062863105922082),(1250,p 0x890838631838a1082)] [])),(5,(dl 10000 [(1250,p 0x44841c420c4462905922082),(1250,p 0x890838529438a1082)] [])),(7,(.branch false b30 [(1,.conflictDup 0 2 6 8),(2,b31),(4,b32),(5,b19)]))])),(4,(.branch false (dl 9998 [(714,p 0x890839120c51e5922082),(1429,a71),(714,a40)] []) [(1,(dl 10003 [(1429,p 0x44841c890628d2c418820c2),(4286,a23)] [])),(2,(dl 10000 [(1000,p 0x22420e10840a1082),(500,a41),(1000,p 0x44841c890628d1483122082)] [])),(3,(dl 9998 [(714,p 0x44841c89062873105922082),(1429,p 0x44841c38a1082),(714,a42)] [])),(5,(dl 9998 [(714,p 0x44841c420c21051e5922082),(1429,a71),(714,a43)] [])),(7,(.branch false (dl 9998 [(714,a72),(1429,a73),(714,a44)] []) [(1,.conflictDup 0 2 6 8),(2,(dl 10001 [(714,a74),(1429,a64),(357,p 0x890628f1483162882)] [])),(3,(dl 9998 [(714,a75),(1429,a76),(714,p 0x44831458e1882)] [])),(5,(dl 9998 [(714,a77),(1429,a73),(714,a78)] []))]))])),(5,(dl 10000 [(1250,p 0x890838841889a5922082),(1250,p 0x44841c59238a1082)] [])),(7,t12)])
private theorem t13_ok : checkTreeNode 9 44 3 [1,0,0,0,0,0,2,0] [] subLbs_9 t13 = true := by
  dsimp only [t13, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t12_ok]; decide

private def t14 : CertTree := (.branch false b53 [(2,b54),(4,(.branch false b55 [(2,.conflictDup 0 3 3 5),(5,(.branch false b3 [(2,.conflictDup 1 3 3 5),(6,(.branch false b17 [(2,.conflictDup 0 4 3 6)]))])),(6,(.branch false b56 [(2,.conflictDup 1 3 3 5),(5,(.advance 6 8 (.branch false b17 [(2,.conflictDup 0 4 3 6)])))]))])),(5,(.branch false (dl 10002 [(1667,p 0x1120e61a314824418820c2),(3333,a5)] []) [(2,(dl 10001 [(1667,a85),(3333,a5)] [])),(4,(.branch false (dl 10002 [(1667,p 0x2241cc24418820c2)] []) [(2,.conflictDup 0 3 3 5),(6,(.branch false b1 [(2,.conflictDup 1 3 3 5)]))])),(6,(.branch false b57 [(2,.conflictDup 2 4 5 7),(4,.conflictDup 3 5 5 7)]))])),(6,(.branch false b7 [(2,b36),(4,(.advance 6 8 (.branch false b8 [(2,.conflictDup 1 3 3 5),(5,(.branch false b11 [(2,.conflictDup 2 5 4 7)]))]))),(5,(.advance 6 8 (.branch false b10 [(2,.conflictDup 0 3 5 7),(4,(.branch false b11 [(2,.conflictDup 0 3 3 5)]))])))]))])
private theorem t14_ok : checkTreeNode 9 44 6 [1,3,0,5,0,0,0,2] [] subLbs_9 t14 = true := by
  decide

private def t15 : CertTree := (.branch false (dl 10000 [(1250,a86),(1250,p 0x1118c61218c6)] []) [(2,b28),(3,(.branch false b55 [(2,.conflictDup 0 3 3 5),(5,(.branch false b3 [(2,.conflictDup 1 3 3 5),(6,(.branch false b17 [(2,.conflictDup 1 4 3 6)]))])),(6,(.branch false b56 [(2,.conflictDup 1 3 3 5),(5,(.advance 6 8 (.branch false b17 [(2,.conflictDup 1 4 3 6)])))]))])),(5,(.branch false (dl 9996 [(1176,a87),(588,a9),(588,p 0x890730b1c318818c2)] []) [(2,.conflictDup 0 3 4 6),(3,(.branch false b3 [(2,.conflictDup 0 3 3 5),(6,(.branch false b17 [(2,.conflictDup 1 3 3 5)]))])),(6,(.branch false b5 [(2,.conflictDup 1 3 4 6),(3,.conflictDup 3 5 5 7)]))])),(6,(.branch false b48 [(2,b58),(3,(.advance 6 8 (.branch false b8 [(2,.conflictDup 1 3 3 5),(5,(.branch false b11 [(2,.conflictDup 0 4 3 6)]))]))),(5,(.advance 6 8 (.branch false b25 [(2,.conflictDup 1 3 4 6),(3,(.branch false b11 [(2,.conflictDup 0 3 3 5)]))])))]))])
private theorem t15_ok : checkTreeNode 9 44 6 [1,3,0,0,5,0,0,2] [] subLbs_9 t15 = true := by
  decide

private def t16 : CertTree := (.branch false (dl 10000 [(1250,p 0x45144d2c418820c2),(1250,p 0x89a59218c6)] []) [(2,(dl 10000 [(3000,a84),(1000,p 0x2289a68a41842082102)] [])),(3,t14),(4,t15),(5,(.branch false b59 [(2,(dl 10002 [(1667,p 0x1120e61a58841842082102),(1667,p 0x20e71a2108)] [])),(3,(.branch false b60 [(2,b61),(4,(.branch false b62 [(2,.conflictDup 0 4 3 6),(6,.conflictDup 3 5 5 7)])),(6,(.branch false (dl 10000 [(2500,a88)] []) [(2,.conflictDup 0 3 5 7),(4,.conflictDup 3 5 5 8)]))])),(4,(.branch false b63 [(2,.conflictDup 0 3 4 6),(3,(.branch false b62 [(2,.conflictDup 1 4 3 6),(6,.conflictDup 3 5 5 7)])),(6,(.branch false b5 [(2,.conflictDup 1 3 4 6),(3,.conflictDup 3 5 5 8)]))])),(6,(.branch false (dl 9999 [(3333,p 0x162108),(3333,p 0x3491c318818c2)] []) [(2,.conflictDup 0 3 5 7),(3,(.advance 6 8 (.branch false (dl 9999 [(3333,p 0x314a1c318818c2)] []) [(2,.conflictDup 0 3 5 8),(4,(.branch false b11 [(2,.conflictDup 0 4 3 6)]))]))),(4,(dl 9999 [(3333,a89),(3333,p 0x91c318818c2)] []))]))])),(6,b6)])
private theorem t16_ok : checkTreeNode 9 44 5 [1,3,0,0,0,0,0,2] [] subLbs_9 t16 = true := by
  dsimp only [t16, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t14_ok, t15_ok]; decide

private def t17 : CertTree := (.advance 0 2 t16)
private theorem t17_ok : checkTreeNode 9 44 4 [1,3,0,0,0,0,0,2] [] subLbs_9 t17 = true := by
  dsimp only [t17, checkTreeNode]; rw [t16_ok]; decide

private def t18 : CertTree := (.branch false (dl 10000 [(2500,p 0x1134b14830e1882)] []) [(1,.conflictDup 0 2 6 8),(3,(.advance 6 8 (.branch false b31 [(1,.conflictDup 0 2 2 4),(4,(.advance 2 4 (.branch false (dl 10002 [(1111,a66),(556,p 0x1118c5122082)] []) [(1,.conflictDup 1 3 3 5),(5,.conflictDup 2 5 5 8)]))),(5,(.advance 2 4 (.branch false (dl 10002 [(1111,a79),(556,p 0x1a294814a3122082)] []) [(1,.conflictDup 0 3 5 8),(4,(.branch false b67 [(1,.conflictDup 0 5 2 7)]))])))]))),(4,(.advance 6 8 (.branch false b65 [(1,(.advance 0 2 (.branch false b58 [(3,b9),(5,(dl 10000 [(5000,p 0x122106)] []))]))),(3,(.branch false (dl 10000 [(2500,p 0x1118c50e1882)] []) [(1,.conflictDup 0 3 3 5),(5,.conflictDup 3 5 5 7)])),(5,b42)]))),(5,(.advance 6 8 (.branch false (dl 10000 [(625,p 0x44d14830e1882),(1875,p 0x34b10830e1882)] []) [(1,.conflictDup 0 3 5 8),(3,(.branch false (dl 10000 [(625,p 0x22314814a30e1882),(1875,p 0xd14a40e1882)] []) [(1,.conflictDup 0 2 5 7),(4,(dl 10000 [(625,a92),(1875,a92)] []))])),(4,(dl 10000 [(625,p 0xd14830e1882),(1875,a91)] []))])))])
private theorem t18_ok : checkTreeNode 9 44 5 [1,0,3,0,0,0,4,2] [] subLbs_9 t18 = true := by
  decide

private def t19 : CertTree := (.branch false (dl 10000 [(2500,p 0x45134b14830e1882)] []) [(1,(dl 10000 [(1250,p 0x228a268a41842082102),(1250,a84)] [])),(3,b64),(4,(.branch false (dl 10000 [(2500,p 0x2288c628b14830e1882)] []) [(1,(dl 10000 [(2500,a90),(2500,p 0x44d18c5162106)] [])),(3,(dl 10000 [(1250,p 0x11448314318818c3162882)] [])),(5,(.branch false (dl 10000 [(1000,a59),(1000,p 0x890730b10830e1882)] []) [(1,.conflictDup 1 3 4 6),(3,.conflictDup 2 4 4 6),(6,(dl 10000 [(1000,p 0xd1483122082),(1000,a91)] []))])),(6,(.branch false b65 [(1,.conflictDup 0 2 6 8),(3,(dl 10000 [(1250,p 0x448314318818c3162882)] [])),(5,b42)]))])),(5,b66),(6,t18)])
private theorem t19_ok : checkTreeNode 9 44 4 [1,0,3,0,0,0,0,2] [] subLbs_9 t19 = true := by
  dsimp only [t19, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t18_ok]; decide

private def t20 : CertTree := (.advance 0 2 (.branch false b53 [(2,b54),(4,(.branch false (dl 10000 [(1000,a93),(1000,a28)] []) [(2,(dl 10000 [(1000,a94),(1000,p 0x114483144188)] [])),(5,(.branch false b15 [(2,.conflictDup 0 4 3 6),(6,(.advance 3 5 (.advance 6 8 (.branch false (dl 10000 [(1000,p 0x34518828c2)] []) [(2,.conflictDup 0 3 3 6)]))))])),(6,.conflictDup 3 5 6 8)])),(5,(.branch false b0 [(2,b68),(4,(.branch false b15 [(2,.conflictDup 0 4 3 6),(6,.conflictDup 3 6 5 8)])),(6,(.branch false b2 [(2,.conflictDup 0 3 5 7),(4,(.advance 6 8 (.branch false b1 [(2,.conflictDup 1 4 3 6)])))]))])),(6,(.branch false b18 [(2,(dl 10003 [(1429,a39),(1429,p 0x113c62902946)] [])),(4,(.advance 6 8 (.branch false b8 [(2,(.advance 3 5 (.branch false b11 [(5,.conflictDup 0 5 4 7)]))),(5,(.advance 3 5 (.branch false b11 [(2,.conflictDup 0 4 3 6)])))]))),(5,(.advance 6 8 (.branch false b57 [(2,.conflictDup 1 3 5 7),(4,(.branch false b1 [(2,.conflictDup 0 5 3 8)]))])))]))]))
private theorem t20_ok : checkTreeNode 9 44 5 [1,4,0,3,0,0,0,2] [] subLbs_9 t20 = true := by
  decide

private def t21 : CertTree := (.branch false (dl 10000 [(1250,p 0x4514462905922082),(1250,p 0x1134529438a1082)] []) [(1,t20),(2,b64),(4,b69),(5,(.branch false (dl 9998 [(385,p 0x20e70a1082),(769,a37),(769,p 0x2241cc4472905922082)] []) [(1,(.advance 0 2 (.branch false (dl 9997 [(769,a7),(769,a29)] []) [(2,b68),(4,(.branch false b70 [(2,.conflictDup 0 3 3 6),(6,.conflictDup 3 6 5 8)])),(6,(.branch false (dl 9997 [(769,a8),(769,a33)] []) [(2,.conflictDup 2 4 5 7),(4,.conflictDup 3 5 5 7)]))]))),(2,(dl 10002 [(1667,p 0x1120e61e314814a3122082)] [])),(4,(dl 10003 [(1429,p 0x1120e61072873905922082)] [])),(6,(.branch false (dl 10000 [(2500,p 0x529448a1082),(2500,p 0x34529048a1082)] []) [(1,.conflictDup 0 2 6 8),(2,.conflictDup 2 4 5 7),(4,.conflictDup 3 5 5 7)]))])),(6,(.branch false b71 [(1,.conflictDup 0 2 6 8),(2,(.advance 6 8 (.branch false b44 [(1,.conflictDup 0 2 2 4),(4,(.advance 2 4 (.branch false b72 [(1,.conflictDup 0 3 2 5),(5,.conflictDup 2 5 5 8)]))),(5,(.advance 2 4 (.branch false (dl 10002 [(1667,p 0x1e314814a3122082)] []) [(1,(dl 10000 [(5000,p 0x162948)] [])),(4,b67)])))]))),(4,(.advance 6 8 (.branch false b73 [(1,.conflictDup 0 2 3 5),(2,b72),(5,b74)]))),(5,b19)]))])
private theorem t21_ok : checkTreeNode 9 44 4 [1,0,0,3,0,0,0,2] [] subLbs_9 t21 = true := by
  dsimp only [t21, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t20_ok]; decide

private def t22 : CertTree := (.advance 0 2 (.branch false (dl 10003 [(1429,a86)] []) [(2,b28),(3,(.branch false (dl 9999 [(909,a93),(909,a50),(909,a49)] []) [(2,(dl 9999 [(909,a94),(909,p 0x89a318a),(909,p 0x114483143988)] [])),(5,(.branch false b75 [(2,b76),(6,.conflictDup 4 6 6 8)])),(6,.conflictDup 3 5 6 8)])),(5,(.branch false b77 [(2,(.branch false (dl 10000 [(5000,p 0x839c2908)] []) [(3,.conflictDup 1 3 3 5),(6,(dl 10000 [(5000,p 0x2908)] []))])),(3,(.branch false b75 [(2,b76),(6,.conflictDup 3 6 5 8)])),(6,.conflictDup 4 6 6 8)])),(6,(.branch false (dl 10003 [(1429,p 0x890628d2c418820c2)] []) [(2,(.advance 6 8 (.branch false b27 [(3,.conflictDup 0 3 3 5),(5,.conflictDup 0 3 4 6)]))),(3,(.advance 6 8 (.branch false b8 [(2,(.advance 3 5 (.branch false b11 [(5,.conflictDup 0 4 3 6)]))),(5,(.advance 3 5 (.branch false b11 [(2,.conflictDup 1 5 3 7)])))]))),(5,(.advance 6 8 (.branch false b25 [(2,.conflictDup 1 3 5 7),(3,(.advance 4 6 (.branch false b11 [(2,.conflictDup 0 4 3 7)])))])))]))]))
private theorem t22_ok : checkTreeNode 9 44 5 [1,4,0,0,3,0,0,2] [] subLbs_9 t22 = true := by
  decide

private def t23 : CertTree := (.branch false (dl 9996 [(714,p 0x1120c51a5922082),(714,p 0x18c61638a1082),(714,a73),(714,a44)] []) [(1,.conflictDup 0 2 6 8),(2,(.advance 6 8 (.branch false (dl 10006 [(455,a74),(1364,a64),(455,a62)] []) [(1,(.advance 0 2 (.branch false (dl 10000 [(2000,p 0x111cc5162906)] []) [(3,.conflictDup 1 3 3 5),(5,.conflictDup 1 3 4 6)]))),(3,(.branch false (dl 10001 [(833,a65),(417,a96)] []) [(1,(.advance 0 2 (.advance 3 5 (.branch false b79 [(5,.conflictDup 0 4 3 6)])))),(5,.conflictDup 2 5 4 7)])),(5,(dl 10006 [(455,a74),(1364,a68),(455,a67)] []))]))),(3,(.advance 6 8 (.branch false b73 [(1,.conflictDup 0 2 3 5),(2,(dl 10000 [(1000,a96),(2000,p 0x1084)] [])),(5,b74)]))),(5,(dl 9996 [(714,p 0x1a5922082),(714,p 0x1638a1082),(714,a73),(714,a78)] []))])
private theorem t23_ok : checkTreeNode 9 44 5 [1,0,0,0,3,0,4,2] [] subLbs_9 t23 = true := by
  decide

private def t24 : CertTree := (.branch false (dl 10000 [(1250,p 0x45120c51a5922082),(1250,p 0x1118c61238a1082)] []) [(1,t22),(2,(.branch false (dl 10000 [(500,p 0x22890628d1483162882),(1000,p 0x2288e628b14830e1882),(500,p 0x2278c628b10830e1882)] []) [(1,(dl 9998 [(833,a13),(833,a98),(1667,a90)] [])),(3,(dl 9996 [(714,p 0x8a2418a18c4162882),(714,a58)] [])),(5,(.branch false (dl 10000 [(1000,a59),(500,a60),(500,p 0x41ce10840e1882)] []) [(1,(.advance 0 2 (.advance 4 6 (.branch false (dl 10000 [(1250,a99),(1250,p 0x839c2108)] []) [(3,(dl 10000 [(1250,a100),(1250,a97)] [])),(6,.conflictDup 0 3 6 8)])))),(3,(dl 10000 [(1000,p 0x2241cc20e5122082),(500,p 0x2241cc20e50e1882),(500,p 0x20e70e1882)] [])),(6,.conflictDup 4 6 6 8)])),(6,(.branch false (dl 10000 [(500,a62),(1000,a64),(500,p 0x78c628b10830e1882)] []) [(1,.conflictDup 0 2 6 8),(3,(dl 10000 [(625,a65),(625,p 0x448314398818c3162882)] [])),(5,(dl 10000 [(500,a67),(1000,a68),(500,a91)] []))]))])),(3,b69),(5,(.branch false (dl 10003 [(1290,p 0x2241cc20e51a58e1882),(323,a76),(323,p 0x2241cc20e51e6962882)] []) [(1,(.advance 0 2 (.advance 4 6 (.branch false (dl 10003 [(1290,a51),(323,a52)] []) [(2,(.branch false (dl 10003 [(1290,p 0x2241cc20e51a2906),(323,a53)] []) [(3,(.branch false b78 [(6,.conflictDup 0 5 3 7)])),(6,.conflictDup 1 3 5 7)])),(3,(dl 10001 [(1290,a54),(323,a55)] [])),(6,(dl 10003 [(1290,a56),(323,a57)] []))])))),(2,(dl 10003 [(1290,a60),(323,a63),(323,p 0x1120e610728f1883162882)] [])),(3,(dl 10003 [(1290,p 0x890730839458e1882),(323,a76),(323,p 0x1120e61072873906962882)] [])),(6,.conflictDup 4 6 6 8)])),(6,t23)])
private theorem t24_ok : checkTreeNode 9 44 4 [1,0,0,0,3,0,0,2] [] subLbs_9 t24 = true := by
  dsimp only [t24, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t22_ok, t23_ok]; decide

private def t25 : CertTree := (.advance 0 2 (.branch false (dl 10000 [(2500,p 0x2241cc34d24318818c2)] []) [(2,(.branch false (dl 9997 [(1538,p 0x4483986962106),(769,p 0x1120e61e68a41842082102)] []) [(3,(dl 9997 [(1538,a101),(769,a30)] [])),(4,.conflictDup 1 3 4 6),(6,.conflictDup 1 3 5 7)])),(3,(.branch false b80 [(2,b61),(4,(.branch false b81 [(2,.conflictDup 0 3 3 5),(6,.conflictDup 3 5 5 8)])),(6,(.branch false (dl 10000 [(2000,p 0x629418c6),(2000,a88)] []) [(2,.conflictDup 1 3 5 8),(4,(dl 10000 [(2000,a47),(2000,a82)] []))]))])),(4,(.branch false (dl 10000 [(2500,p 0x890730d24318818c2)] []) [(2,(.branch false (dl 10000 [(1000,a99),(1000,p 0x1120e6162106)] []) [(3,(.advance 4 6 (.branch false b78 [(6,.conflictDup 0 6 3 8)]))),(6,.conflictDup 1 3 5 7)])),(3,(.branch false b81 [(2,.conflictDup 0 3 3 5),(6,.conflictDup 3 5 5 8)])),(6,.conflictDup 4 6 6 8)])),(6,(dl 10000 [(10000,p 0x59218c6)] []))]))
private theorem t25_ok : checkTreeNode 9 44 5 [1,4,0,0,0,3,0,2] [] subLbs_9 t25 = true := by
  decide

private def t26 : CertTree := (.branch false (dl 10000 [(2500,p 0x44839869a48e1882)] []) [(1,t25),(2,b66),(3,(.branch false (dl 10000 [(2500,p 0x2241cc34629048e1882)] []) [(1,(.advance 0 2 (.branch false b80 [(2,b61),(4,(.branch false b70 [(2,.conflictDup 0 3 3 6),(6,.conflictDup 3 5 5 7)])),(6,(.branch false (dl 10000 [(2500,p 0x1a314824318818c2)] []) [(2,.conflictDup 2 4 5 8),(4,.conflictDup 3 5 5 8)]))]))),(2,(.branch false (dl 10000 [(1000,p 0x1120e622314814a3122082),(1000,p 0x890730d14a40e1882)] []) [(1,(dl 10000 [(1000,a102),(1000,a101)] [])),(4,.conflictDup 2 4 4 6),(6,.conflictDup 2 4 5 7)])),(4,(dl 10000 [(1250,p 0x1120e61072883906922082)] [])),(6,(dl 10000 [(5000,p 0x629448a1082)] []))])),(4,(.branch false (dl 10002 [(1111,a61),(556,p 0x2241cc20e51a48e1882)] []) [(1,(.advance 0 2 (.advance 4 6 (.branch false b77 [(2,(.branch false (dl 10002 [(1111,a99),(556,p 0x2241cc20e51a2106)] []) [(3,.conflictDup 1 3 3 5),(6,.conflictDup 0 3 5 8)])),(3,(.branch false (dl 10002 [(1111,a16),(556,p 0x44839841ca24318818c2)] []) [(2,.conflictDup 0 3 3 6),(6,.conflictDup 3 5 5 7)])),(6,(dl 10001 [(1111,p 0xd2c418820c2),(556,p 0xd24318818c2)] []))])))),(2,(dl 10002 [(1111,a59),(556,p 0x1120e610728d10830e1882)] [])),(3,(dl 10002 [(1111,p 0x89073083945922082),(556,p 0x890730839448e1882)] [])),(6,.conflictDup 4 6 6 8)])),(6,(dl 10000 [(5000,p 0x69248a1082)] []))])
private theorem t26_ok : checkTreeNode 9 44 4 [1,0,0,0,0,3,0,2] [] subLbs_9 t26 = true := by
  dsimp only [t26, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t25_ok]; decide

private def t27 : CertTree := (.branch false (dl 10000 [(1000,a70),(1000,p 0x631848a1082),(1000,a75)] []) [(1,(.advance 0 2 (.branch false b8 [(2,(.advance 3 5 (.branch false b11 [(5,.conflictDup 0 4 3 6)]))),(5,(.advance 3 5 (.branch false b11 [(2,.conflictDup 0 3 3 6)])))]))),(2,(.branch false b72 [(1,(.advance 0 2 (.advance 3 5 (.advance 2 4 (.branch false b11 [(5,.conflictDup 1 5 3 7)]))))),(5,.conflictDup 2 5 4 7)])),(5,.conflictDup 3 5 5 7)])
private theorem t27_ok : checkTreeNode 9 44 7 [1,0,0,4,6,0,3,2] [] subLbs_9 t27 = true := by
  decide

private def t28 : CertTree := (.branch false b71 [(1,(.advance 0 2 (.branch false b7 [(2,(.branch false b36 [(4,(.branch false b11 [(5,.conflictDup 0 5 3 8)])),(5,.conflictDup 2 4 5 7)])),(4,(.branch false b8 [(2,(.branch false b11 [(5,.conflictDup 1 5 3 8)])),(5,.conflictDup 3 5 5 7)])),(5,(.branch false b10 [(2,.conflictDup 2 4 5 8),(4,.conflictDup 3 5 5 8)]))]))),(2,(.branch false b31 [(1,(.advance 0 2 (.branch false (dl 10000 [(2500,p 0x113452902946)] []) [(4,.conflictDup 1 3 3 5),(5,.conflictDup 0 3 5 8)]))),(4,(.branch false (dl 10000 [(1250,a66),(1250,a81)] []) [(1,(.advance 0 2 (.advance 2 4 (.advance 3 5 (.branch false b11 [(5,.conflictDup 0 5 3 7)]))))),(5,.conflictDup 3 5 5 7)])),(5,.conflictDup 2 4 5 7)])),(4,t27),(5,b19)])
private theorem t28_ok : checkTreeNode 9 44 6 [1,0,0,4,0,0,3,2] [] subLbs_9 t28 = true := by
  dsimp only [t28, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t27_ok]; decide

private def t29 : CertTree := (.advance 6 8 t28)
private theorem t29_ok : checkTreeNode 9 44 5 [1,0,0,4,0,0,3,2] [] subLbs_9 t29 = true := by
  dsimp only [t29, checkTreeNode]; rw [t28_ok]; decide

private def t30 : CertTree := (.branch false b32 [(1,(.advance 0 2 (.branch false b8 [(2,(.advance 3 5 (.branch false b11 [(5,.conflictDup 1 5 3 8)]))),(5,(.advance 3 5 (.branch false b11 [(2,.conflictDup 0 3 3 6)])))]))),(2,(.branch false b50 [(1,(.advance 0 2 (.advance 3 5 (.branch false b51 [(5,.conflictDup 1 4 3 6)])))),(5,.conflictDup 2 5 4 8)])),(5,.conflictDup 3 5 5 7)])
private theorem t30_ok : checkTreeNode 9 44 7 [1,0,0,6,4,0,3,2] [] subLbs_9 t30 = true := by
  decide

private def t31 : CertTree := (.branch false b47 [(1,(.advance 0 2 (.branch false b48 [(2,(.branch false b58 [(3,(.branch false b11 [(5,.conflictDup 1 4 3 6)])),(5,.conflictDup 1 3 5 8)])),(3,(.branch false b8 [(2,(.branch false b11 [(5,.conflictDup 1 5 3 8)])),(5,.conflictDup 3 5 5 7)])),(5,b29)]))),(2,(.branch false (dl 10000 [(500,p 0x890628b14830e1882),(1000,a74),(1000,p 0x890628d1483122082)] []) [(1,(.advance 0 2 (.branch false b49 [(3,.conflictDup 1 3 3 5),(5,.conflictDup 1 3 4 6)]))),(3,(.branch false (dl 10003 [(1429,a66)] []) [(1,(.advance 0 2 (.branch false b79 [(5,.conflictDup 1 4 3 6)]))),(5,.conflictDup 2 5 4 8)])),(5,b42)])),(3,t30),(5,b52)])
private theorem t31_ok : checkTreeNode 9 44 6 [1,0,0,0,4,0,3,2] [] subLbs_9 t31 = true := by
  dsimp only [t31, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t30_ok]; decide

private def t32 : CertTree := (.advance 6 8 t31)
private theorem t32_ok : checkTreeNode 9 44 5 [1,0,0,0,4,0,3,2] [] subLbs_9 t32 = true := by
  dsimp only [t32, checkTreeNode]; rw [t31_ok]; decide

private def t33 : CertTree := (.branch false b33 [(1,.conflictDup 0 2 6 8),(2,(.advance 6 8 (.branch false b34 [(1,b35),(3,(.branch false (dl 9996 [(833,a69),(833,p 0x89e294814a3122082)] []) [(1,b36),(4,(.branch false b37 [(1,.conflictDup 0 3 3 5),(5,.conflictDup 3 5 5 8)])),(5,.conflictDup 2 4 5 7)])),(4,(.branch false b38 [(1,(.advance 0 2 (.branch false b39 [(3,(.branch false b40 [(5,.conflictDup 2 5 4 7)])),(5,.conflictDup 0 3 5 7)]))),(3,(.branch false b41 [(1,.conflictDup 0 3 3 5),(5,.conflictDup 2 5 4 7)])),(5,b42)])),(5,(.branch false b43 [(1,.conflictDup 1 3 5 8),(3,.conflictDup 2 4 5 8),(4,(dl 10000 [(2500,a91)] []))]))]))),(3,t29),(4,t32),(5,(dl 9998 [(3529,a83),(588,p 0x8a27921882)] []))])
private theorem t33_ok : checkTreeNode 9 44 4 [1,0,0,0,0,0,3,2] [] subLbs_9 t33 = true := by
  dsimp only [t33, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t29_ok, t32_ok]; decide

private def t34 : CertTree := (.branch false (dl 10000 [(1250,p 0x8a289a5922082),(1250,p 0x89a59238a1082)] []) [(1,t17),(2,t19),(3,t21),(4,t24),(5,t26),(6,t33)])
private theorem t34_ok : checkTreeNode 9 44 3 [1,0,0,0,0,0,0,2] [] subLbs_9 t34 = true := by
  dsimp only [t34, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t17_ok, t19_ok, t21_ok, t24_ok, t26_ok, t33_ok]; decide

private def t35 : CertTree := (.branch false (dl 10000 [(1250,p 0x228a289a5922082),(1250,p 0x2289a59238a1082)] []) [(1,t3),(2,(dl 10000 [(2000,p 0x114513cb1483121882)] [])),(3,t6),(4,t9),(5,(dl 10002 [(1667,p 0x1144839889a4922082)] [])),(6,t13),(7,t34)])
private theorem t35_ok : checkTreeNode 9 44 2 [1,0,0,0,0,0,0,0] [] subLbs_9 t35 = true := by
  dsimp only [t35, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t3_ok, t6_ok, t9_ok, t13_ok, t34_ok]; decide

private def t36 : CertTree := (.branch false (dl 9998 [(714,p 0x228a231482c518820c2),(1429,a27),(714,a106)] []) [(2,(dl 9998 [(714,p 0x8a288c520528c2944),(1429,a27),(714,p 0x2289a3148)] [])),(4,(.branch false b82 [(2,.conflictDup 0 3 3 5),(5,(.branch false b83 [(2,.conflictDup 2 4 4 6),(6,(.branch false b84 [(2,.conflictDup 0 4 3 6)]))])),(6,(.branch false b85 [(2,.conflictDup 1 3 6 8),(5,(.advance 6 8 (.branch false b84 [(2,.conflictDup 1 3 3 5)])))]))])),(5,(.branch false (dl 10002 [(1667,a5),(1667,a7)] []) [(2,(dl 10002 [(1667,a5),(1667,a95)] [])),(4,(.branch false (dl 10002 [(1667,p 0x44839839ca24418820c2)] []) [(2,.conflictDup 0 3 3 5),(6,(.branch false b1 [(2,.conflictDup 0 4 3 6)]))])),(6,(.branch false b2 [(2,.conflictDup 2 4 5 7),(4,.conflictDup 3 5 5 7)]))])),(6,(.branch false b7 [(2,.conflictDup 1 3 6 8),(4,(.advance 6 8 (.branch false b8 [(2,b9),(5,(.branch false b11 [(2,.conflictDup 1 4 4 6)]))]))),(5,(dl 10000 [(4000,p 0x294a),(2000,p 0x1a294824418818c2)] []))]))])
private theorem t36_ok : checkTreeNode 9 44 6 [3,1,0,5,0,0,0,2] [] subLbs_9 t36 = true := by
  decide

private def t37 : CertTree := (.branch false (dl 9999 [(909,p 0x22890628d2c518820c2),(909,a98),(909,a10)] []) [(2,(dl 9999 [(909,p 0x1144831468a41852082102),(909,a98),(909,a12)] [])),(3,(.branch false b82 [(2,.conflictDup 0 3 3 5),(5,(.branch false b83 [(2,.conflictDup 0 4 3 6),(6,(.branch false b84 [(2,.conflictDup 1 6 3 8)]))])),(6,(.branch false b85 [(2,.conflictDup 1 3 6 8),(5,(.advance 6 8 (.branch false b84 [(2,.conflictDup 1 3 3 5)])))]))])),(5,(.branch false (dl 10003 [(556,p 0x1120e610728d2c518820c2),(1111,p 0x1120e610728d24418818c2)] []) [(2,.conflictDup 0 3 4 6),(3,(.branch false b83 [(2,.conflictDup 0 3 3 5),(6,(.branch false b84 [(2,.conflictDup 1 6 3 8)]))])),(6,b5)])),(6,(.branch false b48 [(2,.conflictDup 1 3 6 8),(3,(.advance 6 8 (.branch false b8 [(2,b9),(5,(.branch false b11 [(2,.conflictDup 0 4 3 6)]))]))),(5,(dl 9999 [(3333,a89),(3333,a18)] []))]))])
private theorem t37_ok : checkTreeNode 9 44 6 [3,1,0,0,5,0,0,2] [] subLbs_9 t37 = true := by
  decide

private def t38 : CertTree := (.branch false (dl 10000 [(417,p 0x45134b1c318818c2),(833,p 0x45144d2c518820c2),(833,a84),(417,p 0x45134b24418818c2)] []) [(2,(dl 10000 [(417,p 0x2289a2908),(833,p 0x228a268a41852082102),(833,a84),(417,p 0x1144d2c420c2104)] [])),(3,t36),(4,t37),(5,(.branch false b59 [(2,(dl 10000 [(1250,p 0x1120e62268a41842082102),(1250,p 0x20e7162108)] [])),(3,(.branch false b60 [(2,(dl 10000 [(1250,a102),(1250,a31)] [])),(4,(.branch false b62 [(2,.conflictDup 0 4 3 6),(6,.conflictDup 3 5 5 7)])),(6,(.branch false (dl 10002 [(1667,p 0x22314824418820c2)] []) [(2,.conflictDup 0 3 5 7),(4,.conflictDup 3 5 5 8)]))])),(4,(.branch false b63 [(2,.conflictDup 0 3 4 6),(3,(.branch false b62 [(2,b78),(6,.conflictDup 3 5 5 7)])),(6,b5)])),(6,b12)])),(6,b6)])
private theorem t38_ok : checkTreeNode 9 44 5 [3,1,0,0,0,0,0,2] [] subLbs_9 t38 = true := by
  dsimp only [t38, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t36_ok, t37_ok]; decide

private def t39 : CertTree := (.advance 0 2 t38)
private theorem t39_ok : checkTreeNode 9 44 4 [3,1,0,0,0,0,0,2] [] subLbs_9 t39 = true := by
  dsimp only [t39, checkTreeNode]; rw [t38_ok]; decide

private def t40 : CertTree := (.branch false (dl 10000 [(417,p 0x8a26963863107),(833,p 0x8a289a58a3109),(833,a105),(417,p 0x8a26964883107)] []) [(0,t39),(2,(dl 10000 [(417,p 0x8a268a4207),(833,p 0x45144d14830a4109),(833,a105),(417,p 0x45134b1083084107)] [])),(3,(dl 10000 [(500,p 0x45144629058a3109),(1000,p 0x2268a5285),(500,p 0x4513452904883107),(500,p 0x4514462905883109)] [])),(4,(dl 10000 [(500,p 0x45118c5163863107),(1000,p 0x45120c51a58a3109),(500,p 0x1118c6084205),(500,p 0x4463184863185)] [])),(5,(dl 10002 [(278,p 0x4483986963863107),(556,p 0x839c5884205),(278,p 0x4483986964883107),(1111,p 0x44839889a5883109)] [])),(6,(dl 10001 [(333,p 0x226963863107),(667,p 0x2289a58a3109),(667,p 0x1a5884205),(333,p 0x226964883107),(2000,p 0x6964863185)] []))])
private theorem t40_ok : checkTreeNode 9 44 3 [0,1,0,0,0,0,0,2] [] subLbs_9 t40 = true := by
  dsimp only [t40, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t39_ok]; decide

private def t41 : CertTree := (.branch false (dl 10000 [(417,p 0x228a26963863107),(1250,a103),(833,p 0x228a289a58a3109),(833,a104),(417,p 0x228a26964883107)] []) [(0,(dl 9999 [(3333,a23),(1111,a3),(1111,a2),(1111,a1)] [])),(2,(dl 10000 [(417,p 0x228a268a4207),(1250,a103),(833,p 0x1145144d14830a4109),(833,a104),(417,p 0x1145134b1083084107)] [])),(3,(dl 10000 [(417,p 0x114513452903863107),(1250,a103),(833,p 0x1145144629058a3109),(833,p 0x8a268a5285),(417,p 0x114513452904883107)] [])),(4,(dl 10000 [(417,p 0x1145118c5163863107),(1250,a103),(833,p 0x1145120c51a58a3109),(833,p 0x45118c6084205),(417,p 0x1145118c5164883107)] [])),(5,(dl 10000 [(417,p 0x114483986963863107),(1250,a103),(833,p 0x1144839889a58a3109),(833,p 0x44839c5884205),(417,p 0x114483986964883107)] [])),(6,(dl 10000 [(417,p 0x112107226963863107),(1250,a103),(833,p 0x1121072289a58a3109),(833,p 0x1121071a5884205),(417,p 0x112107226964883107)] [])),(7,t40)])
private theorem t41_ok : checkTreeNode 9 44 2 [0,1,0,0,0,0,0,0] [] subLbs_9 t41 = true := by
  dsimp only [t41, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t40_ok]; decide

private def t42 : CertTree := (.branch true (dl 10000 [(1250,p 0x45145134b249),(1250,p 0x45134b247145),(2500,a0)] []) [(0,t35),(1,t41),(2,(dl 10000 [(3125,a0),(625,p 0x228a26962906249),(1250,p 0x228a28962906247)] [])),(3,(.branch false (dl 10000 [(3500,a0),(250,p 0x228a268c5209249),(500,p 0x228a2890520b2c9),(250,p 0x228a258a5209245),(1000,a107),(500,p 0x228a278e520b249)] []) [(0,(dl 10003 [(1429,p 0x44739c1084),(1429,a20)] [])),(1,(dl 10000 [(3500,a0),(250,p 0x114513462904883109),(500,p 0x1145144829058a3109),(250,p 0x114512c52904883105),(1000,p 0x88e7383),(500,p 0x114513c72905883109)] [])),(2,(dl 10000 [(3500,a0),(250,p 0x8a289a3148249),(500,p 0x1145144829029462c9),(250,p 0x8a28962948245),(1000,a107),(500,p 0x114513c72902946249)] [])),(4,(dl 10000 [(3500,a0),(250,p 0x1145118c50c6209249),(500,p 0x1145120c510620b2c9),(250,p 0x228906309245),(1000,a107),(500,p 0x114511cc50e620b249)] [])),(5,(dl 10000 [(3500,a0),(250,p 0x1144839868c5209249),(500,p 0x11448398890520b2c9),(250,p 0x1144839858a5209245),(1000,a107),(500,p 0x1144839878e520b249)] [])),(6,(dl 10000 [(3500,a0),(250,p 0x1121072268c5209249),(500,p 0x11210722890520b2c9),(250,p 0x1121072258a5209245),(1000,p 0x4210143),(500,p 0x1121072278e520b249)] [])),(7,(.branch false (dl 10002 [(385,p 0x8a268c5209249),(769,p 0x8a2890520b2c9),(385,p 0x8a258a5209245),(769,a108)] []) [(0,(.branch false (dl 9996 [(714,p 0x4513462904922082),(714,p 0x4514482905962082),(714,a109)] []) [(1,(dl 9996 [(714,a106),(714,p 0x228a241482c518820c2),(714,a38)] [])),(2,(dl 9996 [(714,p 0x1144d18a4122082),(714,p 0x228a2414814a3162082),(714,a109)] [])),(4,(dl 9996 [(714,p 0x2288c62863104922082),(714,p 0x2289062883105962082),(714,a109)] [])),(5,(dl 9996 [(714,p 0x2241cc3462904922082),(714,p 0x2241cc4482905962082),(714,a109)] [])),(6,(.branch false (dl 9996 [(714,p 0x113462904922082),(714,p 0x114482905962082)] []) [(1,(.advance 6 8 (.branch false (dl 10005 [(690,p 0x8a241482c518820c2),(690,p 0x44b14a41218c4),(345,p 0x89a31482c418820c2)] []) [(2,.conflictDup 0 2 2 4),(4,.conflictDup 0 2 3 5),(5,(dl 9999 [(714,p 0x2241482c518820c2),(1429,p 0xb14a41218c4)] []))]))),(2,.conflictDup 2 4 6 8),(4,.conflictDup 3 5 6 8),(5,(dl 9996 [(714,p 0x3462904922082),(714,p 0x4482905962082)] []))]))])),(1,(dl 10002 [(385,p 0x4513462904883109),(769,p 0x45144829058a3109),(385,p 0x4512c52904883105),(769,p 0xe7383)] [])),(2,(dl 10002 [(385,p 0x2289a3148249),(769,p 0x45144829029462c9),(385,p 0x228962948245),(769,a108)] [])),(4,(dl 10002 [(385,p 0x45118c50c6209249),(769,p 0x45120c510620b2c9),(385,p 0x8906309245),(769,a108)] [])),(5,(dl 10002 [(385,p 0x44839868c5209249),(769,p 0x448398890520b2c9),(385,p 0x44839858a5209245),(769,a108)] [])),(6,(dl 10002 [(385,p 0x2268c5209249),(769,p 0x22890520b2c9),(385,p 0x2258a5209245),(769,p 0x143)] []))]))]))])
private theorem t42_ok : checkTreeNode 9 44 1 [0,0,0,0,0,0,0,0] [] subLbs_9 t42 = true := by
  dsimp only [t42, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t35_ok, t41_ok]; decide

private def root_9 : CertTree := t42
private theorem root_9_ok : checkTree 9 44 subLbs_9 root_9 = true := by
  unfold checkTree root_9; have hr := t42_ok; simpa [fgInit] using hr

/-- Certified shifted-rank polymatroid lower bound `G(9) >= 44` (`1257` tree nodes). -/
theorem gap_lower_9 : GolombGapLowerBound 9 44 :=
  golombGapLowerBound_of_checkTree subLbs_9_valid root_9_ok

/-- Official `LeapsInBounds.Golomb.LowerBound 9 44` theorem. -/
theorem lower_9 : LowerBound 9 44 :=
  lowerBound_of_golombGapLowerBound (by decide) gap_lower_9

end LeapsInBounds.Proofs.GolombShiftedPolymatroid.Golomb_n9
