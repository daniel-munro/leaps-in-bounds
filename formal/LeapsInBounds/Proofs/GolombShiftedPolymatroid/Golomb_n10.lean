import LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
import LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace LeapsInBounds.Proofs.GolombShiftedPolymatroid.Golomb_n10
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

private def subLbs_10 : List (Nat × Nat) := []
private theorem subLbs_10_valid : SubLbsValid subLbs_10 := by
  intro s _ g _; exact Nat.zero_le _

abbrev p := decPacked 64 0
abbrev dl := CertTree.dual
private def a0 := p 0x129483
private def a1 := p 0x9a679a5922082
private def a2 := p 0x9a699e6962882
private def a3 := p 0x79a59238a1082
private def a4 := p 0x4cd34b10830e1882
private def a5 := p 0x4d33c62905922082
private def a6 := p 0x14a50a1082
private def a7 := p 0x4cd18c51638e1882
private def a8 := p 0x2668c628b1c318818c2
private def a9 := p 0x18c61218c6
private def a10 := p 0x26992628d1883162882
private def a11 := p 0x2699262873106962882
private def a12 := p 0x3c631838a1082
private def a13 := p 0x133c631448e1882
private def a14 := p 0x2649cc24e51e6962882
private def a15 := p 0x1ce71238a1082
private def a16 := p 0x131ce61648e1882
private def a17 := p 0xd18c51638e1882
private def a18 := p 0xd18c51638a1082
private def a19 := p 0x4c939879a5922082
private def a20 := p 0x4c939889a5922082
private def a21 := p 0x69238a1082
private def a22 := p 0x2679a5922082
private def a23 := p 0x2699e6962882
private def a24 := p 0x1a59238a1082
private def a25 := p 0x9a699e31482c418820c2
private def a26 := p 0x2679a294a
private def a27 := p 0x4d324e61e31482c418820c2
private def a28 := p 0x8420294a
private def a29 := p 0x1324e61e31482c418820c2
private def a30 := p 0x1e31482c418820c2
private def a31 := p 0x1a294a
private def a32 := p 0x294a
private def a33 := p 0x9a6992628f34518828c2
private def a34 := p 0x133c631818c6
private def a35 := p 0x4d324e612728f34518828c2
private def a36 := p 0x131ce71218c6
private def a37 := p 0x992838b1c318818c2
private def a38 := p 0x264a0e250612828f2c518828c2
private def a39 := p 0xb1c318818c2
private def a40 := p 0x2108
private def a41 := p 0x4c941c78c628b24318818c2
private def a42 := p 0x4c941c78c628b1c318818c2
private def a43 := p 0x4c941c992628f2c518828c2
private def a44 := p 0x84202108
private def a45 := p 0x992838f18c5162106
private def a46 := p 0x992838b24318818c2
private def a47 := p 0x78c628b1c318818c2
private def a48 := p 0x4c941c4a0c3cd2c418820c2
private def a49 := p 0x2108162108
private def a50 := p 0x1325071e318a
private def a51 := p 0x133c631838a1082
private def a52 := p 0x9a699262873106962882
private def a53 := p 0x4d33c631448e1882
private def a54 := p 0x2649cc3c62905922082
private def a55 := p 0x9a649cc24e51e6962882
private def a56 := p 0x131ce71238a1082
private def a57 := p 0x4d31ce61648e1882
private def a58 := p 0x4d324c51e6962882
private def a59 := p 0x1324c51e6962882
private def a60 := p 0x2649cc3cd1483122082
private def a61 := p 0x2678c628b10830e1882
private def a62 := p 0x2668c628b10830e1882
private def a63 := p 0x98e730b10830e1882
private def a64 := p 0x131ce60e1882
private def a65 := p 0x34b10830e1882
private def a66 := p 0xf18c60a1082
private def a67 := p 0x134c9314398818c3162882
private def a68 := p 0x739c38a1082
private def a69 := p 0x1324e61272873906962882
private def a70 := p 0x4cd18c5162106
private def a71 := p 0x18c60a1082
private def a72 := p 0x4cd18c50e1882
private def a73 := p 0x59238a1082
private def b0 := dl 9996 [(833,p 0x99a318a14840e1882),(833,a10)] []
private def b1 := dl 10000 [(625,a11),(1250,a12),(625,a13)] []
private def b2 := dl 10000 [(625,a14),(1250,a15),(625,a16)] []
private def b3 := dl 1 [] []
private def b4 := dl 10003 [(1429,a27),(1429,a28)] []
private def b5 := dl 10003 [(1429,p 0x9a649cc3c62902946),(1429,a28)] []
private def b6 := dl 10003 [(1429,p 0x134c939839ca2c418820c2)] []
private def b7 := dl 10003 [(1429,p 0x4c941c4a0c2c418820c2)] []
private def b8 := dl 10000 [(1000,p 0x992730939439c834518828c2)] []
private def b9 := dl 10000 [(1000,p 0x34518828c2)] []
private def b10 := dl 10003 [(1429,p 0x264a0e25061e31482c418820c2),(1429,a28)] []
private def b11 := dl 10003 [(1429,a29)] []
private def b12 := dl 10003 [(1429,p 0x2649cc3c62902946)] []
private def b13 := dl 10003 [(1429,p 0x4c939839ca2c418820c2)] []
private def b14 := dl 10003 [(1429,a30)] []
private def b15 := dl 10003 [(1429,p 0x4c941c99e31482c418820c2),(1429,a28)] []
private def b16 := dl 10003 [(1429,p 0x99283933c62902946),(1429,a28)] []
private def b17 := dl 10003 [(1429,p 0x264a0e4c731431882c418820c2)] []
private def b18 := dl 10000 [(2500,p 0x79a294824318818c2),(2500,a31)] []
private def b19 := dl 10000 [(625,p 0x4d34c931478c41852082902),(1250,p 0x133c63182108),(625,p 0x134cf18c5162106)] []
private def b20 := dl 9999 [(1111,p 0x264a0e4c831439882c518828c2)] []
private def b21 := dl 10000 [(10000,p 0x3c631818c6)] []
private def b22 := dl 10000 [(10000,p 0x739c18c6)] []
private def b23 := dl 10000 [(10000,p 0x631818c6)] []
private def b24 := dl 10000 [(1000,p 0x26992730939439c834518828c2)] []
private def b25 := dl 10000 [(10000,p 0x1ce71218c6)] []
private def b26 := dl 9999 [(3333,a47)] []
private def b27 := dl 10000 [(10000,p 0xf18c61218c6)] []
private def b28 := dl 10000 [(10000,p 0x3c63182108)] []
private def b29 := dl 9999 [(3333,a39)] []
private def b30 := dl 10000 [(1250,p 0x9a649cc3cd2c418820c2),(1250,p 0x4c739c69218c6)] []
private def b31 := dl 10000 [(1250,p 0x4d324e61e68a41842082102),(1250,p 0x131ce71a2108)] []
private def b32 := dl 10004 [(1220,p 0x9a649cc3c62905922082),(732,p 0x4a1014a50a1082),(122,p 0x9a649cc4c929069a3082)] []
private def b33 := dl 10000 [(1250,a5),(1250,p 0x3cd2c529038a1082)] []
private def b34 := dl 10000 [(1250,p 0x2699e314814a3122082),(1250,p 0xf34b14a40a1082)] []
private def b35 := dl 9998 [(1154,a54),(192,p 0x2649cc4c72906962882),(769,a6)] []
private def b36 := dl 10000 [(1250,p 0x133c62905922082),(1250,p 0xd2c529038a1082)] []
private def b37 := dl 10000 [(5000,p 0x839c18c6)] []

private def t0 : CertTree := (.branch false b4 [(2,b5),(4,(.branch false b6 [(2,.conflictDup 0 3 3 5),(6,b7),(7,(.branch false b8 [(2,.conflictDup 1 3 3 5),(6,(.advance 7 9 (.branch false b9 [(2,.conflictDup 0 5 3 7)])))]))])),(6,b10),(7,(.branch false b11 [(2,b12),(4,(.advance 7 9 (.branch false b13 [(2,.conflictDup 1 3 3 5),(6,.conflictDup 3 6 6 9)]))),(6,b14)]))])
private theorem t0_ok : checkTreeNode 10 55 7 [1,3,0,5,0,6,0,0,2] [] subLbs_10 t0 = true := by
  decide

private def t1 : CertTree := (.branch false (dl 10000 [(625,a25),(1250,a26),(625,p 0x9a699e31482c518828c2)] []) [(2,(dl 10000 [(625,p 0x134d33c62902946),(1250,a26),(625,p 0x4d34cf18a40a51852882942)] [])),(4,(.branch false (dl 10008 [(1667,p 0x99e318c),(556,p 0x4d34c731431882c518828c2),(556,p 0x4d34c731439882c518828c2)] []) [(2,.conflictDup 0 3 3 5),(5,(dl 9999 [(1111,p 0x2639ce),(1111,p 0x26992730739439c82c518828c2)] [])),(6,(dl 9999 [(1111,p 0x9420318c),(1111,p 0x264a0e4c731439882c518828c2)] [])),(7,(.branch false (dl 9999 [(2222,p 0x1e318c),(1111,p 0x134c731431882c518828c2)] []) [(2,.conflictDup 1 3 3 5),(5,(.advance 7 9 (.branch false (dl 9999 [(1111,p 0x4c939839ca2c518828c2)] []) [(2,.conflictDup 0 4 3 6),(6,.conflictDup 3 6 6 9)]))),(6,(.advance 7 9 (.branch false (dl 9999 [(1111,p 0x4c731431882c518828c2)] []) [(2,.conflictDup 2 4 6 8),(5,(.advance 3 5 (.branch false b3 [(2,.conflictDup 0 4 3 6)])))])))]))])),(5,t0),(6,(.branch false b15 [(2,b16),(4,(.branch false b17 [(2,.conflictDup 0 3 3 5),(5,b7),(7,(.branch false (dl 9999 [(1111,p 0x4c731439882c518828c2)] []) [(2,.conflictDup 1 3 3 5),(5,.conflictDup 4 6 6 9)]))])),(5,b10),(7,(.branch false b18 [(2,.conflictDup 2 4 6 8),(4,.conflictDup 3 5 6 8),(5,(dl 10003 [(1429,a32),(1429,a30)] []))]))])),(7,(dl 10002 [(3333,p 0x79a294a),(1667,p 0x2679a314824418820c2)] []))])
private theorem t1_ok : checkTreeNode 10 55 6 [1,3,0,5,0,0,0,0,2] [] subLbs_10 t1 = true := by
  dsimp only [t1, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t0_ok]; decide

private def t2 : CertTree := (.branch false b27 [(2,b28),(3,(.advance 7 9 (.branch false b21 [(2,.conflictDup 1 3 3 5),(5,(.branch false b22 [(2,.conflictDup 0 4 3 6),(6,(.branch false b3 [(2,.conflictDup 1 4 3 6)]))])),(6,(.branch false b23 [(2,.conflictDup 2 4 6 9),(5,.conflictDup 4 6 6 8)]))]))),(5,(.advance 7 9 (.branch false b25 [(2,.conflictDup 1 3 4 6),(3,(.branch false b22 [(2,.conflictDup 0 3 3 5),(6,(.branch false b3 [(2,.conflictDup 1 3 3 5)]))])),(6,b29)]))),(6,b26)])
private theorem t2_ok : checkTreeNode 10 55 7 [1,3,0,0,5,0,0,6,2] [] subLbs_10 t2 = true := by
  decide

private def t3 : CertTree := (.branch false (dl 10000 [(625,a33),(1250,p 0x4cf18c61218c6),(625,p 0x9a678c628b24318818c2)] []) [(2,b19),(3,(.branch false (dl 9999 [(1818,a34),(909,p 0x4d34c831439882c518828c2)] []) [(2,.conflictDup 0 3 3 5),(5,(dl 9999 [(1818,p 0x4c739c18c6),(909,p 0x26992730839439c82c518828c2)] [])),(6,b20),(7,(.branch false b21 [(2,.conflictDup 1 3 3 5),(5,(.advance 7 9 (.branch false b22 [(2,.conflictDup 1 4 3 6),(6,.conflictDup 3 6 6 9)]))),(6,(.advance 7 9 (.branch false b23 [(2,(dl 9999 [(3333,p 0x1e318a)] [])),(5,.conflictDup 4 6 6 8)])))]))])),(5,(.branch false (dl 10004 [(667,a35),(1333,a36),(667,p 0x2688e730b1c318818c2)] []) [(2,.conflictDup 0 3 4 6),(3,b24),(6,(dl 9996 [(833,a37),(833,a38)] [])),(7,(.branch false b25 [(2,.conflictDup 1 3 4 6),(3,(.advance 7 9 (.branch false b22 [(2,.conflictDup 1 3 3 5),(6,.conflictDup 3 6 6 9)]))),(6,(dl 9999 [(3333,a39),(3333,a40)] []))]))])),(6,(.branch false (dl 10005 [(690,a41),(345,a42),(690,a43),(345,a44)] []) [(2,(dl 10000 [(1500,a45),(500,p 0x264a0e4c931478c41852082902)] [])),(3,(.branch false b20 [(2,.conflictDup 0 3 3 5),(5,(dl 9999 [(1111,p 0x9928389418420a2c518828c2)] [])),(7,(.branch false (dl 9999 [(1111,p 0x4c831439882c518828c2)] []) [(2,.conflictDup 1 3 3 5),(5,.conflictDup 4 6 6 8)]))])),(5,(dl 10005 [(690,a46),(345,a37),(690,a38),(345,a44)] [])),(7,b26)])),(7,t2)])
private theorem t3_ok : checkTreeNode 10 55 6 [1,3,0,0,5,0,0,0,2] [] subLbs_10 t3 = true := by
  dsimp only [t3, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t2_ok]; decide

private def t4 : CertTree := (.branch false b4 [(2,b5),(4,(.branch false b6 [(2,.conflictDup 0 4 3 6),(6,.conflictDup 3 5 5 7),(7,(.branch false b8 [(2,.conflictDup 0 3 3 5),(6,(.advance 7 9 (.branch false b9 [(2,.conflictDup 1 5 3 7)])))]))])),(6,b10),(7,(.branch false b11 [(2,b12),(4,(.advance 7 9 (.branch false b13 [(2,.conflictDup 0 3 3 5),(6,.conflictDup 3 6 6 9)]))),(6,b14)]))])
private theorem t4_ok : checkTreeNode 10 55 7 [1,3,0,6,0,5,0,0,2] [] subLbs_10 t4 = true := by
  decide

private def t5 : CertTree := (.branch false b30 [(2,b31),(3,t4),(4,(.branch false (dl 10000 [(1250,p 0x4d324e60e728d2c418820c2),(1250,a36)] []) [(2,.conflictDup 0 3 4 6),(3,b24),(6,(dl 10002 [(1667,p 0x13250712830d24418820c2)] [])),(7,(.branch false b25 [(2,.conflictDup 1 3 4 6),(3,(.advance 7 9 (.branch false b22 [(2,.conflictDup 0 3 3 5),(6,.conflictDup 3 6 6 9)]))),(6,(dl 10000 [(2500,p 0xd24318818c2)] []))]))])),(6,(dl 10002 [(1111,a48),(556,p 0x4c941c4a0c3cd24318818c2)] [])),(7,(.branch false (dl 10000 [(10000,p 0x739c59218c6)] []) [(2,(dl 10000 [(10000,p 0x1ce7162108)] [])),(3,(.advance 7 9 (.branch false (dl 10000 [(10000,p 0xe738529418c6)] []) [(2,(dl 10000 [(2500,p 0x131ce61a2948)] [])),(4,(.branch false (dl 10003 [(1429,p 0x4c939839ca24418820c2)] []) [(2,.conflictDup 0 4 3 6),(6,.conflictDup 3 6 5 8)])),(6,b14)]))),(4,(.advance 7 9 (.branch false b25 [(2,.conflictDup 1 3 4 6),(3,(.branch false b22 [(2,(.branch false b3 [(6,.conflictDup 0 4 4 7)])),(6,.conflictDup 3 6 5 8)])),(6,b29)]))),(6,(dl 10000 [(2500,p 0x34b24318818c2)] []))]))])
private theorem t5_ok : checkTreeNode 10 55 6 [1,3,0,0,0,5,0,0,2] [] subLbs_10 t5 = true := by
  dsimp only [t5, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t4_ok]; decide

private def t6 : CertTree := (.branch false (dl 10007 [(417,p 0x134d33cd2c418820c2),(417,p 0x134d34cf34518828c2),(1250,p 0x2679a59218c6),(417,p 0x134cf34b24318818c2)] []) [(2,(dl 10007 [(417,p 0x9a699e68a41842082102),(417,p 0x9a69a678c41852082902),(1250,p 0x99e6962108),(417,p 0x2699e6962106)] [])),(3,t1),(4,t3),(5,t5),(6,(.branch false (dl 10000 [(750,p 0x99283933cd2c418820c2),(250,p 0x992838f34b24318818c2),(500,a49),(250,p 0x99283934cf2c518828c2),(500,p 0x992838f34b1c318818c2)] []) [(2,(dl 10000 [(750,p 0x4c941c99e68a41842082102),(250,p 0x1325071e6962106),(500,a49),(250,p 0x4c941c9a678a41852082902),(500,p 0x4c941c79a2908)] [])),(3,(.branch false b15 [(2,b16),(4,(.branch false b17 [(2,(dl 10003 [(1429,p 0x264a0e4c73143188)] [])),(5,.conflictDup 3 5 5 7),(7,.conflictDup 3 5 6 8)])),(5,b10),(7,b18)])),(4,(.branch false (dl 10000 [(625,a41),(625,a43),(625,a42)] []) [(2,(dl 10000 [(1000,a45),(1000,p 0x264a0e4c731468a41842082102)] [])),(3,(.branch false (dl 10000 [(625,p 0x1325071e318a24318818c2),(625,p 0x264a0e4c931439882c518828c2),(625,p 0x1325071e318a1c318818c2)] []) [(2,(dl 10000 [(625,a50),(625,p 0x264a0e4c93143988),(625,a50)] [])),(5,.conflictDup 3 5 5 7),(7,.conflictDup 3 5 6 8)])),(5,(dl 10000 [(625,a46),(625,a38),(625,a37)] [])),(7,b26)])),(5,(dl 10000 [(750,a48),(250,p 0x264a0e34b24318818c2),(500,a49),(250,p 0x4c941c4a0c4cf2c518828c2),(500,p 0x264a0e34b1c318818c2)] [])),(7,(dl 10000 [(10000,p 0x1a59218c6)] []))])),(7,(dl 10000 [(10000,p 0x79a59218c6)] []))])
private theorem t6_ok : checkTreeNode 10 55 5 [1,3,0,0,0,0,0,0,2] [] subLbs_10 t6 = true := by
  dsimp only [t6, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t1_ok, t3_ok, t5_ok]; decide

private def t7 : CertTree := (.advance 0 2 t6)
private theorem t7_ok : checkTreeNode 10 55 4 [1,3,0,0,0,0,0,0,2] [] subLbs_10 t7 = true := by
  dsimp only [t7, checkTreeNode]; rw [t6_ok]; decide

private def t8 : CertTree := (.advance 7 9 (.branch false (dl 9996 [(714,a58),(714,p 0xf18c61238a1082),(714,a7)] []) [(1,(.advance 0 2 (.branch false b27 [(2,(dl 9999 [(3333,a70)] [])),(3,(.branch false b21 [(2,(dl 9999 [(3333,p 0x99a318a)] [])),(5,(.branch false b37 [(2,(.branch false b3 [(6,.conflictDup 1 6 3 9)])),(6,.conflictDup 4 6 6 8)])),(6,.conflictDup 3 5 6 8)])),(5,(.branch false b25 [(2,(.branch false (dl 10000 [(10000,p 0x739c2108)] []) [(3,(.branch false b3 [(6,.conflictDup 0 6 3 9)])),(6,.conflictDup 1 3 6 9)])),(3,(.branch false b37 [(2,(.branch false b3 [(6,.conflictDup 1 6 3 9)])),(6,.conflictDup 3 6 5 8)])),(6,.conflictDup 4 6 6 8)])),(6,(dl 10000 [(10000,a9)] []))]))),(2,(.branch false (dl 9996 [(714,a61),(714,a10),(238,a71),(238,a62)] []) [(1,(dl 9999 [(3333,p 0x318c),(3333,a70)] [])),(3,(dl 9996 [(714,p 0x4cf18c50e1882),(714,p 0x134c9314318818c3162882),(238,a71),(238,a72)] [])),(5,(.branch false (dl 9997 [(769,a63),(769,p 0x1324e612728d1883162882)] []) [(1,(.advance 0 2 (.branch false (dl 9997 [(769,p 0x131ce6162106),(769,p 0x992730939468c41852082902)] []) [(3,.conflictDup 1 3 3 5),(6,.conflictDup 0 3 6 9)]))),(3,(dl 9997 [(769,a64),(769,p 0x2649cc24e5162882)] [])),(6,.conflictDup 4 6 6 8)])),(6,(dl 9996 [(714,p 0x78c628b10830e1882),(714,p 0x992628d1883162882),(238,a71),(238,p 0x68c628b10830e1882)] []))])),(3,(.branch false (dl 10002 [(667,a11),(1333,a12),(333,p 0x1334631448a1082),(333,p 0x1334631448e1882)] []) [(1,b21),(2,(dl 10002 [(667,a67),(1333,a66),(333,p 0x4cd18c50a1082),(333,a72)] [])),(5,(dl 10001 [(667,a69),(1333,a68),(333,p 0x939c48a1082),(333,p 0x939c48e1882)] [])),(6,.conflictDup 3 5 6 8)])),(5,(dl 10008 [(1818,a15),(455,p 0x2649cc24e51a6922082),(455,p 0x2649cc24e51a6962882)] [])),(6,(dl 10000 [(625,a59),(1250,p 0x18c61238a1082),(625,p 0xf18c51648e1882)] []))]))
private theorem t8_ok : checkTreeNode 10 55 5 [1,0,0,0,4,0,0,3,2] [] subLbs_10 t8 = true := by
  decide

private def t9 : CertTree := (.advance 7 9 (.branch false b33 [(1,(.advance 0 2 (.branch false (dl 10000 [(10000,p 0xf34529418c6)] []) [(2,(dl 10000 [(2500,p 0x2679a2948)] [])),(4,(.branch false (dl 10000 [(1250,p 0x44631818c6),(1250,p 0x134c631431882c418820c2)] []) [(2,(dl 10000 [(1250,p 0x22318c),(1250,p 0x134c63143188)] [])),(5,(.branch false (dl 10003 [(1429,p 0x2649cc2c418820c2)] []) [(2,.conflictDup 0 4 3 6),(6,(.branch false b3 [(2,.conflictDup 1 4 3 6)]))])),(6,.conflictDup 3 5 6 8)])),(5,(dl 10003 [(1429,p 0x739c294a),(1429,p 0x1324e61a31482c418820c2)] [])),(6,(dl 10000 [(10000,p 0x34529418c6)] []))]))),(2,b34),(4,(.branch false (dl 9998 [(1429,a12),(714,a11),(714,p 0x44631848a1082)] []) [(1,b21),(2,(dl 9998 [(1429,a66),(714,a67),(714,p 0x1118c60a1082)] [])),(5,(dl 9998 [(1429,a68),(714,a69),(714,p 0x839c48a1082)] [])),(6,.conflictDup 3 5 6 8)])),(5,b35),(6,b36)]))
private theorem t9_ok : checkTreeNode 10 55 5 [1,0,0,4,0,0,0,3,2] [] subLbs_10 t9 = true := by
  decide

private def t10 : CertTree := (.branch false (dl 10007 [(417,a1),(417,a2),(1250,a3),(417,p 0x99e69648e1882)] []) [(1,.conflictDup 0 2 7 9),(2,(.advance 7 9 (.branch false (dl 9996 [(714,p 0x4cf34b10830e1882),(714,a4),(714,a31),(714,p 0x4d33cd1883122082)] []) [(1,(dl 9996 [(714,p 0x99e6962106),(714,p 0x99a6962106),(714,a31),(714,p 0x2699e68c41842082102)] [])),(3,(dl 9996 [(714,p 0x133cd14a40e1882),(714,p 0x1334d14a40e1882),(714,a31),(714,p 0x2699e314818a3122082)] [])),(4,(dl 10000 [(625,a61),(625,a62),(625,a10)] [])),(5,(.branch false (dl 9996 [(714,p 0x2639cc34b10830e1882),(714,p 0x49ce34b10830e1882),(714,p 0x2649cc3cd1883122082)] []) [(1,(dl 9996 [(714,p 0x4c73986962106),(714,p 0x939c6962106),(714,p 0x1324e61e68c41842082102)] [])),(3,(dl 9996 [(714,p 0x98e730d14a40e1882),(714,p 0x12738d14a40e1882),(714,p 0x1324e61e314818a3122082)] [])),(4,(.branch false (dl 9999 [(909,a63),(909,p 0x1324e60e728d1883122082)] []) [(1,.conflictDup 0 3 4 6),(3,(dl 9999 [(909,a64),(909,p 0x2649cc1ce5122082)] [])),(6,.conflictDup 4 6 6 9)])),(6,(dl 9996 [(714,a65),(714,a65),(714,p 0x3cd1883122082)] []))])),(6,(dl 9996 [(714,p 0xf34b10830e1882),(714,p 0xd34b10830e1882),(714,a31),(714,p 0x133cd1883122082)] []))]))),(3,t9),(4,t8),(5,(.advance 7 9 (.branch false (dl 10000 [(1250,a20),(1250,a73)] []) [(1,(dl 9998 [(3846,p 0x59218c6),(769,p 0x2649cc3cd24318818c2),(769,p 0x2649cc34b24318818c2)] [])),(2,(dl 10003 [(909,a60),(909,a6),(455,p 0x2649cc44d1883122082)] [])),(3,(dl 10001 [(526,p 0x529438a1082),(1053,a54),(526,a6),(263,p 0x2649cc4c72906922082)] [])),(4,(dl 10000 [(1250,p 0x2649cc20e51a5922082),(1250,p 0x1238a1082)] [])),(6,(dl 10000 [(1250,p 0x89a5922082),(1250,a73)] []))]))),(6,(dl 10007 [(417,a22),(417,a23),(1250,a24),(417,p 0x1e69648e1882)] []))])
private theorem t10_ok : checkTreeNode 10 55 4 [1,0,0,0,0,0,0,3,2] [] subLbs_10 t10 = true := by
  dsimp only [t10, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t8_ok, t9_ok]; decide

private def t11 : CertTree := (.branch false (dl 10003 [(667,p 0x134d324c51e6962882),(1000,p 0x134cd18c51638e1882),(333,p 0x133cd18c51638a1082)] []) [(1,(.advance 0 2 (.branch false (dl 9997 [(769,a33),(769,p 0x9a668c628b1c318818c2)] []) [(2,b19),(3,(dl 10000 [(625,p 0x4d34c9314398834518828c2),(1250,a34),(625,p 0x2699e318a24318818c2)] [])),(5,(dl 10000 [(625,a35),(1250,a36),(625,p 0x2698e730b24318818c2)] [])),(6,(dl 9996 [(833,p 0x4c941c68c628b1c318818c2),(833,a43)] [])),(7,(.branch false (dl 9997 [(769,p 0x26992628f34518828c2),(769,a8)] []) [(2,b28),(3,b21),(5,b25),(6,(dl 9999 [(3333,a47),(3333,a40)] []))]))]))),(2,(dl 10002 [(577,p 0x9a6992628f1883162882),(962,p 0x9a678c628b10830e1882),(192,p 0x2679a318a10840e1882),(192,p 0x99e68c628b10830e1882)] [])),(3,(dl 10000 [(625,a52),(1250,a51),(625,a53)] [])),(5,(dl 10000 [(625,a55),(1250,a56),(625,a57)] [])),(6,(dl 9996 [(1176,p 0x992838f18c51648e1882),(588,p 0x992839324c5225962882)] [])),(7,(.branch false (dl 10003 [(667,a58),(1000,a7),(333,p 0x3cd18c51638a1082)] []) [(1,.conflictDup 0 2 7 9),(2,b0),(3,b1),(5,b2),(6,(dl 10003 [(667,a59),(1000,a17),(333,a18)] []))]))])
private theorem t11_ok : checkTreeNode 10 55 4 [1,0,0,0,3,0,0,0,2] [] subLbs_10 t11 = true := by
  decide

private def t12 : CertTree := (.branch false (dl 10007 [(417,p 0x269a679a5922082),(417,p 0x269a699e6962882),(1250,p 0x2679a59238a1082),(417,p 0x2699e69648e1882)] []) [(1,t7),(2,(dl 10004 [(976,p 0x134cf34b10830e1882),(244,p 0x133cd34910830e1882),(366,p 0x134d34cd1883162882),(366,p 0x134d33cd1883122082)] [])),(3,(.branch false (dl 10000 [(1250,p 0x134d33c62905922082),(1250,p 0x133cd2c529038a1082)] []) [(1,(dl 10000 [(1000,a25),(500,p 0x9a679a314824418820c2),(1000,p 0x99e6962948)] [])),(2,(dl 10000 [(1250,p 0x9a699e314814a3122082),(1250,p 0x4cf34b14a40a1082)] [])),(4,(dl 10000 [(1250,a51),(625,a52),(625,a53)] [])),(5,b32),(6,(dl 10000 [(746,p 0x99283933c62905922082),(448,p 0x99283933c72905962882),(149,p 0x26420e2c529038a1082),(597,p 0x992838f2c529038a1082)] [])),(7,(.branch false b33 [(1,.conflictDup 0 2 7 9),(2,b34),(4,(dl 10000 [(1250,a12),(625,a11),(625,a13)] [])),(5,b35),(6,b36)]))])),(4,t11),(5,(.branch false (dl 10000 [(1250,p 0x134c939879a5922082),(1250,p 0x4c739c69238a1082)] []) [(1,(.advance 0 2 (.branch false b30 [(2,b31),(3,(dl 10002 [(833,a27),(417,p 0x4d324e626394834518828c2)] [])),(4,(dl 10003 [(1512,a36),(698,a35),(116,p 0x4d324e60e728d24318818c2),(349,p 0x2678e73091c318818c2)] [])),(6,(dl 10000 [(1250,a48),(1250,p 0x942069218c6)] [])),(7,(.branch false (dl 10000 [(1250,p 0x2649cc3cd2c418820c2),(1250,p 0x739c69218c6)] []) [(2,(dl 10000 [(1250,p 0x1324e61e68a41842082102),(1250,p 0x1ce71a2108)] [])),(3,(dl 10003 [(1429,a29),(1429,a32)] [])),(4,b25),(6,(dl 10000 [(1250,p 0x3cd2c418820c2),(1250,p 0x69218c6)] []))]))]))),(2,(dl 10001 [(641,p 0x9a649cc3cd1483122082),(641,p 0x2639ce34910830e1882),(513,p 0x9a649cc4cd1883122082),(128,p 0x2678e730d10840e1882)] [])),(3,b32),(4,(dl 10000 [(1250,a56),(625,a55),(625,a57)] [])),(6,(dl 10000 [(1250,p 0x992838941879a5922082),(1250,p 0x942069238a1082)] [])),(7,(.branch false (dl 10000 [(1250,a19),(1250,p 0x739c69238a1082)] []) [(1,.conflictDup 0 2 7 9),(2,(dl 10003 [(1429,a60),(714,p 0x18a50a1082)] [])),(3,b35),(4,(dl 10000 [(1250,a15),(625,a14),(625,a16)] [])),(6,(dl 10000 [(1250,p 0x79a5922082),(1250,a21)] []))]))])),(6,(dl 10004 [(976,p 0x1325071e69648e1882),(366,p 0x1325072699e5962882),(366,p 0x1325072679e5922082),(244,p 0x1325071e59638a1082)] [])),(7,t10)])
private theorem t12_ok : checkTreeNode 10 55 3 [1,0,0,0,0,0,0,0,2] [] subLbs_10 t12 = true := by
  dsimp only [t12, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t7_ok, t10_ok, t11_ok]; decide

private def t13 : CertTree := (.branch false (dl 10007 [(417,p 0x9a69a679a5922082),(417,p 0x9a69a699e6962882),(1250,p 0x9a679a59238a1082),(417,p 0x9a699e69648e1882)] []) [(1,(dl 10007 [(417,p 0x4d34d33cd2c418820c2),(417,p 0x4d34d34cf34518828c2),(1250,p 0x9a679a59218c6),(417,p 0x4d34cf34b24318818c2),(2500,p 0x4a52)] [])),(2,(dl 10003 [(484,p 0x4d34d33cd1483122082),(323,p 0x4d34d34cf1883162882),(806,p 0x4d34cf34b10830e1882),(161,p 0x264a1034d10840e1882),(161,p 0x4d33cd34b10830e1882)] [])),(3,(dl 10000 [(1250,p 0x4d34d33c62905922082),(1250,p 0x4d33cd2c529038a1082)] [])),(4,(dl 10005 [(667,p 0x4d34d324c51e6962882),(667,p 0x4d34cd18c51638e1882),(667,p 0x4d344d18c51638e1082)] [])),(5,(dl 10003 [(1429,p 0x4d34c939879a5922082),(714,p 0x264a1018a50a1082)] [])),(6,(dl 9996 [(446,p 0x4d325072679a5922082),(893,p 0x4d325071e69648e1882),(89,p 0x26890838b10840a1082),(89,p 0x4d325071e69638a1082),(357,p 0x4d32507269a25962882)] [])),(7,(.branch false (dl 10005 [(312,p 0x4c94a09a679a5922082),(313,p 0x4c94a09a699e6962882),(1250,p 0x4c94a079a59238a1082),(313,p 0x4c94a09a689a5922082),(312,p 0x4c94a099a69648e1882)] []) [(1,(dl 10005 [(312,p 0x264a504d33cd2c418820c2),(313,p 0x264a504d34cf34518828c2),(1250,p 0x4c94a079a59218c6),(313,p 0x264a504d344d2c418820c2),(312,p 0x264a504cd34b24318818c2)] [])),(2,(dl 10005 [(312,p 0x264a504d33cd1483122082),(313,p 0x264a504d34cf1883162882),(1250,p 0x992940f34b10840a1082),(313,p 0x264a504d344d1483122082),(312,p 0x264a504cd34b10830e1882)] [])),(3,(dl 10005 [(312,p 0x264a504d33c62905922082),(313,p 0x264a504d34c72906962882),(1250,p 0x992940f34529438a1082),(313,p 0x264a504d34462905922082),(312,p 0x264a504cd34529048e1882)] [])),(4,(dl 10005 [(312,p 0x264a504d31cc51a5922082),(313,p 0x264a504d324c51e6962882),(1250,p 0x992940f18c61238a1082),(313,p 0x264a504d320c51a5922082),(312,p 0x264a504cd18c51648e1882)] [])),(5,(dl 10005 [(312,p 0x264a504c939879a5922082),(313,p 0x264a504c939899e6962882),(1250,p 0x992940739c59238a1082),(313,p 0x264a504c939889a5922082),(312,p 0x992940939c69648e1882)] [])),(6,(dl 10005 [(312,p 0x264a5025272679a5922082),(313,p 0x264a5025272699e6962882),(1250,p 0x1325281a59238a1082),(313,p 0x264a5025272689a5922082),(312,p 0x264a5025271a69648e1882)] [])),(8,(.branch false (dl 10005 [(312,a1),(313,a2),(1250,a3),(313,p 0x9a689a5922082),(312,p 0x99a69648e1882)] []) [(1,.conflictDup 0 2 7 9),(2,(dl 10000 [(250,p 0x4d33cd1483122082),(250,p 0x4d34cf1883162882),(250,p 0x4d344d1483122082),(1250,a4)] [])),(3,(dl 9996 [(1078,a5),(196,p 0x4d34c72906962882),(98,p 0x4cd34529048e1882),(98,p 0x44d2c529038a1082),(686,a6)] [])),(4,(.advance 7 9 (.branch false (dl 9996 [(714,a7),(714,p 0x44d18c51638a1082),(714,p 0x4d324c51a6962882)] []) [(1,(dl 10000 [(2000,a8),(2000,p 0x44d18c51618c6),(2000,a9)] [])),(2,b0),(3,b1),(5,b2),(6,(dl 9996 [(714,a17),(714,a18),(714,p 0x1324c51a6962882)] []))]))),(5,(dl 10000 [(625,a19),(625,p 0x739c59238a1082),(625,a20),(625,a21)] [])),(6,(dl 10005 [(312,a22),(313,a23),(1250,a24),(313,p 0x2689a5922082),(312,p 0x1a69648e1882)] []))]))])),(8,t12)])
private theorem t13_ok : checkTreeNode 10 55 2 [1,0,0,0,0,0,0,0,0] [] subLbs_10 t13 = true := by
  dsimp only [t13, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t12_ok]; decide

private def t14 : CertTree := (.branch true (dl 10007 [(417,p 0x134d34cf34b249),(417,p 0x134d34d33cd2cb),(1250,p 0x134cf34b247145),(2500,a0),(417,p 0x134d33cd2c91c7)] []) [(0,t13),(1,(dl 10007 [(417,p 0x9a69a679a5883109),(417,p 0x9a69a699e68a310b),(1250,p 0x2699e6964863185),(2500,a0),(417,p 0x9a699e6964863107)] [])),(2,(dl 10007 [(417,p 0x9a69a679a2906249),(417,p 0x9a69a699e31062cb),(1250,p 0x2699e6962108145),(2500,a0),(417,p 0x9a699e69621061c7)] [])),(3,(dl 10007 [(417,p 0x9a69a678c520b249),(417,p 0x9a69a698e520d2cb),(1250,p 0x2699e68a5287145),(2500,a0),(417,p 0x9a699e68a52091c7)] [])),(4,(dl 10007 [(417,p 0x9a69a6398a34b249),(417,p 0x9a69a6498a3cd2cb),(1250,p 0x2699e318c247145),(2500,a0),(417,p 0x9a699e318a2c91c7)] []))])
private theorem t14_ok : checkTreeNode 10 55 1 [0,0,0,0,0,0,0,0,0] [] subLbs_10 t14 = true := by
  dsimp only [t14, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t13_ok]; decide

private def root_10 : CertTree := t14
private theorem root_10_ok : checkTree 10 55 subLbs_10 root_10 = true := by
  unfold checkTree root_10; have hr := t14_ok; simpa [fgInit] using hr

/-- Certified shifted-rank polymatroid lower bound `G(10) >= 55` (`458` tree nodes). -/
theorem gap_lower_10 : GolombGapLowerBound 10 55 :=
  golombGapLowerBound_of_checkTree subLbs_10_valid root_10_ok

/-- Official `LeapsInBounds.Golomb.LowerBound 10 55` theorem. -/
theorem lower_10 : LowerBound 10 55 :=
  lowerBound_of_golombGapLowerBound (by decide) gap_lower_10

end LeapsInBounds.Proofs.GolombShiftedPolymatroid.Golomb_n10
