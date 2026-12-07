import LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
import LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace LeapsInBounds.Proofs.GolombShiftedPolymatroid.Golomb_n11
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

private def subLbs_11 : List (Nat × Nat) := []
private theorem subLbs_11_valid : SubLbsValid subLbs_11 := by
  intro s _ g _; exact Nat.zero_le _

abbrev p := decPacked 64 0
abbrev dl := CertTree.dual
private def a0 := p 0x14a503
private def a1 := p 0x1529291e6962108145
private def a2 := p 0xa94948f34b10840a1082
private def a3 := p 0xa94a48f34b10840a1082
private def a4 := p 0xf34b10840a1082
private def a5 := p 0x155513cd1483122082
private def a6 := p 0x1555544f1883162882
private def a7 := p 0x155513c62905922082
private def a8 := p 0x153cf18c51638e1882
private def a9 := p 0x1554f1cc51a5922082
private def a10 := p 0x1084
private def a11 := p 0x1555524c51e6962882
private def a12 := p 0x153c739869638e1882
private def a13 := p 0x1554a39889e6962882
private def a14 := p 0x1554a39879e6922082
private def a15 := p 0x153c739869648e1882
private def a16 := p 0x1529072279a5922082
private def a17 := p 0x1529072a89e6962882
private def a18 := p 0x34b10840a1082
private def a19 := p 0x34529438a1082
private def a20 := p 0x29291e6962108
private def a21 := p 0x155513c63142908
private def a22 := p 0x155554c831478c41852082902
private def a23 := p 0x155554c8314398834518828c2
private def a24 := p 0xaaa78e730b1c318818c2
private def a25 := p 0x2a78e730b1c318818c2
private def a26 := p 0x739c2108
private def a27 := p 0xa94940a49c890628f2c518828c2
private def a28 := p 0x318c
private def a29 := p 0x2a520e290610828f34518828c2
private def a30 := p 0x1529282278c628b1c318818c2
private def a31 := p 0x1529282a990628f34518828c2
private def a32 := p 0x1494863182108
private def a33 := p 0x2278c628b1c318818c2
private def a34 := p 0x63182108
private def a35 := p 0x54f3c63142908
private def a36 := p 0x3c63182108
private def a37 := p 0x8420318c
private def a38 := p 0x89e318c
private def a39 := p 0x54841c78e628b24318818c2
private def a40 := p 0xa90838b24318818c2
private def a41 := p 0x1554f1ce61a2908
private def a42 := p 0x1555320e61e68841842082102
private def a43 := p 0x52521ce7162108
private def a44 := p 0x1555320e61e314824418820c2
private def a45 := p 0x548420294a
private def a46 := p 0xa94941320e61e314824418820c2
private def a47 := p 0x8420294a
private def a48 := p 0x2aa94730839439c834518828c2
private def a49 := p 0x2aa94730839439c834618830c2
private def a50 := p 0x2a4a0e21061e314824418820c2
private def a51 := p 0x1320e61e314824418820c2
private def a52 := p 0x294a
private def a53 := p 0x1554a41c520c44f34518828c2
private def a54 := p 0x1554941c420c3cd24418820c2
private def a55 := p 0x2a42103491c318818c2
private def a56 := p 0x94a4294a
private def a57 := p 0x2239cc34b1c318818c2
private def a58 := p 0xa9e39cc34b1c318818c2
private def a59 := p 0xaaa51cc44f34518828c2
private def a60 := p 0x44739c294a
private def a61 := p 0x2239ce
private def a62 := p 0x162108
private def a63 := p 0x21081a48e18c4
private def a64 := p 0x54a41c420c3cd24418820c2
private def a65 := p 0x54a41c420c24418820c2
private def a66 := p 0x2108
private def a67 := p 0x29291a294a
private def a68 := p 0x54a41c88e628d2c418820c2
private def a69 := p 0x2a520e44731468a41842082102
private def a70 := p 0x2a520e44731431882c418820c2
private def a71 := p 0x88e628d2c418820c2
private def a72 := p 0x1a294a
private def a73 := p 0x42102c91c318818c2
private def a74 := p 0x29290a1082
private def a75 := p 0x1554f1ce61638e1882
private def a76 := p 0x2aaaa51cc20e51e6962882
private def a77 := p 0xa1082
private def a78 := p 0xf18c60a1082
private def a79 := p 0xaaa78e62863105922082
private def a80 := p 0xaaaa9062873106962882
private def a81 := p 0x54f1ce61638e1882
private def a82 := p 0xaaa51cc20e51e6962882
private def a83 := p 0x38a1082
private def a84 := p 0x55524c51e6962882
private def a85 := p 0xaaa51cc44f1883162882
private def a86 := p 0xa9e39cc34b10830e1882
private def a87 := p 0xaaa51cc3cf1883122082
private def a88 := p 0x2278e730d10840e1882
private def a89 := p 0xaaa51cc3c72906922082
private def a90 := p 0xa94838a41879e6922082
private def a91 := p 0x3c739869638e1882
private def a92 := p 0x3c739869648e1882
private def a93 := p 0x54a39879e6922082
private def a94 := p 0xe738b10840a1082
private def a95 := p 0x1e318c
private def a96 := p 0x2a520e3c731431882c418820c2
private def a97 := p 0x2a520e3c73143188
private def a98 := p 0x2a520e2c418820c2
private def a99 := p 0x1218c6
private def a100 := p 0x54a41c78e628d2c418820c2
private def a101 := p 0x2a520e3c731431882c318818c2
private def a102 := p 0x631838a1082
private def a103 := p 0x631818c6
private def b0 := dl 10000 [(667,p 0x2a79e69638e1882),(667,p 0x2aaa279a5922082),(333,p 0x2aaaa89e6962882),(333,a4)] []
private def b1 := dl 10000 [(667,p 0x79e69638e1882),(667,p 0xaa279a5922082),(333,p 0xaaa89e6962882),(333,a4)] []
private def b2 := dl 9997 [(769,p 0x2aaa278c628b1c318818c2),(769,p 0x2aaaa990628f34518828c2)] []
private def b3 := dl 10008 [(556,a24),(556,p 0x1555528e612728f34618830c2),(556,p 0x155511ce60e728d1c318818c2)] []
private def b4 := dl 10008 [(556,p 0x2aa9e39cc1c318818c2),(556,p 0xaaaa94730939439c834618830c2),(556,p 0x55544739839ca1c318818c2)] []
private def b5 := dl 10008 [(556,p 0xa94840b1c318818c2),(556,p 0xaaa520e290612828f34618830c2),(556,p 0x2aa90838d1c318818c2)] []
private def b6 := dl 10008 [(556,p 0x54a4a078e730b1c318818c2),(556,p 0xa94941528e612728f34618830c2),(556,p 0xa9494111ce60e728d1c318818c2)] []
private def b7 := dl 10008 [(556,a25),(556,p 0x55528e612728f34618830c2),(556,p 0x5511ce60e728d1c318818c2)] []
private def b8 := dl 10008 [(556,p 0xa9e39cc1c318818c2),(556,p 0x2aa94730939439c834618830c2),(556,p 0x1544739839ca1c318818c2)] []
private def b9 := dl 10008 [(556,p 0x14840b1c318818c2),(556,p 0x2a520e290612828f34618830c2),(556,p 0xa90838d1c318818c2)] []
private def b10 := dl 9999 [(3333,p 0x78e730b1c318818c2),(3333,a26)] []
private def b11 := dl 9996 [(833,p 0x54841c78e628b1c318818c2),(833,p 0x54a41c890628f2c518828c2)] []
private def b12 := dl 10000 [(10000,p 0x1084063182108)] []
private def b13 := dl 9997 [(769,p 0xaa278c628b1c318818c2),(769,p 0xaaa990628f34518828c2)] []
private def b14 := dl 10000 [(10000,p 0x111ce71218c6)] []
private def b15 := dl 10000 [(10000,p 0x44739c18c6)] []
private def b16 := dl 10000 [(10000,p 0x842018c6)] []
private def b17 := dl 10000 [(10000,p 0x739c18c6)] []
private def b18 := dl 10000 [(10000,p 0x21081218c6)] []
private def b19 := dl 10000 [(10000,p 0x84202108)] []
private def b20 := dl 1 [] []
private def b21 := dl 9999 [(1111,p 0xa948389418420a2c518828c2)] []
private def b22 := dl 9999 [(3333,p 0x78c628b1c318818c2)] []
private def b23 := dl 9994 [(526,p 0x2aa9e39cc34b1c318818c2),(526,p 0x2aaaa51cc44f34518828c2),(526,p 0x2aaa641cc3cd24418820c2)] []
private def b24 := dl 9995 [(217,p 0x55528e622394834518828c2),(870,p 0x55320e61e314824418820c2),(435,a47),(217,p 0x55528e622394834618830c2)] []
private def b25 := dl 9995 [(217,p 0x2aa9473111ca40c51852882942),(870,p 0x55320e61e3148),(435,a47),(217,p 0x2aa9473111ca40c51862883142)] []
private def b26 := dl 9995 [(217,p 0x2a520e290622394834518828c2),(870,a50),(435,a47),(217,p 0x2a520e290622394834618830c2)] []
private def b27 := dl 9999 [(3333,a57)] []
private def b28 := dl 9994 [(526,a58),(526,a59),(526,p 0xaa641cc3cd24418820c2)] []
private def b29 := dl 9999 [(1111,p 0x54f1ce61a2908),(1111,p 0x55320e61e68841842082102),(1111,p 0x1ce7162108)] []
private def b30 := dl 10002 [(1667,p 0x1e314824418820c2)] []
private def b31 := dl 10002 [(1667,a51)] []
private def b32 := dl 10003 [(1429,p 0xa9483913cd2c418820c2),(1429,a72)] []
private def b33 := dl 10003 [(1429,p 0x54a41c89e68a41842082102),(1429,a72)] []
private def b34 := dl 10003 [(1429,p 0x54a41c89e31482c418820c2),(1429,a72)] []
private def b35 := dl 10003 [(1429,a68)] []
private def b36 := dl 10003 [(1429,a69)] []
private def b37 := dl 10003 [(1429,a70)] []
private def b38 := dl 10003 [(1429,p 0x15290710830d2c418820c2)] []
private def b39 := dl 10003 [(1429,a71)] []
private def b40 := dl 10003 [(1429,p 0x113cd2c418820c2),(1429,a72)] []
private def b41 := dl 10000 [(10000,p 0x44739c2108)] []
private def b42 := dl 9999 [(3333,p 0x52101c318818c2)] []
private def b43 := dl 10000 [(10000,p 0x10840529418c6)] []
private def b44 := dl 10003 [(1429,a65)] []
private def b45 := dl 10005 [(667,a25),(667,p 0x55528e614728f34618830c2)] []
private def b46 := dl 9999 [(3333,p 0x153c73982908),(3333,a26)] []

private def t0 : CertTree := (.advance 8 10 (.branch false b14 [(2,.conflictDup 1 3 4 6),(3,(.branch false b15 [(2,.conflictDup 0 3 3 5),(6,(.branch false b16 [(2,.conflictDup 1 3 3 5),(7,.conflictDup 3 6 6 8)])),(7,(.branch false b17 [(2,.conflictDup 1 3 3 5),(6,.conflictDup 3 6 6 8)]))])),(6,(.branch false b18 [(2,b19),(3,(.branch false b16 [(2,.conflictDup 0 3 3 5),(7,(.advance 4 6 (.branch false b20 [(2,.conflictDup 1 5 3 7)])))])),(7,.conflictDup 5 7 7 9)])),(7,b10)]))
private theorem t0_ok : checkTreeNode 11 68 8 [1,3,0,0,5,7,0,0,6,2] [] subLbs_11 t0 = true := by
  decide

private def t1 : CertTree := (.branch false b13 [(2,(dl 10000 [(1000,a35),(1000,p 0x55544731468a41842082102),(1000,a36)] [])),(3,(dl 9999 [(1111,a37),(1111,a38),(1111,p 0x55544731439882c518828c2)] [])),(5,t0),(6,(.advance 8 10 (.branch false (dl 9997 [(769,a39),(769,p 0x54a41c990628f2c518828c2)] []) [(2,b12),(3,(.branch false (dl 9999 [(1111,p 0x2a520e4c831439882c518828c2)] []) [(2,.conflictDup 0 3 3 5),(5,(.branch false b21 [(2,.conflictDup 1 3 3 5),(7,.conflictDup 3 6 6 9)])),(7,(.branch false (dl 9999 [(1111,p 0x4c831439882c518828c2)] []) [(2,.conflictDup 1 3 3 5),(5,.conflictDup 4 7 6 9)]))])),(5,(.branch false (dl 9997 [(769,a40),(769,p 0x2a520e250610828f2c518828c2)] []) [(2,.conflictDup 0 3 4 6),(3,(.branch false b21 [(2,.conflictDup 0 3 3 5),(7,.conflictDup 3 6 6 9)])),(7,.conflictDup 5 7 7 9)])),(7,b22)]))),(7,(dl 9999 [(3333,a33)] []))])
private theorem t1_ok : checkTreeNode 11 68 7 [1,3,0,0,5,0,0,0,6,2] [] subLbs_11 t1 = true := by
  dsimp only [t1, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t0_ok]; decide

private def t2 : CertTree := (.branch false b2 [(2,(dl 10005 [(435,a21),(435,a22),(435,p 0x1554f3c63142908),(435,p 0x1555544731468a41842082102),(435,p 0x52523c63182108)] [])),(3,(dl 9996 [(588,a23),(588,p 0x1555544731431882c418820c2),(588,p 0x548420318c)] [])),(5,(.branch false b3 [(2,.conflictDup 0 3 4 6),(3,b4),(6,b5),(7,b6),(8,(.branch false b7 [(2,.conflictDup 1 3 4 6),(3,b8),(6,b9),(7,b10)]))])),(6,(.branch false (dl 9996 [(833,p 0x1554841c78e628b1c318818c2),(833,p 0x1554a41c890628f2c518828c2)] []) [(2,(dl 9996 [(833,p 0xaaa420e3c73142908),(833,p 0xaaa520e44831478a41852082902)] [])),(3,(dl 9996 [(833,p 0x55521071e398a1c318818c2),(833,p 0xaaa520e44831439882c518828c2)] [])),(5,(dl 9996 [(833,p 0x2aa90838b1c318818c2),(833,p 0xaaa520e210610828f2c518828c2)] [])),(7,(dl 9996 [(833,p 0x54a4a078e628b1c318818c2),(833,a27)] [])),(8,(.branch false b11 [(2,b12),(3,(dl 9999 [(1111,p 0x2a520e44831439882c518828c2),(1111,a28)] [])),(5,(dl 9997 [(769,a29),(769,p 0x990838b1c318818c2)] [])),(7,(dl 9996 [(833,p 0x78e628b1c318818c2),(833,p 0x890628f2c518828c2)] []))]))])),(7,(.branch false (dl 10004 [(1163,a30),(233,a31),(465,a32),(465,p 0x1529282a890628f2c518828c2)] []) [(2,(dl 10004 [(1163,p 0xa9494113c63142908),(233,p 0xa9494154c831478c41852082902),(465,a32),(465,p 0xa94941544831478a41852082902)] [])),(3,(dl 9999 [(1111,p 0xa4a4318c),(1111,p 0xa94941544831439882c518828c2)] [])),(5,(dl 10003 [(1111,p 0x54a4a088e730b1c318818c2),(667,p 0xa94941524e610728f34518828c2),(444,p 0xa4a42108)] [])),(6,(dl 10004 [(1163,p 0x54a4a078c628b1c318818c2),(233,p 0xa94940a49c990628f34518828c2),(465,a32),(465,a27)] [])),(8,(dl 9999997 [(1162791,a33),(232558,p 0x2a990628f34518828c2),(465116,a34),(465116,p 0x2a890628f2c518828c2)] []))])),(8,t1)])
private theorem t2_ok : checkTreeNode 11 68 6 [1,3,0,0,5,0,0,0,0,2] [] subLbs_11 t2 = true := by
  dsimp only [t2, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t1_ok]; decide

private def t3 : CertTree := (.advance 8 10 (.branch false (dl 10002 [(1667,a60),(1667,p 0x55120e61e314824418820c2)] []) [(2,(dl 10002 [(1667,a60),(1667,p 0x55120e61e3148)] [])),(4,(.branch false (dl 10002 [(1667,a61),(1667,p 0x1544839839ca24418820c2)] []) [(2,.conflictDup 0 4 3 6),(6,(.branch false (dl 10002 [(1667,p 0x54841c420c24418820c2)] []) [(2,.conflictDup 1 4 3 6),(7,.conflictDup 3 6 6 8)])),(7,.conflictDup 3 5 7 9)])),(6,(.branch false (dl 10002 [(1667,a50)] []) [(2,.conflictDup 0 3 5 7),(4,(.branch false (dl 10002 [(1667,p 0x54941c420c24418820c2)] []) [(2,.conflictDup 0 4 3 6),(7,.conflictDup 3 7 5 9)])),(7,b30)])),(7,(.branch false b31 [(2,.conflictDup 2 4 7 10),(4,.conflictDup 4 6 7 9),(6,.conflictDup 5 7 7 9)]))]))
private theorem t3_ok : checkTreeNode 11 68 8 [1,3,0,7,0,5,0,0,6,2] [] subLbs_11 t3 = true := by
  decide

private def t4 : CertTree := (.branch false b28 [(2,b29),(3,t3),(4,(.advance 8 10 (.branch false b14 [(2,.conflictDup 1 3 4 6),(3,(.branch false b15 [(2,(dl 10000 [(10000,a61)] [])),(6,(.branch false b16 [(2,.conflictDup 0 5 3 7),(7,.conflictDup 3 6 6 8)])),(7,.conflictDup 3 5 7 9)])),(6,(.branch false b18 [(2,.conflictDup 0 3 5 7),(3,(.branch false b16 [(2,.conflictDup 1 5 3 7),(7,.conflictDup 3 7 5 9)])),(7,(dl 9999 [(3333,p 0xb1c318818c2)] []))])),(7,b10)]))),(6,(.advance 8 10 (.branch false (dl 10000 [(1250,a62),(1250,a63),(1250,a64)] []) [(2,.conflictDup 1 3 5 7),(3,(dl 9999 [(1333,p 0x2a520e21061e314824418820c2),(667,p 0x8420314a1c318818c2)] [])),(4,(.branch false (dl 10000 [(1250,p 0x842048e18c4),(1250,p 0x15290710830d24418820c2)] []) [(2,.conflictDup 0 3 4 6),(3,(.branch false (dl 10000 [(1250,p 0x21080e18c4),(1250,a65)] []) [(2,.conflictDup 1 4 3 6),(7,.conflictDup 3 7 5 10)])),(7,(dl 10000 [(1250,p 0x48e18c4),(1250,p 0xd24418820c2)] []))])),(7,(dl 10000 [(1250,a62),(1250,p 0x1a48e18c4),(1250,p 0x3cd24418820c2)] []))]))),(7,(dl 9999 [(3333,a57),(3333,a66)] []))])
private theorem t4_ok : checkTreeNode 11 68 7 [1,3,0,0,0,5,0,0,6,2] [] subLbs_11 t4 = true := by
  dsimp only [t4, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t3_ok]; decide

private def t5 : CertTree := (.branch false b23 [(2,(dl 10002 [(476,a41),(1429,a42),(476,a43)] [])),(3,(.branch false (dl 9995 [(217,p 0x1555528e622394834518828c2),(870,a44),(435,a45),(217,p 0x1555528e622394834618830c2)] []) [(2,(dl 9995 [(217,p 0xaaaa9473111ca40c51852882942),(870,p 0x1555320e61e3148),(435,a45),(217,p 0xaaaa9473111ca40c51862883142)] [])),(4,(dl 9995 [(217,p 0xaaaa94730839439c834518828c2),(870,p 0x5554c839839ca24418820c2),(435,p 0x2a4210),(217,p 0xaaaa94730839439c834618830c2)] [])),(6,(dl 9995 [(217,p 0xaaa520e290622394834518828c2),(870,p 0xaaa4a0e21061e314824418820c2),(435,a45),(217,p 0xaaa520e290622394834618830c2)] [])),(7,(dl 9994 [(217,p 0xa94941528e622394834518828c2),(870,a46),(435,p 0xa4a4294a),(217,p 0xa94941528e622394834618830c2)] [])),(8,(.branch false b24 [(2,b25),(4,(dl 10010 [(455,a48),(909,p 0x4210),(455,a49)] [])),(6,b26),(7,(dl 9994 [(217,p 0x1528e622394834518828c2),(870,a51),(435,a52),(217,p 0x1528e622394834618830c2)] []))]))])),(4,(.branch false b3 [(2,.conflictDup 0 3 4 6),(3,b4),(6,b5),(7,b6),(8,(.branch false b7 [(2,.conflictDup 1 3 4 6),(3,b8),(6,b9),(7,b10)]))])),(6,(dl 10003 [(625,a53),(313,a54),(156,p 0x1554a41c520c44d24418820c2),(313,a55)] [])),(7,(.branch false (dl 9999 [(1111,p 0x1529282641cc3cd24418820c2),(1111,p 0x1529282239cc34d1c318818c2)] []) [(2,(dl 10003 [(1429,p 0xa94941320e61e68841842082102),(1429,a43)] [])),(3,(dl 10002 [(1667,a46),(1667,a56)] [])),(4,(dl 10000 [(1000,p 0x54a4a088e730d1c318818c2),(500,p 0xa94941528e610728f34518828c2),(500,p 0x54a4a088e730b24318818c2)] [])),(6,(dl 9999 [(1111,p 0x54a4a04a4e3cd24418820c2),(1111,p 0x2a525034d1c318818c2)] [])),(8,b27)])),(8,t4)])
private theorem t5_ok : checkTreeNode 11 68 6 [1,3,0,0,0,5,0,0,0,2] [] subLbs_11 t5 = true := by
  dsimp only [t5, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t4_ok]; decide

private def t6 : CertTree := (.branch false (dl 10000 [(10000,p 0x421018c61218c6)] []) [(2,b12),(3,(.branch false (dl 10000 [(10000,p 0x10840631818c6)] []) [(2,(dl 10003 [(1429,p 0x2a520e4473143188)] [])),(5,(.branch false b16 [(2,.conflictDup 0 3 3 5),(7,.conflictDup 4 7 6 9)])),(7,.conflictDup 3 5 7 9)])),(5,(.branch false b18 [(2,(.branch false b19 [(3,.conflictDup 3 5 5 7),(7,(dl 10000 [(5000,p 0x2908)] []))])),(3,(.branch false b16 [(2,.conflictDup 0 4 3 6),(7,.conflictDup 3 7 5 9)])),(7,.conflictDup 4 7 6 9)])),(7,b22)])
private theorem t6_ok : checkTreeNode 11 68 9 [1,3,0,0,6,0,8,0,5,2] [] subLbs_11 t6 = true := by
  decide

private def t7 : CertTree := (.branch false (dl 10000 [(10000,p 0x44f18c61218c6)] []) [(2,(dl 10000 [(10000,p 0x113c63182108)] [])),(3,(.branch false (dl 10000 [(10000,p 0x113c631818c6)] []) [(2,(dl 10000 [(10000,a38)] [])),(5,(.branch false b15 [(2,.conflictDup 0 3 3 5),(6,(.branch false b16 [(2,.conflictDup 1 3 3 5),(7,(.branch false b20 [(2,.conflictDup 1 4 3 6)]))])),(7,.conflictDup 4 6 7 9)])),(6,(dl 9999 [(1111,p 0x2a520e44731431882c518828c2),(2222,a37)] [])),(7,.conflictDup 3 5 7 9)])),(5,(.branch false b14 [(2,b41),(3,(.branch false b15 [(2,.conflictDup 0 4 3 6),(6,(.branch false b42 [(2,.conflictDup 0 3 3 5),(7,.conflictDup 5 7 7 10)])),(7,.conflictDup 3 5 7 9)])),(6,(.branch false b18 [(2,.conflictDup 0 3 4 6),(3,(.branch false b42 [(2,.conflictDup 1 4 3 6),(7,.conflictDup 3 7 5 9)])),(7,.conflictDup 5 7 7 10)])),(7,.conflictDup 4 6 7 9)])),(6,t6),(7,(dl 9999 [(3333,a36),(3333,p 0x2268c628b1c318818c2)] []))])
private theorem t7_ok : checkTreeNode 11 68 8 [1,3,0,0,6,0,0,0,5,2] [] subLbs_11 t7 = true := by
  dsimp only [t7, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t6_ok]; decide

private def t8 : CertTree := (.advance 8 10 t7)
private theorem t8_ok : checkTreeNode 11 68 7 [1,3,0,0,6,0,0,0,5,2] [] subLbs_11 t8 = true := by
  dsimp only [t8, checkTreeNode]; rw [t7_ok]; decide

private def t9 : CertTree := (.branch false (dl 10000 [(10000,p 0x88e738529418c6)] []) [(2,(dl 10000 [(10000,a60)] [])),(4,(.branch false b15 [(2,(dl 9999 [(3333,p 0xa9e39cc)] [])),(6,(.branch false b16 [(2,.conflictDup 0 4 3 6),(7,.conflictDup 5 7 7 9)])),(7,.conflictDup 4 6 7 9)])),(6,(.branch false b43 [(2,(dl 10000 [(2500,p 0x1521071a2948)] [])),(4,(.branch false b16 [(2,.conflictDup 0 5 3 7),(7,.conflictDup 3 7 5 10)])),(7,.conflictDup 5 7 7 9)])),(7,(dl 10000 [(2500,p 0x739c294a),(2500,p 0x111ce61a294824318818c2)] []))])
private theorem t9_ok : checkTreeNode 11 68 9 [1,3,0,8,0,6,0,0,5,2] [] subLbs_11 t9 = true := by
  decide

private def t10 : CertTree := (.branch false (dl 10000 [(10000,p 0x44739c59218c6)] []) [(2,(dl 10000 [(10000,p 0x111ce7162108)] [])),(3,t9),(4,(.branch false b14 [(2,b41),(3,(.branch false b15 [(2,.conflictDup 0 4 3 6),(6,(.branch false b42 [(2,.conflictDup 1 4 3 6),(7,.conflictDup 5 7 7 9)])),(7,.conflictDup 3 5 7 10)])),(6,(.branch false b18 [(2,.conflictDup 0 3 4 6),(3,(.branch false b42 [(2,.conflictDup 1 4 3 6),(7,.conflictDup 3 7 5 10)])),(7,.conflictDup 5 7 7 9)])),(7,.conflictDup 4 6 7 9)])),(6,(.branch false (dl 10000 [(10000,p 0x842059218c6)] []) [(2,(dl 10000 [(10000,p 0x2108162108)] [])),(3,(.branch false b43 [(2,.conflictDup 0 3 5 7),(4,(.branch false b44 [(2,.conflictDup 1 5 3 7),(7,.conflictDup 3 6 5 8)])),(7,(dl 10003 [(1429,p 0x1e31482c418820c2)] []))])),(4,(.branch false b18 [(2,.conflictDup 0 3 5 7),(3,(.branch false b16 [(2,.conflictDup 0 4 3 6),(7,.conflictDup 3 6 5 8)])),(7,.conflictDup 4 7 6 9)])),(7,.conflictDup 5 7 7 9)])),(7,b27)])
private theorem t10_ok : checkTreeNode 11 68 8 [1,3,0,0,0,6,0,0,5,2] [] subLbs_11 t10 = true := by
  dsimp only [t10, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t9_ok]; decide

private def t11 : CertTree := (.advance 8 10 t10)
private theorem t11_ok : checkTreeNode 11 68 7 [1,3,0,0,0,6,0,0,5,2] [] subLbs_11 t11 = true := by
  dsimp only [t11, checkTreeNode]; rw [t10_ok]; decide

private def t12 : CertTree := (.branch false (dl 10000 [(10000,p 0x2279a59218c6)] []) [(2,(dl 10000 [(10000,p 0x89e6962108)] [])),(3,(dl 10002 [(1667,p 0x79a294a),(3333,p 0x2279a294a),(1667,p 0xaa279a294824418820c2)] [])),(4,t8),(5,t11),(6,(.advance 8 10 (.branch false b32 [(2,b33),(3,b34),(4,(.branch false b35 [(2,b36),(3,b37),(5,(.branch false b38 [(2,(.branch false (dl 10003 [(1429,p 0xa94838841868a41842082102)] []) [(3,(.branch false b20 [(7,.conflictDup 0 6 4 10)])),(7,.conflictDup 4 6 6 8)])),(3,(.branch false b44 [(2,.conflictDup 0 5 3 7),(7,.conflictDup 3 7 5 10)])),(7,.conflictDup 4 7 6 10)])),(7,b39)])),(5,(dl 9999 [(1333,a62),(667,a73),(1333,a64)] [])),(7,b40)]))),(7,(dl 10000 [(10000,p 0x79a59218c6)] []))])
private theorem t12_ok : checkTreeNode 11 68 6 [1,3,0,0,0,0,0,0,5,2] [] subLbs_11 t12 = true := by
  dsimp only [t12, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t8_ok, t11_ok]; decide

private def t13 : CertTree := (.branch false (dl 10000 [(667,p 0x5553cf34b1c318818c2),(667,p 0x5555513cd2c418820c2),(333,p 0x55555544f34518828c2),(333,a20)] []) [(2,(dl 10000 [(667,p 0x2aa9e79a2908),(667,p 0x2aaaa89e68a41842082102),(333,p 0x2aaaaaa278c41852082902),(333,a20)] [])),(3,(dl 9996 [(510,p 0x2aaaa89e31482c418820c2),(306,p 0x2aaaaaa2394834518828c2),(408,p 0x2aaa279a314824418820c2),(102,p 0x2aaaa89e39482c518828c2),(1020,p 0xaa279a294a),(204,p 0x94a4318c)] [])),(4,t2),(5,t5),(6,(.branch false (dl 9995 [(952,p 0x2aa9483913cd2c418820c2),(159,p 0xa90840f3491c318818c2),(635,a67),(159,a56),(317,p 0x2aa94839544f2c518828c2)] []) [(2,(dl 9995 [(952,p 0x1554a41c89e68a41842082102),(159,p 0x54842079a2108),(635,a67),(159,a56),(317,p 0x1554a41caa278a41852082902)] [])),(3,(dl 9995 [(952,p 0x1554a41c89e31482c418820c2),(159,p 0x1521081e314a1c318818c2),(635,a67),(159,a56),(317,p 0x1554a41caa239482c518828c2)] [])),(4,(.branch false (dl 9994 [(571,p 0x1554a41c88e628d2c418820c2),(286,p 0x54842078c62891c318818c2),(571,p 0x1554a41ca90628f2c518828c2)] []) [(2,(dl 9994 [(571,p 0xaaa520e44731468a41842082102),(286,p 0x2a42103c63142108),(571,p 0xaaa520e54831478a41852082902)] [])),(3,(dl 9994 [(571,p 0xaaa520e44731431882c418820c2),(286,p 0x1521081e318a1c318818c2),(571,p 0xaaa520e54831439882c518828c2)] [])),(5,(dl 9994 [(571,p 0x555290710830d2c418820c2),(286,p 0xa9084091c318818c2),(571,p 0xaaa520e290610828f2c518828c2)] [])),(7,(dl 9994 [(571,p 0xa94940a49c88e628d2c418820c2),(286,p 0xa4a478c62891c318818c2),(571,p 0xa94940a49ca90628f2c518828c2)] [])),(8,(.branch false (dl 9994 [(571,a68),(286,p 0x842078c62891c318818c2),(571,p 0x54a41ca90628f2c518828c2)] []) [(2,(dl 9999 [(1333,a69),(667,p 0x42103c63142108)] [])),(3,(dl 9994 [(571,a70),(286,p 0x21081e318a1c318818c2),(571,p 0x2a520e54831439882c518828c2)] [])),(5,(dl 9996 [(476,p 0x1084091c318818c2),(952,p 0x2a520e290610828f2c518828c2)] [])),(7,(dl 9994 [(571,a71),(286,p 0x78c62891c318818c2),(571,p 0xa90628f2c518828c2)] []))]))])),(5,(dl 9996 [(357,p 0x1554a41c420c3cd2c418820c2),(357,a55),(714,p 0x1554a41c520c44f2c518828c2)] [])),(7,(dl 9995 [(952,p 0x1529281493913cd2c418820c2),(159,p 0x14948f3491c318818c2),(635,a67),(159,a56),(317,p 0x15292814939544f2c518828c2)] [])),(8,(.branch false b32 [(2,b33),(3,b34),(4,(.advance 8 10 (.branch false b35 [(2,b36),(3,b37),(5,(.branch false b38 [(2,.conflictDup 0 3 5 7),(3,(.branch false (dl 10003 [(1429,p 0x54a41c420c2c418820c2)] []) [(2,.conflictDup 1 5 3 7),(7,.conflictDup 3 7 5 9)])),(7,.conflictDup 4 7 6 9)])),(7,b39)]))),(5,(dl 9999 [(1333,a52),(1333,a62),(1333,a64),(667,a73)] [])),(7,b40)]))])),(7,(dl 9999 [(682,p 0x2a52505513cd2c418820c2),(227,p 0x2a525055544f34518828c2),(682,p 0x2a525044f34b1c318818c2),(227,p 0x2a525044f34d24318818c2),(455,p 0x94a46962108)] [])),(8,t12)])
private theorem t13_ok : checkTreeNode 11 68 5 [1,3,0,0,0,0,0,0,0,2] [] subLbs_11 t13 = true := by
  dsimp only [t13, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t2_ok, t5_ok, t12_ok]; decide

private def t14 : CertTree := (.advance 0 2 t13)
private theorem t14_ok : checkTreeNode 11 68 4 [1,3,0,0,0,0,0,0,0,2] [] subLbs_11 t14 = true := by
  dsimp only [t14, checkTreeNode]; rw [t13_ok]; decide

private def t15 : CertTree := (.branch false (dl 9996 [(476,a100),(476,p 0x54a41ca92628f34518828c2),(476,a39)] []) [(2,(.branch false (dl 10000 [(1000,p 0x2a520e3c731468a41842082102),(1000,p 0xa90838f1cc5162106)] []) [(3,(dl 10002 [(1667,a97)] [])),(5,(.branch false (dl 10000 [(1000,p 0x54a41c68a41842082102),(1000,p 0x152107162106)] []) [(3,.conflictDup 1 3 3 5),(7,.conflictDup 4 7 6 9)])),(7,.conflictDup 1 3 7 10)])),(3,(.branch false (dl 9996 [(833,a96),(833,a101)] []) [(2,(dl 9996 [(833,a97),(833,a97)] [])),(5,(.branch false (dl 9996 [(833,a98),(833,p 0x2a520e2c318818c2)] []) [(2,.conflictDup 0 5 3 7),(7,.conflictDup 4 7 6 9)])),(7,.conflictDup 3 5 7 9)])),(5,(.branch false (dl 10005 [(667,p 0x2a520e290612828f34518828c2),(667,a40),(667,a99)] []) [(2,.conflictDup 0 3 5 7),(3,(.branch false (dl 9999 [(909,p 0xa94838a4184a0a34518828c2)] []) [(2,.conflictDup 1 5 3 7),(7,.conflictDup 3 7 5 9)])),(7,.conflictDup 4 7 6 9)])),(7,(dl 10000 [(2500,p 0x78e628b24318818c2)] []))])
private theorem t15_ok : checkTreeNode 11 68 9 [1,6,0,0,4,0,8,0,3,2] [] subLbs_11 t15 = true := by
  decide

private def t16 : CertTree := (.branch false (dl 10000 [(500,p 0xa9e78c628b1c318818c2),(500,p 0xaaa78e628d2c418820c2),(500,p 0xaaaa92628f34518828c2)] []) [(2,(dl 9999 [(1667,a35),(833,p 0x5553c731468a41842082102),(833,a36)] [])),(3,(.branch false (dl 10000 [(1250,p 0x5553c731431882c418820c2),(1250,a95),(1250,p 0x4cf34631418c6)] []) [(2,(dl 10000 [(1250,p 0x5553c73143188),(1250,a95),(1250,p 0x2679a318a)] [])),(5,b15),(6,(.branch false (dl 10000 [(1250,a96),(1250,p 0x4a1034631418c6)] []) [(2,(dl 10000 [(1250,a97),(1250,p 0x25081a318a)] [])),(5,(.branch false (dl 10000 [(1250,a98),(1250,p 0x942018c6)] []) [(2,.conflictDup 2 5 4 7),(7,.conflictDup 4 7 6 9)])),(7,(dl 10000 [(1250,p 0x3c731431882c418820c2),(1250,p 0x34631418c6)] []))])),(7,.conflictDup 3 5 7 9)])),(5,(.branch false b14 [(2,b46),(3,b15),(6,(.branch false b18 [(2,.conflictDup 0 3 5 7),(3,(.branch false b16 [(2,.conflictDup 1 5 3 7),(7,.conflictDup 3 7 5 9)])),(7,(dl 10000 [(10000,a99)] []))])),(7,.conflictDup 4 6 7 9)])),(6,t15),(7,(dl 10000 [(5000,p 0x1134631458e18c4)] []))])
private theorem t16_ok : checkTreeNode 11 68 8 [1,6,0,0,4,0,0,0,3,2] [] subLbs_11 t16 = true := by
  dsimp only [t16, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t15_ok]; decide

private def t17 : CertTree := (.advance 0 2 t16)
private theorem t17_ok : checkTreeNode 11 68 7 [1,6,0,0,4,0,0,0,3,2] [] subLbs_11 t17 = true := by
  dsimp only [t17, checkTreeNode]; rw [t16_ok]; decide

private def t18 : CertTree := (.branch false (dl 10000 [(500,a8),(500,a9),(500,a11)] []) [(1,t17),(2,(dl 10000 [(2500,p 0xaa278e628b14830e1882)] [])),(3,(dl 10001 [(690,a79),(431,a80),(603,a78),(345,p 0x54f34631438a1082),(172,p 0xa9e68c628631048e1082)] [])),(5,(dl 9996 [(816,a81),(204,p 0xaaa51cc24e51e6962882),(204,p 0x131ce71638a1082),(408,p 0xaaa51cc28e51e79a3082)] [])),(6,(.branch false (dl 10005 [(435,p 0xa94838f1cc51a5922082),(435,p 0xa94839524c51e6962882),(435,p 0xa94838f1cc51a58e1882),(435,a102)] []) [(1,(.advance 0 2 (.branch false (dl 10005 [(227,a100),(682,p 0x54a41c78e628d2c318818c2),(455,a103),(455,p 0x54a41ca90628f34518828c2)] []) [(2,(.branch false (dl 10002 [(1667,p 0xa94838f1cc51a2906),(1667,a34)] []) [(3,(dl 10002 [(1667,a97),(1667,a28)] [])),(5,.conflictDup 1 3 5 7),(7,.conflictDup 1 3 6 8)])),(3,(dl 10005 [(227,a96),(682,a101),(455,a103),(455,p 0x2a520e548314398834518828c2)] [])),(5,(dl 10004 [(227,p 0xa94838d2c418820c2),(682,p 0xa94838d2c318818c2),(455,p 0x18c6),(455,a29)] [])),(7,(dl 10005 [(227,p 0x78e628d2c418820c2),(682,p 0x78e628d2c318818c2),(455,a103),(455,p 0xa90628f34518828c2)] []))]))),(2,(dl 10005 [(435,p 0x54a41c78e628d1483122082),(435,p 0x54a41ca92628f1883162882),(435,p 0x54a41c78e628d14830e1882),(435,p 0x18c60a1082)] [])),(3,(dl 10005 [(435,p 0x54a41c78e62863105922082),(435,p 0x54a41ca9262873106962882),(435,p 0x54a41c78e628631058e1882),(435,a102)] [])),(5,(dl 10005 [(435,p 0x1529071a5922082),(435,p 0x54a41c520c25051e6962882),(435,p 0x1529071a58e1882),(435,a83)] [])),(7,(dl 10005 [(435,p 0xf1cc51a5922082),(435,p 0x1524c51e6962882),(435,p 0xf1cc51a58e1882),(435,a102)] []))])),(7,(dl 10000 [(800,p 0x3cf18c51638e1882),(200,a84),(600,p 0x3cd18c51638a1082),(1000,p 0x54f18c51a58e1882)] []))])
private theorem t18_ok : checkTreeNode 11 68 6 [1,0,0,0,4,0,0,0,3,2] [] subLbs_11 t18 = true := by
  dsimp only [t18, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t17_ok]; decide

private def t19 : CertTree := (.advance 8 10 t18)
private theorem t19_ok : checkTreeNode 11 68 5 [1,0,0,0,4,0,0,0,3,2] [] subLbs_11 t19 = true := by
  dsimp only [t19, checkTreeNode]; rw [t18_ok]; decide

private def t20 : CertTree := (.advance 8 10 (.branch false (dl 10000 [(400,a12),(400,a13),(400,a15),(400,a14)] []) [(1,(.advance 0 2 (.branch false (dl 10000 [(400,a58),(400,a59),(400,p 0xa9e39cc34b24318818c2),(400,p 0xaaa51cc3cf34418820c2)] []) [(2,(dl 9999 [(3333,p 0x153c73986962106)] [])),(3,(.branch false (dl 9996 [(833,p 0x54f1ce61a294824318818c2),(833,p 0x55528e61e394834418820c2)] []) [(2,(dl 9999 [(3333,p 0x54f1ce61a2948)] [])),(4,(.branch false (dl 9996 [(833,p 0xa9e39cc24318818c2),(833,p 0x2aa94730739439c834418820c2)] []) [(2,.conflictDup 0 3 3 5),(6,(.branch false (dl 10000 [(1000,p 0xa94838a418420a34518828c2)] []) [(2,.conflictDup 1 3 3 5),(7,.conflictDup 3 6 6 8)])),(7,.conflictDup 4 6 7 9)])),(6,(.branch false (dl 9999 [(1111,p 0x2a520e29061e394834418820c2),(1111,p 0x529418c6)] []) [(2,(.branch false (dl 9999 [(1111,p 0x54a41c520c3c72903146)] []) [(4,.conflictDup 1 4 4 7),(7,.conflictDup 1 4 5 8)])),(4,(.branch false (dl 9999 [(1111,p 0x54a41c520c34418820c2)] []) [(2,.conflictDup 0 3 3 5),(7,.conflictDup 4 7 6 9)])),(7,.conflictDup 5 7 7 9)])),(7,(dl 9997 [(769,p 0xf1ce61a294824318818c2),(769,p 0x1528e61e31482c418820c2),(1538,p 0xe738629418c6)] []))])),(4,(.branch false b14 [(2,b46),(3,(.branch false b15 [(2,.conflictDup 0 3 3 5),(6,(.branch false b16 [(2,.conflictDup 1 3 3 5),(7,.conflictDup 3 6 6 8)])),(7,b17)])),(6,b18),(7,.conflictDup 4 6 7 9)])),(6,(dl 10000 [(2000,p 0x59218c6),(1000,p 0x842069218c6),(1000,p 0x54a41c520c3cd2c418820c2)] [])),(7,(dl 10000 [(10000,p 0x739c59218c6)] []))]))),(2,(dl 10008 [(286,a85),(857,a86),(429,a87),(143,a88),(286,p 0x2678e730d10840e1882)] [])),(3,(dl 9996 [(833,a89),(833,p 0xa9e39cc34629048e1882)] [])),(4,(dl 10000 [(625,a81),(625,p 0xaaa51cc28e51e69a3082),(625,p 0x111ce71238a1082)] [])),(6,(dl 9999 [(1111,a90),(1111,p 0x529438a1082)] [])),(7,(dl 9996 [(476,a91),(714,a92),(714,a93),(476,a94)] []))]))
private theorem t20_ok : checkTreeNode 11 68 5 [1,0,0,0,0,4,0,0,3,2] [] subLbs_11 t20 = true := by
  decide

private def t21 : CertTree := (.branch false b0 [(1,.conflictDup 0 2 8 10),(2,(dl 10000 [(682,a5),(227,a6),(114,p 0x44f3cd10840e1882),(227,p 0x4cf3cd10840e1882),(341,p 0x153cf34b10830e1882),(341,p 0x1544f3cb14830e1882)] [])),(3,(dl 10002 [(833,a7),(417,p 0x10840d14a50a1082),(417,p 0x155553c72906962882),(417,p 0xd14a50a1082)] [])),(4,t19),(5,t20),(6,(dl 9992 [(759,a16),(316,a17),(443,a18),(506,a19),(253,p 0x1529071e79648e1882)] [])),(7,b1)])
private theorem t21_ok : checkTreeNode 11 68 4 [1,0,0,0,0,0,0,0,3,2] [] subLbs_11 t21 = true := by
  dsimp only [t21, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t19_ok, t20_ok]; decide

private def t22 : CertTree := (.branch false (dl 10004 [(377,p 0x5553c739869638e1882),(566,p 0x55554a39889e6962882),(472,a74),(189,p 0x5554c839879a4922082),(189,p 0x5553c739869648e1882),(189,p 0x55554939879a5922082)] []) [(1,(.advance 0 2 (.branch false b23 [(2,(dl 9996 [(714,a41),(357,p 0x1555528e62278c41852082902),(714,a42),(357,a43)] [])),(3,(dl 9996 [(741,a44),(185,p 0x1555120e61a314824418820c2),(370,p 0x1555528e626414834618830c2)] [])),(4,(dl 9997 [(769,a24),(769,p 0x1555528e610728f34518828c2)] [])),(6,(dl 10005 [(580,a53),(435,a54),(145,a55),(290,p 0x1554841c420c3cb24318818c2)] [])),(7,(dl 10000 [(2500,p 0x1529282241cc34d24318818c2)] [])),(8,(.branch false b28 [(2,b29),(3,(.advance 8 10 (.branch false b24 [(2,b25),(4,(dl 10010 [(455,a48),(455,a49)] [])),(6,b26),(7,(.branch false b31 [(2,.conflictDup 0 3 7 9),(4,.conflictDup 3 5 7 10),(6,b30)]))]))),(4,b45),(6,(dl 10002 [(1053,p 0x54941c420c3cd24418820c2),(789,a62),(263,p 0x54a41c520c44f24418820c2),(1053,a63)] [])),(7,(dl 9999 [(3333,a66),(3333,a57)] []))]))]))),(2,(dl 10007 [(455,p 0x2aaaa51cc44f1883162882),(739,p 0x2aa9e39cc34b10830e1882),(341,p 0x2aaaa49cc3cd1483122082),(284,p 0xaa278e730d10840e1882),(57,p 0x2aaa239cc3c910830e1882)] [])),(3,(dl 10000 [(667,p 0x2aaaa51cc4472906962882),(733,a74),(133,p 0x2aaa641cc3c62904922082),(400,p 0x2aa9e39cc34529048e1882),(133,p 0x2aaaa49cc3c62905922082)] [])),(4,(dl 10004 [(377,a75),(566,a76),(472,a74),(189,p 0x2aaa641cc1ce51a4922082),(189,p 0x1554f1ce61648e1882),(189,p 0x2aaaa49cc1ce51a5922082)] [])),(6,(dl 10004 [(377,p 0x54a42069638e1882),(566,p 0x2aa94838a41889e6962882),(472,a74),(189,p 0x2aa92838841879a4922082),(189,p 0x54a42069648e1882),(189,p 0x2aa94838941879a5922082)] [])),(7,(dl 10000 [(2500,p 0x2a525044839869a48e1882)] [])),(8,(.branch false (dl 10000 [(400,a12),(400,a13),(600,a77),(400,a15),(400,a14)] []) [(1,.conflictDup 0 2 8 10),(2,(dl 10000 [(227,a85),(909,a86),(455,a87),(227,a88),(227,p 0xa9e39cc3c910830e1882)] [])),(3,(dl 10002 [(270,p 0xaaa51cc4472906962882),(811,a77),(541,p 0xa9e39cc34529048e1882),(541,a89),(270,p 0xa9e39cc34629048e1082)] [])),(4,(dl 10000 [(400,a81),(400,a82),(600,a77),(400,p 0x54f1ce61648e1882),(400,p 0xaaa51cc1ce51e6922082)] [])),(6,(dl 10000 [(400,p 0xa42069638e1882),(400,p 0xa94838a41889e6962882),(600,a77),(400,p 0xa42069648e1882),(400,a90)] [])),(7,(dl 9996 [(571,a91),(143,p 0x54a39889e6962882),(571,a92),(571,a93),(429,a94)] []))]))])
private theorem t22_ok : checkTreeNode 11 68 4 [1,0,0,0,0,3,0,0,0,2] [] subLbs_11 t22 = true := by
  decide

private def t23 : CertTree := (.branch false (dl 10000 [(667,p 0xaaa79e69638e1882),(667,p 0xaaaaa279a5922082),(333,p 0xaaaaaa89e6962882),(333,p 0x14948f34b10840a1082)] []) [(1,t14),(2,(dl 9996 [(714,p 0x5555513cd1483122082),(238,p 0x55555544f1883162882),(238,p 0x5513cf18a50e1882),(238,p 0x55544f3cb14830e1882),(476,p 0x5553cf34b10830e1882)] [])),(3,(dl 9998 [(674,p 0x5555513c62905922082),(393,p 0x5555554472906962882),(281,p 0x52523cd14a50a1082),(225,p 0x55544f3462904922082),(449,p 0xa90840d14a50a1082)] [])),(4,(.branch false (dl 10000 [(303,p 0x5553cf18c51638e1882),(606,p 0x55555520c51e6962882),(455,a74),(303,p 0x55544f18c51638e1882),(303,p 0x55554f1cc51a5922082)] []) [(1,(.advance 0 2 (.branch false b2 [(2,(dl 9997 [(769,a21),(769,a22)] [])),(3,(dl 9997 [(769,p 0xaaa89e318a1c318818c2),(769,a23)] [])),(5,(dl 9997 [(769,p 0xaaa88e730b1c318818c2),(769,p 0x1555524e610728f34518828c2)] [])),(6,(dl 9997 [(769,p 0x1554841c78c628b1c318818c2),(769,p 0x1554a41c990628f34518828c2)] [])),(7,(dl 9997 [(769,a30),(769,a31)] [])),(8,(.branch false b13 [(2,(dl 10002 [(1034,p 0x5513c63142908),(690,p 0x5553c731468a41852082902),(1724,p 0x44f3463142108)] [])),(3,(dl 10000 [(1000,p 0x5554c8314398834518828c2)] [])),(5,b45),(6,b11),(7,(dl 9999 [(3333,a33),(3333,a66)] []))]))]))),(2,(dl 10000 [(2500,p 0x2aaa278e628b14830e1882)] [])),(3,(dl 10000 [(303,p 0x1554f3c631438e1882),(606,p 0x2aaaaa9062873106962882),(455,a74),(303,p 0x155513c631438e1882),(303,p 0x2aaaa78e62863105922082)] [])),(5,(dl 10000 [(303,a75),(606,a76),(455,a74),(303,p 0x155511ce61638e1882),(303,p 0x2aaaa39cc1ce51a5922082)] [])),(6,(dl 10003 [(645,p 0x2aa94839520c51e6962882),(806,a74),(323,p 0x2aa90838f18c51638e1882),(323,p 0x2aa9483911cc51a5922082)] [])),(7,(dl 10005 [(417,p 0x2a525055520c51e6962882),(625,p 0x2a525044f18c51638e1882),(417,p 0x2a52505511cc51a5922082),(208,p 0x2a52503cd18c51638a1082),(208,p 0x2a525044d18c51a48e1882)] [])),(8,(.branch false (dl 10000 [(500,a8),(500,a77),(500,a9),(500,a11)] []) [(1,.conflictDup 0 2 8 10),(2,(dl 10007 [(513,p 0x2a79e318a14840e1882),(513,p 0xaaa78e628d1483122082),(385,p 0xaaaa90628f1883162882),(385,p 0xaa278e628b10830e1882),(128,a78)] [])),(3,(dl 10001 [(333,p 0x54f3c631438e1882),(667,a77),(333,a79),(667,a80)] [])),(5,(dl 9998 [(769,a81),(385,a77),(769,a82)] [])),(6,(dl 10000 [(769,a77),(769,p 0xa94839520c51e6962882),(385,p 0xa94838f1cc51658e1882),(385,a83)] [])),(7,(dl 10006 [(556,a84),(1111,p 0x44d18c51638e1082),(556,p 0x44d18c51648e1882)] []))]))])),(5,t22),(6,(dl 9996 [(746,p 0x55529072279a5922082),(373,p 0x55529072a89e6962882),(224,p 0x525234b10840a1082),(149,p 0x55529072279648e1882),(149,p 0x525214a50a1082),(448,p 0x525234529438a1082)] [])),(7,(dl 9996 [(714,p 0x54a4a0aa279a5922082),(238,p 0x54a4a0aaa89e6962882),(238,p 0x1529281a69638a1082),(238,p 0x54a4a08a269a48e1882),(476,p 0x54a4a089e69638e1882)] [])),(8,t21)])
private theorem t23_ok : checkTreeNode 11 68 3 [1,0,0,0,0,0,0,0,0,2] [] subLbs_11 t23 = true := by
  dsimp only [t23, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t14_ok, t21_ok, t22_ok]; decide

private def t24 : CertTree := (.branch false (dl 10000 [(667,p 0x2aaaa79e69638e1882),(667,p 0x2aaaaaa279a5922082),(333,p 0x2aaaaaaa89e6962882),(333,a2)] []) [(1,(dl 10000 [(667,p 0x155553cf34b1c318818c2),(667,p 0x155555513cd2c418820c2),(333,p 0x1555555544f34518828c2),(333,p 0x1529291e6962108),(3000,p 0x5294)] [])),(2,(dl 10000 [(667,p 0x55554f3cd14840e1882),(667,p 0x155555513cd1483122082),(333,p 0x1555555544f1883162882),(333,a2)] [])),(3,(dl 10004 [(633,p 0x155555513c62905922082),(443,p 0x155555554472906962882),(443,p 0x2a52523cd14a50a1082),(380,p 0xaaa4a1018c60a1082),(127,p 0x155553cf3462905962882)] [])),(4,(dl 9999 [(678,p 0x155553cf18c51638e1882),(424,p 0x1555555520c51e6962882),(220,p 0x2a52521ce70a1082),(186,p 0x1555554f1cc51658e1882),(51,p 0x1555554f1cc51a5962882),(237,p 0x1555555120c51e5962882),(203,p 0x155533cd18c51638a1082)] [])),(5,(dl 10007 [(619,p 0x155553c739869638e1882),(155,p 0x155554c939879a4922082),(258,p 0x1555554a39889e69a3082),(412,p 0x1525290a1082),(103,p 0x155553c739869648e1882),(464,p 0x1555554a39879e6922082)] [])),(6,(dl 10000 [(696,p 0x1555529072279a5922082),(391,p 0x1555529072a89e6962882),(304,p 0x2a525234b10840a1082),(174,p 0x2a52523c529438e1882),(174,p 0x1555529072279648e1882),(348,p 0x2a525214a50a1082)] [])),(7,(dl 10000 [(667,p 0x1554a4a079e69638e1882),(667,p 0x1554a4a0aa279a5922082),(333,p 0x1554a4a0aaa89e6962882),(333,a2)] [])),(8,(.branch false (dl 10000 [(667,p 0x1529492a79e69638e1882),(667,p 0x1529492aaa279a5922082),(333,p 0x1529492aaaa89e6962882),(333,a3)] []) [(1,(dl 10000 [(667,p 0xa94a4953cf34b1c318818c2),(667,p 0xa94a4955513cd2c418820c2),(333,p 0xa94a49555544f34518828c2),(333,p 0x1529491e6962108)] [])),(2,(dl 10000 [(667,p 0x2a529254f3cd14840e1882),(667,p 0xa94a4955513cd1483122082),(333,p 0xa94a49555544f1883162882),(333,a3)] [])),(3,(dl 10000 [(667,p 0xa94a4953cf34529038e1882),(667,p 0xa94a4955513c62905922082),(333,p 0xa94a4955554472906962882),(333,p 0x2a52923cd14a50a1082)] [])),(4,(dl 10000 [(667,p 0xa94a4953cf18c51638e1882),(667,p 0xa94a4955511cc51a5922082),(333,p 0xa94a49555520c51e6962882),(333,p 0x1529491e318c10840a1082)] [])),(5,(dl 10000 [(667,p 0xa94a4953c739869638e1882),(667,p 0xa94a49554839879a5922082),(333,p 0xa94a49554a39889e6962882),(333,p 0x1529490e738b10840a1082)] [])),(6,(dl 10000 [(667,p 0x2a529229081e69638e1882),(667,p 0xa94a49529072279a5922082),(333,p 0xa94a49529072a89e6962882),(333,p 0x2a529234b10840a1082)] [])),(7,(dl 10000 [(667,p 0xa94a48a52079e69638e1882),(667,p 0xa94a48a520aa279a5922082),(333,p 0xa94a48a520aaa89e6962882),(333,a3)] [])),(9,(.branch false b0 [(1,.conflictDup 0 2 8 10),(2,(dl 10000 [(667,p 0x54f3cd14840e1882),(667,a5),(333,a6),(333,a4)] [])),(3,(dl 9997 [(901,a7),(225,p 0x155554472906962882),(495,p 0x3cd14a50a1082),(180,p 0x12840d14a50a1082),(360,p 0x153cf34629048e1882)] [])),(4,(dl 10000 [(500,a8),(500,a9),(1000,a10),(500,a11)] [])),(5,(dl 10000 [(400,a12),(400,a13),(400,a14),(400,a15),(1200,a10)] [])),(6,(dl 10006 [(1084,a16),(123,a17),(369,a18),(591,a19),(99,p 0x1529072aa9e4922082)] [])),(7,b1)]))])),(9,t23)])
private theorem t24_ok : checkTreeNode 11 68 2 [1,0,0,0,0,0,0,0,0,0] [] subLbs_11 t24 = true := by
  dsimp only [t24, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t23_ok]; decide

private def t25 : CertTree := (.branch true (dl 10000 [(667,p 0x55554f3cd2c71c7),(667,p 0x55555544f34b249),(333,p 0x5555555513cd2cb),(3000,a0),(333,a1)] []) [(0,t24),(1,(dl 10000 [(667,p 0x2aaaa79e6963863107),(667,p 0x2aaaaaa279a5883109),(333,p 0x2aaaaaaa89e68a310b),(3000,a0),(333,p 0x54a4a479a5884205)] [])),(2,(dl 10000 [(667,p 0xaaaa9e79a29081c7),(667,p 0x2aaaaaa279a2906249),(333,p 0x2aaaaaaa89e31062cb),(3000,a0),(333,a1)] [])),(3,(dl 10000 [(667,p 0x2aaaa79e68a52071c7),(667,p 0x2aaaaaa278c520b249),(333,p 0x2aaaaaaa88e520d2cb),(3000,a0),(333,p 0x54a4a479a294a145)] [])),(4,(dl 10000 [(667,p 0x2aaaa79e318a2c71c7),(667,p 0x2aaaaaa2398a34b249),(333,p 0x2aaaaaaa418a3cd2cb),(3000,a0),(333,p 0x2a52523c63182108145)] []))])
private theorem t25_ok : checkTreeNode 11 68 1 [0,0,0,0,0,0,0,0,0,0] [] subLbs_11 t25 = true := by
  dsimp only [t25, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t24_ok]; decide

private def root_11 : CertTree := t25
private theorem root_11_ok : checkTree 11 68 subLbs_11 root_11 = true := by
  unfold checkTree root_11; have hr := t25_ok; simpa [fgInit] using hr

/-- Certified shifted-rank polymatroid lower bound `G(11) >= 68` (`640` tree nodes). -/
theorem gap_lower_11 : GolombGapLowerBound 11 68 :=
  golombGapLowerBound_of_checkTree subLbs_11_valid root_11_ok

/-- Official `LeapsInBounds.Golomb.LowerBound 11 68` theorem. -/
theorem lower_11 : LowerBound 11 68 :=
  lowerBound_of_golombGapLowerBound (by decide) gap_lower_11

end LeapsInBounds.Proofs.GolombShiftedPolymatroid.Golomb_n11
