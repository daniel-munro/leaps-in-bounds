import LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
import LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace LeapsInBounds.Proofs.GolombShiftedPolymatroid.Golomb_n12
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

private def subLbs_12 : List (Nat × Nat) := []
private theorem subLbs_12_valid : SubLbsValid subLbs_12 := by
  intro s _ g _; exact Nat.zero_le _

abbrev p := decPacked 64 0
abbrev dl := CertTree.dual
private def a0 := p 0x5cb52889e6962108145
private def a1 := p 0x16b583
private def a2 := p 0x5ad6
private def a3 := p 0x2e5294
private def a4 := p 0x2e5ad444f34b10840a1082
private def a5 := p 0x44f34b10840a1082
private def a6 := p 0xbaeba689e6962882
private def a7 := p 0xba289e69638e1882
private def a8 := p 0xbae8a279a4922082
private def a9 := p 0x5d75d144d1883162882
private def a10 := p 0x5d144f34910830e1882
private def a11 := p 0x5d74d13c72905922082
private def a12 := p 0x5d144f18c51638e1882
private def a13 := p 0x5d75d120c51e6962882
private def a14 := p 0x5d74511cc51a58e1882
private def a15 := p 0x2ebae890628f34518828c2
private def a16 := p 0x174513c63142908
private def a17 := p 0x175d544831468c41852082902
private def a18 := p 0x175d7448314398834518828c2
private def a19 := p 0xba288e730b1c318818c2
private def a20 := p 0x175d720e610728f34518828c2
private def a21 := p 0x5d14473982908
private def a22 := p 0xbaeb90730839439c834518828c2
private def a23 := p 0x2e890838b1c318818c2
private def a24 := p 0xbae5a0e250610828f34518828c2
private def a25 := p 0xb96941720e610728f34518828c2
private def a26 := p 0xb96941120e60e728d2c318818c2
private def a27 := p 0x5a524473982908
private def a28 := p 0x5cb4a0890730739468a41842082102
private def a29 := p 0x2e5a5044839839ca
private def a30 := p 0xb4a42908
private def a31 := p 0x5cb4a0b90730839439c834518828c2
private def a32 := p 0x2e5a5044839839ca2c318818c2
private def a33 := p 0x172d2816938f34518828c2
private def a34 := p 0xb92940b1c318818c2
private def a35 := p 0x5cb4a05a4e34518828c2
private def a36 := p 0x2e4a501c318818c2
private def a37 := p 0x44739c2108
private def a38 := p 0x1744841c78c628b1c318818c2
private def a39 := p 0x175cb41c990628f34518828c2
private def a40 := p 0x172d282e890628f34518828c2
private def a41 := p 0xb969417448314398834518828c2
private def a42 := p 0x5cb4a0b90730839478c41852082902
private def a43 := p 0x5cb4a0b90730839439c8
private def a44 := p 0xb96940b49c78c41852082902
private def a45 := p 0x2e890628f34518828c2
private def a46 := p 0x113c63182108
private def a47 := p 0x2eba288e628d14830e1882
private def a48 := p 0x2ebae89062873106962882
private def a49 := p 0x2eba241cc1ce51a58e1882
private def a50 := p 0x2e890838f18c51638e1882
private def a51 := p 0x2eb96839120c51e6962882
private def a52 := p 0x175d120c51e6962882
private def a53 := p 0x2eba241cc3cd24418820c2
private def a54 := p 0x175d120e61e68841842082102
private def a55 := p 0x175d120e61e314824418820c2
private def a56 := p 0x1755120e61e314824418820c2
private def a57 := p 0x174d120e60e728d24318818c2
private def a58 := p 0x175c841c420c3cd24418820c2
private def a59 := p 0x174c841c420c3cd24318818c2
private def a60 := p 0x2108162108
private def a61 := p 0xbae420e21061e314824418820c2
private def a62 := p 0xba6420e21061e314824318818c2
private def a63 := p 0xba6420e21061e3148
private def a64 := p 0x174c841c420c24318818c2
private def a65 := p 0x172d281e314824418820c2
private def a66 := p 0x5cb4a05a4e2d2622414834518828c2
private def a67 := p 0x2e5a503cd24418820c2
private def a68 := p 0x59218c6
private def a69 := p 0x22420e34b1c318818c2
private def a70 := p 0x172d282241cc3cd24418820c2
private def a71 := p 0x739c59218c6
private def a72 := p 0xba241cc3cd24418820c2
private def a73 := p 0x111ce7162108
private def a74 := p 0x8a239cc34b1c318818c2
private def a75 := p 0x2e9a241cc3c910830e1882
private def a76 := p 0x2eba241cc3cd1483122082
private def a77 := p 0x2eba241cc3c62904922082
private def a78 := p 0x2ebae59cc44829079a3082
private def a79 := p 0x2e9a241cc1ce51a48e1882
private def a80 := p 0x2eba241cc1ce51a48e1882
private def a81 := p 0x2eb96838b4188a279a3082
private def a82 := p 0x2e890838841879648e1882
private def a83 := p 0x2eb96838b41889e6962882
private def a84 := p 0x54842059238a1082
private def a85 := p 0x2e5a5044839879a4922082
private def a86 := p 0x174c839879a5922082
private def a87 := p 0x5d121071e69648e1882
private def a88 := p 0x5d121071e6962106
private def a89 := p 0x1544841c7962108
private def a90 := p 0x1744841c79a294824318818c2
private def a91 := p 0x175cb41c9a2394834518828c2
private def a92 := p 0x5d121071a294824318818c2
private def a93 := p 0x5d121071a2948
private def a94 := p 0xba2420e24318818c2
private def a95 := p 0x2e890838b24318818c2
private def a96 := p 0x84206962108
private def a97 := p 0x890838f34b1c318818c2
private def a98 := p 0x2e890838f34b10830e1882
private def a99 := p 0x1744841c69648e1882
private def a100 := p 0x2e5a502d272a89e6962882
private def a101 := p 0x1121071e69648e1882
private def a102 := p 0x172d072a89e6962882
private def a103 := p 0xf34b10840a1082
private def a104 := p 0x5cb4a09a279a5922082
private def a105 := p 0x5cb4a0aa289a5922082
private def a106 := p 0x2289e69638e1882
private def a107 := p 0x2e9a279a5922082
private def a108 := p 0x175d144f34b1c318818c2
private def a109 := p 0x5cb524ba689e39482c418820c2
private def a110 := p 0x2689e318c
private def a111 := p 0x175d344731439882c518828c2
private def a112 := p 0x174511ce61a2948
private def a113 := p 0xbae990730739439c82c518828c2
private def a114 := p 0x9a239ce
private def a115 := p 0x739c294a
private def a116 := p 0xb96941120e61e314824418820c2
private def a117 := p 0xb96941120e61e3148
private def a118 := p 0x2e5a504c839839ca2c418820c2
private def a119 := p 0x2e5a5025271e31482c418820c2
private def a120 := p 0x1120e61e314824418820c2
private def a121 := p 0x1744841c79a2948
private def a122 := p 0xb96940b49c4a4c34518828c2
private def a123 := p 0xb96940949c89e31482c418820c2
private def a124 := p 0x5cb41c89e39482c518828c2
private def a125 := p 0x79a294a
private def a126 := p 0xbaebae990628f34518828c2
private def a127 := p 0xbae9a278c628b1c318818c2
private def a128 := p 0x5d74d13c63142908
private def a129 := p 0x16a5113c63182108
private def a130 := p 0x5d75d74c8314398834518828c2
private def a131 := p 0x2eba688e730b1c318818c2
private def a132 := p 0xbae9a239cc1c318818c2
private def a133 := p 0xbae990838b1c318818c2
private def a134 := p 0x5c94a088e730b1c318818c2
private def a135 := p 0x5cb4a0b92730939439c834618830c2
private def a136 := p 0x88e730b1c318818c2
private def a137 := p 0x172d492678e730b1c318818c2
private def a138 := p 0x172d492688e730d1c318818c2
private def a139 := p 0xba688e730b1c318818c2
private def a140 := p 0x2e990838b1c318818c2
private def a141 := p 0x5cb4a05a4e292612929134618830c2
private def a142 := p 0x172d2816938a4984a4a34618830c2
private def a143 := p 0x175d121071e398a1c318818c2
private def a144 := p 0x2ebae5a0e4c8314398834518828c2
private def a145 := p 0xbae890838b1c318818c2
private def a146 := p 0x2e5a924c841c78e628b1c318818c2
private def a147 := p 0x175cb41c890628f2c518828c2
private def a148 := p 0x1744841c78e628b1c318818c2
private def a149 := p 0xbae5a0e44831478a41852082902
private def a150 := p 0xba2420e3c63142908
private def a151 := p 0xbae5a0e4c8314398834518828c2
private def a152 := p 0xbae4a0e44731439882c518828c2
private def a153 := p 0xb96940b49c990628f2c518828c2
private def a154 := p 0x94a478c62891c318818c2
private def a155 := p 0x5cb41c890628f2c518828c2
private def a156 := p 0x44841c78c628b1c318818c2
private def a157 := p 0x4c841c78e628b1c318818c2
private def a158 := p 0x2e5a0e44831478a41852082902
private def a159 := p 0x22420e3c63142908
private def a160 := p 0x890628f2c518828c2
private def a161 := p 0x78c628b1c318818c2
private def a162 := p 0x78e628b1c318818c2
private def a163 := p 0x25291e318c
private def a164 := p 0xb96941344831468a41852082902
private def a165 := p 0xb96941344731431882c418820c2
private def a166 := p 0xb9694174c8314398834518828c2
private def a167 := p 0x5cb4a0b92730839439c834518828c2
private def a168 := p 0x739c2108
private def a169 := p 0x631818c6
private def a170 := p 0x2278c628b1c318818c2
private def a171 := p 0x5cb524bae990628f34518828c2
private def a172 := p 0xb96a4913cd18c51618c6
private def a173 := p 0x5cb524baa88e628f2c518828c2
private def a174 := p 0x5cb52499e78c628b1c318818c2
private def a175 := p 0x5cb524bae990628f2c518828c2
private def a176 := p 0x2e5a925d74c831478c41852082902
private def a177 := p 0x2e5a9244f3463142908
private def a178 := p 0x2e5a925d544731478a41852082902
private def a179 := p 0x2e5a924cf3c63142908
private def a180 := p 0x2e5a925d74c831478a41852082902
private def a181 := p 0x2e5a925d74c8314398834518828c2
private def a182 := p 0x2e5a9244f34631418c6
private def a183 := p 0x2e5a925d544731439882c518828c2
private def a184 := p 0x2e5a925d724e610728f34518828c2
private def a185 := p 0x2e5a925cb41c990628f2c518828c2
private def a186 := p 0x2e5a922d482e990628f34518828c2
private def a187 := p 0x2e5a923cd18c51618c6
private def a188 := p 0x2e5a922d482a88e628f2c518828c2
private def a189 := p 0x172d491e78c628b1c318818c2
private def a190 := p 0x2e5a922d482e990628f2c518828c2
private def a191 := p 0x113cd18c51618c6
private def a192 := p 0xbaa88e628f2c518828c2
private def a193 := p 0x99e78c628b1c318818c2
private def a194 := p 0xbae990628f2c518828c2
private def a195 := p 0x5cb41c990628f2c518828c2
private def a196 := p 0x2108
private def a197 := p 0x2e990628f2c518828c2
private def a198 := p 0x2ebae990628f34518828c2
private def a199 := p 0x2e9a278c628b1c318818c2
private def a200 := p 0x175d724e610728f34618830c2
private def a201 := p 0x84202108
private def a202 := p 0x1744841c2908
private def a203 := p 0xba2420e1c318818c2
private def a204 := p 0x264210
private def a205 := p 0x5cb4a04a4e2c518828c2
private def a206 := p 0x4a52
private def a207 := p 0x22420e1c318818c2
private def a208 := p 0x4210
private def a209 := p 0xb96941724e610728f34518828c2
private def a210 := p 0xb96941724e610728f34618830c2
private def a211 := p 0x94a439ce
private def a212 := p 0xbae520e44831439882c518828c2
private def a213 := p 0x94a4318c
private def a214 := p 0x2eb948388418420a2c518828c2
private def a215 := p 0x5cb4a0524e2c518828c2
private def a216 := p 0x16948b1c318818c2
private def a217 := p 0x2e5a502d2712930f34518828c2
private def a218 := p 0xb96940b49c890628f2c518828c2
private def a219 := p 0x5c94a078e628b1c318818c2
private def a220 := p 0x5cb4a05a4e44831478a41852082902
private def a221 := p 0x5a523c63142908
private def a222 := p 0x3c63142908
private def a223 := p 0x5cb4a05a4e44831439882c518828c2
private def a224 := p 0x172d2816938f2c518828c2
private def a225 := p 0x14948b1c318818c2
private def a226 := p 0x63182108
private def a227 := p 0x1725282278c628b1c318818c2
private def a228 := p 0x172d282a890628d2c518828c2
private def a229 := p 0xb9294113c63142908
private def a230 := p 0xb96941544831439882c518828c2
private def a231 := p 0xb96941520e610728d2c518828c2
private def a232 := p 0x5cb4a0a90730839439c82c518828c2
private def a233 := p 0x172d2814938d2c518828c2
private def a234 := p 0x2e5a502d2712930f2c518828c2
private def a235 := p 0x9a278c628b1c318818c2
private def a236 := p 0x2e5a925d320e61e39482c418820c2
private def a237 := p 0xbae5a0e2d062641483c618830c2
private def a238 := p 0x94a4294a
private def a239 := p 0xba6420e21061e314824418820c2
private def a240 := p 0xbae4a0e21061e394824418820c2
private def a241 := p 0x5cb4a0890730739468841842082102
private def a242 := p 0x5cb4a0b92730839441c834618830c2
private def a243 := p 0x1120e60e728d24418820c2
private def a244 := p 0x1120e60e728d24318818c2
private def a245 := p 0x44839839ca24318818c2
private def a246 := p 0x2e5a925d728e612728f34618830c2
private def a247 := p 0xbaeb92730839439c834618830c2
private def a248 := p 0x5cb4a05a4e2d2612929134618830c2
private def a249 := p 0x1294891c318818c2
private def a250 := p 0xb92940d1c318818c2
private def a251 := p 0x5d754941c420c3cd24418820c2
private def a252 := p 0x175ca4a04a4e3cd24418820c2
private def a253 := p 0x2eb96940b49c5a4c4d13c618830c2
private def a254 := p 0x2e5a9254941c420c3cd24418820c2
private def a255 := p 0x172d4926420e3cb1c318818c2
private def a256 := p 0x2d4a162108
private def a257 := p 0x2e5a925c941c4a0c3cf24418820c2
private def a258 := p 0x2e5a924c941c420c3cd24418820c2
private def a259 := p 0xb528294a
private def a260 := p 0x172d492e4a0e25061e394824418820c2
private def a261 := p 0x172d49264a0e21061e314824418820c2
private def a262 := p 0x5cb524990838b1c318818c2
private def a263 := p 0xb5282108
private def a264 := p 0xb96a493250710830d24418820c2
private def a265 := p 0x172d492e5a0e250610828f34518828c2
private def a266 := p 0x5cb52452903cd24418820c2
private def a267 := p 0x2e5a923cb1c318818c2
private def a268 := p 0x5cb5245a903cf24418820c2
private def a269 := p 0x2e5a923cd24418820c2
private def a270 := p 0x54941c420c3cd24418820c2
private def a271 := p 0x26420e3cb1c318818c2
private def a272 := p 0x162108
private def a273 := p 0x2a4a0e21061e68841842082102
private def a274 := p 0x1321071e2908
private def a275 := p 0x2a4a0e21061e314824418820c2
private def a276 := p 0x294a
private def a277 := p 0x1754941c420c3cd24418820c2
private def a278 := p 0xbaa4a0e21061e314824418820c2
private def a279 := p 0x4c8420294a
private def a280 := p 0xbaa4a0e21061e3148
private def a281 := p 0x174c841c420c24418820c2
private def a282 := p 0x2e525025271e314824418820c2
private def a283 := p 0x5cb4a05a4e2d262641483c618830c2
private def a284 := p 0x26420e21061e314824418820c2
private def a285 := p 0x8420294a
private def a286 := p 0x26420e21061e3148
private def a287 := p 0x1e314824418820c2
private def a288 := p 0xb96940b49c5a4c4d13c618830c2
private def a289 := p 0x4a523491c318818c2
private def a290 := p 0x5c941c420c3cd24418820c2
private def a291 := p 0x22420e3491c318818c2
private def a292 := p 0x2e4a0e21061e68841842082102
private def a293 := p 0x2e4a0e21061e314824418820c2
private def a294 := p 0x314a1c318818c2
private def a295 := p 0x3cd24418820c2
private def a296 := p 0xb96941120e61e68841842082102
private def a297 := p 0x2e5a5044839839ca24418820c2
private def a298 := p 0x5cb4a0b96730939441c834618830c2
private def a299 := p 0x172d2812938d24418820c2
private def a300 := p 0x5cb4a04a4e44d24418820c2
private def a301 := p 0x1ce7162108
private def a302 := p 0x2239cc34b1c318818c2
private def a303 := p 0x2241cc3cd24418820c2
private def a304 := p 0x2e5a925d320e61e68a41842082102
private def a305 := p 0x172d4926420e3cd24318818c2
private def a306 := p 0x2e5a925c941c420c3cf24418820c2
private def a307 := p 0x5cb524990838d24318818c2
private def a308 := p 0xba641cc3cd24418820c2
private def a309 := p 0x99e39cc34b1c318818c2
private def a310 := p 0x174511ce61a2908
private def a311 := p 0x1344739c294a
private def a312 := p 0x1754841c420c24418820c2
private def a313 := p 0xbaa420e21061e314824418820c2
private def a314 := p 0x2e525024418820c2
private def a315 := p 0x5d120e61e314824418820c2
private def a316 := p 0x175d120e60e728d24418820c2
private def a317 := p 0x5d344739839ca24318818c2
private def a318 := p 0x5d744839839ca2c418820c2
private def a319 := p 0x5d344739839ca
private def a320 := p 0x5d744839839ca
private def a321 := p 0xba6420e24318818c2
private def a322 := p 0x26420e24318818c2
private def a323 := p 0x5cb4a0b92730839439c834618830c2
private def a324 := p 0x2e5a5044839839ca2c418820c2
private def a325 := p 0x5cb4a0b92730839439c8
private def a326 := p 0xb96941120e60e728d24418820c2
private def a327 := p 0x174c841c420c3cd24418820c2
private def a328 := p 0x175c941c420c3cd24418820c2
private def a329 := p 0xbae4a0e21061e314824418820c2
private def a330 := p 0xbae4a0e21061e3148
private def a331 := p 0x1725281e314824418820c2
private def a332 := p 0x2e5a5025271e314824418820c2
private def a333 := p 0x5cb4a05a4e2d2622414834618830c2
private def a334 := p 0x5cb4a04a4e3cd24418820c2
private def a335 := p 0xb1c318818c2
private def a336 := p 0x5c941c420c24418820c2
private def a337 := p 0xb96940b49c5a4c45134618830c2
private def a338 := p 0x2e52503cd24418820c2
private def a339 := p 0x22414834618830c2
private def a340 := p 0xbae890838f34b1c318818c2
private def a341 := p 0xbaeb96839344f2c518828c2
private def a342 := p 0x2eb968389418420a34518828c2
private def a343 := p 0x174c941c420c24418820c2
private def a344 := p 0x5cb4a05a4e252622394834518828c2
private def a345 := p 0x1e39482c418820c2
private def a346 := p 0x318c
private def a347 := p 0x5cb41c99e39482c518828c2
private def a348 := p 0x2e5a925cb41c990628f34518828c2
private def a349 := p 0x2e5a924c841c78e628b24318818c2
private def a350 := p 0x1121071e318a1c318818c2
private def a351 := p 0x5d74c841c420c3cb24318818c2
private def a352 := p 0x172529162108
private def a353 := p 0x2529162108
private def a354 := p 0xba64a0e21061e314824418820c2
private def a355 := p 0x2e4a5025271e314824418820c2
private def a356 := p 0x264a0e21061e314824418820c2
private def a357 := p 0xb96940b49c4a4c44f2c418820c2
private def a358 := p 0x5d72d2816939344f2c518828c2
private def a359 := p 0x5cb524b96839344f2c518828c2
private def a360 := p 0x5cb524a9283913cd24418820c2
private def a361 := p 0x5cb524b9683933cf2c518828c2
private def a362 := p 0xb5286962108
private def a363 := p 0x5cb524990838f3cb24318818c2
private def a364 := p 0x5cb524b9283913cd24418820c2
private def a365 := p 0x2e5a925cb41c9a278a41852082902
private def a366 := p 0x2e5a9254941c89e68841842082102
private def a367 := p 0x2e5a925cb41c99e78a41852082902
private def a368 := p 0xb96a49321071e7962106
private def a369 := p 0x2e5a925c941c89e68841842082102
private def a370 := p 0x2e5a9254941c89e314824418820c2
private def a371 := p 0x2e5a925cb41c99e39482c518828c2
private def a372 := p 0x2d4a1a294a
private def a373 := p 0x2e5a924c941c79e314824418820c2
private def a374 := p 0x2e5a925cb41c98e628f2c518828c2
private def a375 := p 0x16a5063182108
private def a376 := p 0x172d4926420e3cb24318818c2
private def a377 := p 0x5cb524990838b24318818c2
private def a378 := p 0x2e5a922d4816a39344f2c518828c2
private def a379 := p 0x172d4914a4113cd24418820c2
private def a380 := p 0x2e5a922d4816a3933cf2c518828c2
private def a381 := p 0xb96a48f3cb24318818c2
private def a382 := p 0x172d4916a4113cd24418820c2
private def a383 := p 0xb9683933cf2c518828c2
private def a384 := p 0x6962108
private def a385 := p 0xb9283913cd24418820c2
private def a386 := p 0x990838f34b24318818c2
private def a387 := p 0x990838f34b1c318818c2
private def a388 := p 0x1a294a
private def a389 := p 0x5c941c89e314824418820c2
private def a390 := p 0x4c841c79a294824318818c2
private def a391 := p 0x4c841c78c628b1c318818c2
private def a392 := p 0x2e890838f34b1c318818c2
private def a393 := p 0x2e99083913cd24418820c2
private def a394 := p 0x2eb96839344f2c518828c2
private def a395 := p 0x2ea9283913cd24418820c2
private def a396 := p 0xbae520e44731439882c518828c2
private def a397 := p 0xbae5a0e44831439882c518828c2
private def a398 := p 0xbae520e4473143988
private def a399 := p 0xbae5a0e4483143988
private def a400 := p 0x175ca41c420c2c518828c2
private def a401 := p 0x2eb968388418420a2c518828c2
private def a402 := p 0x5cb4a0524e44731439882c518828c2
private def a403 := p 0x2eb968389418420a2c518828c2
private def a404 := p 0xb96940b49c4a4c2c518828c2
private def a405 := p 0x5cb4a05a4e25262239482c518828c2
private def a406 := p 0x2e4a5024418820c2
private def a407 := p 0x2239482c518828c2
private def a408 := p 0xb96940b49c9a239482c518828c2
private def a409 := p 0x5cb4a0524e44831439882c518828c2
private def a410 := p 0xba2420e34b1c318818c2
private def a411 := p 0x175cb41c4a0c44f2c518828c2
private def a412 := p 0xbae5a0e25062239482c518828c2
private def a413 := p 0x174c841c420c
private def a414 := p 0x172d2816939344f2c518828c2
private def a415 := p 0x2e5a0e4c731439882c518828c2
private def a416 := p 0x5cb41c4a0c2c518828c2
private def a417 := p 0xf34b1c318818c2
private def a418 := p 0x172d282689e68a41842082102
private def a419 := p 0x1e6962108
private def a420 := p 0x529418c6
private def a421 := p 0x12948f2c91c318818c2
private def a422 := p 0x1a59218c6
private def a423 := p 0xb96a4974d13cd24418820c2
private def a424 := p 0x174d13cd2c418820c2
private def a425 := p 0x89e6962108
private def a426 := p 0x5d144f34b1c318818c2
private def a427 := p 0x2eba689e68a41842082102
private def a428 := p 0x2eba689e31482c418820c2
private def a429 := p 0x1e318c
private def a430 := p 0x9a279a294a
private def a431 := p 0x175c941c420c2c518828c2
private def a432 := p 0x5cb4a0990730739439c82c518828c2
private def a433 := p 0x44839839ca2c418820c2
private def a434 := p 0xbae4a0e21061e31482c418820c2
private def a435 := p 0x175c941c420c3c62902946
private def a436 := p 0x44739c294a
private def a437 := p 0x1321081a294a
private def a438 := p 0x2eb9283913c62902946
private def a439 := p 0x4c8420318c
private def a440 := p 0x89e31482c418820c2
private def a441 := p 0x174d13c63142908
private def a442 := p 0x2c518828c2
private def a443 := p 0x8420318c
private def a444 := p 0x44731439882c518828c2
private def a445 := p 0xb96941344731431882c518828c2
private def a446 := p 0x2e5a504c839839ca2c518828c2
private def a447 := p 0xb9694134473143188
private def a448 := p 0x5cb4a0b90730839439c82c518828c2
private def a449 := p 0x5c94a078c628b1c318818c2
private def a450 := p 0xb96940a49c890628d2c518828c2
private def a451 := p 0x5c94a02908
private def a452 := p 0x2e8a239cc34b1c318818c2
private def a453 := p 0x5d744839839ca24418820c2
private def a454 := p 0x175c841c420c24418820c2
private def a455 := p 0x5cb4a04a4e24418820c2
private def a456 := p 0x175cb41c9a239482c518828c2
private def a457 := p 0x5d121071e318a
private def a458 := p 0xb96940b49c8a239482c518828c2
private def a459 := p 0x1a294824318818c2
private def a460 := p 0x1218c6
private def a461 := p 0xb528421018c60a1082
private def a462 := p 0x2d4a0a1082
private def a463 := p 0x89e318c
private def a464 := p 0x5cb4a0990730839478c41852082902
private def a465 := p 0x1ce71218c6
private def a466 := p 0x174c841c78e628b1c318818c2
private def a467 := p 0x2e4a504473982908
private def a468 := p 0xb96940b49c990628f34518828c2
private def a469 := p 0x5a9418c60a1082
private def a470 := p 0x421018c60a1082
private def a471 := p 0xa1082
private def a472 := p 0x5d344f18c51638e1882
private def a473 := p 0x2ebaa890628d1883162882
private def a474 := p 0x2ebaa41cc20e51e6962882
private def a475 := p 0x2ebae59cc28e52279a3082
private def a476 := p 0x842038a1082
private def a477 := p 0x2e990838f1cc51638e1882
private def a478 := p 0x2e5a504d120c51a5922082
private def a479 := p 0x1344f18c51638e1882
private def a480 := p 0x5cb4a0b96730839441c834618830c2
private def a481 := p 0xbae99083884187964922082
private def a482 := p 0x2eba241cc20e51a6922082
private def a483 := p 0xb528318c10840a1082
private def a484 := p 0x1725291e59218c6
private def a485 := p 0x25291e59218c6
private def a486 := p 0x44841c79a294824318818c2
private def a487 := p 0x22420e24318818c2
private def a488 := p 0xb9683913cf2c418820c2
private def a489 := p 0x5cb41c89e39482c418820c2
private def a490 := p 0x1121071e318a24318818c2
private def a491 := p 0x18c60a1082
private def a492 := p 0x2eb96839344f1883162882
private def a493 := p 0x9a2420e3cb10840e1882
private def a494 := p 0x421034b10840a1082
private def a495 := p 0x2ebae890628d1883162882
private def a496 := p 0x44f18c60a1082
private def a497 := p 0x2e9a278e628b10830e1882
private def a498 := p 0x175d7448314318818c3162882
private def a499 := p 0x5d344f1cc50e1882
private def a500 := p 0x111ce70a1082
private def a501 := p 0x174d11ce60e728b10830e1882
private def a502 := p 0x175cb41c890628d1883162882
private def a503 := p 0x174c841c78e628b10830e1882
private def a504 := p 0x172d282e890628d1883162882
private def a505 := p 0xf18c60a1082
private def a506 := p 0xbae890628d1883162882
private def a507 := p 0x9a278e628b10830e1882
private def a508 := p 0x2e890838f34910830e1882
private def a509 := p 0x5d344f18c5162106
private def a510 := p 0x5cb4a05a4e44831478c41852082902
private def a511 := p 0x5d13c73982908
private def a512 := p 0x2239ce
private def a513 := p 0x2eb968388418420a34518828c2
private def a514 := p 0x39ce
private def a515 := p 0x175cb41c89062873103186
private def a516 := p 0x5c842018c6
private def a517 := p 0x175d120e60e728d14830e1882
private def a518 := p 0x2e9a239cc1ce51a48e1882
private def a519 := p 0x44739c38a1082
private def a520 := p 0x4d11ce71238a1082
private def a521 := p 0x174d11ce60e728d10830e1882
private def a522 := p 0xba688e730739448e1882
private def a523 := p 0x1344739c38a1082
private def a524 := p 0x5d321071a48e1882
private def a525 := p 0x1321081238a1082
private def a526 := p 0x175d120e61e3148
private def a527 := p 0x5d13c739818c6
private def a528 := p 0xbaeb96730839441c83c618830c2
private def a529 := p 0xbae890730739439c82c418820c2
private def a530 := p 0x5d72d0716830841442083c618830c2
private def a531 := p 0x175c841c420c2c418820c2
private def a532 := p 0xb94941120e60e728d24318818c2
private def a533 := p 0xb96941120e60e728d2c418820c2
private def a534 := p 0x1120e60e728d2c418820c2
private def a535 := p 0x175d120e610728d1883122082
private def a536 := p 0x175cb41c5a0c44f1c83162882
private def a537 := p 0xb96941120e60e728d24318818c2
private def a538 := p 0x4c842059238a1082
private def a539 := p 0x175cb41c5a0c4472907962882
private def a540 := p 0x94a459238a1082
private def a541 := p 0x175cb41c420c2c418820c2
private def a542 := p 0x2e5a0e44731439882c418820c2
private def a543 := p 0x2eb968388418420a2c418820c2
private def a544 := p 0x5cb4a05a4e2c418820c2
private def a545 := p 0xb94a505
private def a546 := p 0x14a505
private def b0 := dl 10000 [(1875,a21),(625,p 0xbae990730839468c41852082902)] []
private def b1 := dl 9997 [(769,a23),(769,a24)] []
private def b2 := dl 9997 [(769,a33),(769,a34)] []
private def b3 := dl 10000 [(1000,p 0x5d744839879a4922082),(1000,p 0x5d344839879a48e1882)] []
private def b4 := dl 10000 [(1000,a53),(1000,p 0x2e9a241cc3cd24318818c2)] []
private def b5 := dl 10003 [(1429,a54),(1429,p 0x1344f1ce61a2108)] []
private def b6 := dl 10005 [(667,a57),(667,p 0x1755120e60e728d24318818c2),(667,p 0x175d120e60e728d2c418820c2)] []
private def b7 := dl 10000 [(1000,a58),(1000,a59)] []
private def b8 := dl 10000 [(1000,a61),(1000,a62)] []
private def b9 := dl 10000 [(1000,p 0xbae420e21061e3148),(1000,a63)] []
private def b10 := dl 10000 [(2500,a64)] []
private def b11 := dl 10003 [(833,a65),(139,a66),(278,p 0x5cb4a05a4e2d262241483c618830c2)] []
private def b12 := dl 10000 [(2500,p 0x5d3210710830d24318818c2)] []
private def b13 := dl 9999 [(909,a67),(909,p 0x2e52503cd24318818c2),(909,a68)] []
private def b14 := dl 9999 [(909,a70),(909,p 0x1729282241cc3cd24318818c2),(909,a71)] []
private def b15 := dl 9996 [(714,a87),(714,p 0x5d72d072a89e6962882)] []
private def b16 := dl 9996 [(714,p 0x2e890838f34b24318818c2),(714,p 0x2eb96839544f34518828c2)] []
private def b17 := dl 9996 [(714,p 0xba2420e34b24318818c2),(714,p 0x175cb41c520c44f34518828c2)] []
private def b18 := dl 9999 [(3333,a60),(3333,p 0x1744841c6922106)] []
private def b19 := dl 9996 [(714,a92),(714,p 0xbae5a0e290622394834518828c2)] []
private def b20 := dl 10003 [(1429,p 0x5d75d320e61e39482c418820c2)] []
private def b21 := dl 10003 [(1429,p 0x5d75c941c89e39482c418820c2)] []
private def b22 := dl 9999 [(2222,a110),(1111,a111)] []
private def b23 := dl 10003 [(1429,p 0x175d320e61e39482c418820c2)] []
private def b24 := dl 9999 [(3333,a112)] []
private def b25 := dl 9999 [(1111,a113),(2222,a114)] []
private def b26 := dl 10003 [(1429,p 0xbae4a0e21061e39482c418820c2)] []
private def b27 := dl 9999 [(3333,a93)] []
private def b28 := dl 10003 [(1429,p 0x175c941c420c2c418820c2)] []
private def b29 := dl 10003 [(1429,p 0x5cb4a04a4e2c418820c2)] []
private def b30 := dl 10003 [(1429,p 0x2e5a5025271e39482c418820c2)] []
private def b31 := dl 10002 [(1667,a115),(1667,a116)] []
private def b32 := dl 10002 [(1667,a115),(1667,a117)] []
private def b33 := dl 10003 [(1429,a118)] []
private def b34 := dl 10002 [(1667,p 0x2e5a5024418820c2)] []
private def b35 := dl 10003 [(1429,a119)] []
private def b36 := dl 10002 [(1667,a115),(1667,a120)] []
private def b37 := dl 10003 [(1429,p 0x1320e61e31482c418820c2),(1429,a115)] []
private def b38 := dl 10003 [(1429,p 0x175c941c89e39482c418820c2)] []
private def b39 := dl 9999 [(3333,a121)] []
private def b40 := dl 9999 [(1111,p 0xbae5a0e44731439882c518828c2)] []
private def b41 := dl 10000 [(1000,a122)] []
private def b42 := dl 9996 [(588,a123),(588,p 0xb96940b49c9a2394834518828c2)] []
private def b43 := dl 9999 [(1111,a124)] []
private def b44 := dl 10003 [(1429,p 0x172d282689e31482c418820c2),(1429,a125)] []
private def b45 := dl 10003 [(1429,p 0xba689e31482c418820c2),(1429,a125)] []
private def b46 := dl 10005 [(667,a131),(667,p 0x5d75d724e612728f34618830c2)] []
private def b47 := dl 10005 [(667,a134),(667,p 0xb96941724e612728f34618830c2)] []
private def b48 := dl 10000 [(10000,p 0x12948739c2108)] []
private def b49 := dl 10005 [(667,a136),(667,p 0x1724e612728f34618830c2)] []
private def b50 := dl 10000 [(5000,p 0x3c73982908)] []
private def b51 := dl 9999 [(3333,a37),(3333,p 0x2678e730b1c318818c2)] []
private def b52 := dl 9996 [(833,p 0x5d75cb41c890628f2c518828c2),(833,p 0x5d744841c78e628b1c318818c2)] []
private def b53 := dl 10003 [(185,p 0x2ebae5a0e44831478a41852082902),(185,p 0x2d4a1084063182108),(556,p 0x2ebae5a0e4c831478c41852082902),(926,p 0x2eba2420e3c63142908)] []
private def b54 := dl 9997 [(769,a145),(769,p 0x2ebae5a0e250610828f34518828c2)] []
private def b55 := dl 9993 [(169,p 0x5cb4a478e628b1c318818c2),(847,p 0x2eb96940b49c990628f34518828c2),(169,p 0x2eb94940949c88e628b1c318818c2)] []
private def b56 := dl 9996 [(833,a147),(833,a148)] []
private def b57 := dl 10003 [(667,a149),(667,p 0x1084063182108),(1333,a150)] []
private def b58 := dl 10000 [(364,p 0x5d121071e398a1c318818c2),(727,a151),(182,a152)] []
private def b59 := dl 9996 [(952,a153),(476,a154)] []
private def b60 := dl 10003 [(1429,p 0x5d72d2826890628d2c418820c2)] []
private def b61 := dl 10003 [(1429,p 0x2eb96941320e610728d2c418820c2)] []
private def b62 := dl 10003 [(1429,p 0x172d2826890628d2c418820c2)] []
private def b63 := dl 9996 [(588,a165),(588,a166)] []
private def b64 := dl 10003 [(1429,p 0xb96941320e610728d2c418820c2)] []
private def b65 := dl 10005 [(690,a167),(345,p 0x2e5a504c839841ca2c518828c2)] []
private def b66 := dl 10003 [(1429,p 0x172d2812938d2c418820c2)] []
private def b67 := dl 10003 [(1429,p 0xb96940949c68a41842082102)] []
private def b68 := dl 10000 [(10000,a168)] []
private def b69 := dl 9999 [(3333,a170)] []
private def b70 := dl 10000 [(1000,p 0x990730839439c834518828c2)] []
private def b71 := dl 9999 [(3333,a136)] []
private def b72 := dl 9996 [(833,a148),(833,a147)] []
private def b73 := dl 10000 [(10000,p 0x99084063182108)] []
private def b74 := dl 9999 [(1111,a214)] []
private def b75 := dl 9999 [(1111,a215)] []
private def b76 := dl 9999 [(1111,a223)] []
private def b77 := dl 9999 [(714,a158),(1429,a159)] []
private def b78 := dl 9999 [(1111,p 0xb96940b49c890628d2c518828c2)] []
private def b79 := dl 9999 [(1111,p 0x5cb4a05a4e44831468a41852082902)] []
private def b80 := dl 9999 [(1111,p 0x5cb4a05a4e44831431882c518828c2)] []
private def b81 := dl 9999 [(1111,p 0x172d2816938d2c518828c2)] []
private def b82 := dl 10000 [(1000,p 0xbaeba241cc3cd24418820c2),(1000,p 0xbae9a241cc3cd24318818c2)] []
private def b83 := dl 10000 [(1250,p 0x5d75d320e61e68a41842082102),(1250,p 0x5d344f1ce61a2108)] []
private def b84 := dl 10003 [(1429,p 0x2ebae4a0e21061e39482c418820c2)] []
private def b85 := dl 10003 [(1429,a236)] []
private def b86 := dl 10003 [(1429,p 0x5d320e61e39482c418820c2)] []
private def b87 := dl 10000 [(1000,a243),(1000,a244)] []
private def b88 := dl 10000 [(1000,p 0x5d74c841c420c3cd24318818c2),(1000,a251)] []
private def b89 := dl 10002 [(1667,a275),(1667,a276)] []
private def b90 := dl 9999 [(2222,a272),(1111,a290),(1111,a291)] []
private def b91 := dl 9999 [(2222,a272),(1111,a292),(1111,p 0x1121071a2108)] []
private def b92 := dl 9999 [(1111,a293),(1111,p 0x44841c314a1c318818c2)] []
private def b93 := dl 10003 [(1429,p 0x5d72d282641cc44d2c418820c2)] []
private def b94 := dl 10003 [(1429,p 0x172d282641cc44d2c418820c2)] []
private def b95 := dl 10003 [(833,a116),(417,p 0xb9694172ce622414834618830c2)] []
private def b96 := dl 9999 [(1111,a301),(1111,a302),(1111,a303)] []
private def b97 := dl 10000 [(1000,p 0x5cb524ba641cc3cd24418820c2),(1000,p 0x5cb5249a239cc3cd24318818c2)] []
private def b98 := dl 10003 [(1429,p 0x172d492e4a0e21061e39482c418820c2)] []
private def b99 := dl 10000 [(625,p 0xb96a49321071e314824318818c2),(625,p 0x172d492a4a0e21061e314824418820c2),(625,p 0x172d492e4a0e21061e394824418820c2)] []
private def b100 := dl 10000 [(1333,a270),(667,a272),(667,a271)] []
private def b101 := dl 10002 [(1667,a275)] []
private def b102 := dl 10002 [(1667,a287)] []
private def b103 := dl 10002 [(1667,p 0x2e5a922d482641cc3cd24418820c2)] []
private def b104 := dl 9999 [(1111,a308),(1111,a309),(1111,a301)] []
private def b105 := dl 10002 [(1667,a204),(1667,a312)] []
private def b106 := dl 10002 [(1667,a65)] []
private def b107 := dl 10002 [(1667,a276),(1667,a287)] []
private def b108 := dl 10002 [(1667,a297)] []
private def b109 := dl 10002 [(1667,a315),(1667,a115)] []
private def b110 := dl 10002 [(1667,a120),(1667,a115)] []
private def b111 := dl 10000 [(2500,p 0x2e4a5024318818c2)] []
private def b112 := dl 10000 [(2500,p 0xb92940d24318818c2)] []
private def b113 := dl 9999 [(3333,a201),(3333,p 0x890838b1c318818c2)] []
private def b114 := dl 9997 [(769,p 0x172d2816938b4984a4a3c618830c2)] []
private def b115 := dl 10001 [(1000,a59),(333,a327),(667,a328)] []
private def b116 := dl 10002 [(1667,a287),(1667,a276)] []
private def b117 := dl 10002 [(1667,p 0x24418820c2)] []
private def b118 := dl 10003 [(1429,a296),(1429,p 0x12948f1ce61a2108)] []
private def b119 := dl 10008 [(417,p 0x172d2816938b4984a4a34618830c2),(417,p 0xb96940b49c524c34618830c2)] []
private def b120 := dl 10003 [(1429,p 0x2e4a0e21061e39482c418820c2)] []
private def b121 := dl 10008 [(556,a400),(556,a401)] []
private def b122 := dl 9999 [(833,a405),(417,p 0x1725281e294824418820c2)] []
private def b123 := dl 9999 [(833,a404),(417,a406)] []
private def b124 := dl 9999 [(1111,a213),(1111,a212)] []
private def b125 := dl 9997 [(769,a203),(769,a342)] []
private def b126 := dl 9996 [(952,a234),(476,a249)] []
private def b127 := dl 9996 [(952,a404),(476,p 0x4a521c318818c2)] []
private def b128 := dl 10000 [(10000,a285)] []
private def b129 := dl 10000 [(10000,p 0x94a459218c6)] []
private def b130 := dl 10000 [(10000,p 0x12948529418c6)] []
private def b131 := dl 10000 [(10000,p 0x25291218c6)] []
private def b132 := dl 9999 [(1111,p 0x1121071a29481c318818c2),(1111,a293)] []
private def b133 := dl 9999 [(1111,a207),(1111,a336)] []
private def b134 := dl 9999 [(3333,a387)] []
private def b135 := dl 9999 [(3333,p 0x4c841c79a29481c318818c2)] []
private def b136 := dl 9999 [(3333,a391)] []
private def b137 := dl 10003 [(1429,p 0x2e5a504d144d2c418820c2)] []
private def b138 := dl 10000 [(10000,p 0x4a523c63182108)] []
private def b139 := dl 10003 [(1429,p 0x5cb4a0990730839468a41842082102)] []
private def b140 := dl 10003 [(1429,p 0x2e5a504c839841ca)] []
private def b141 := dl 10003 [(1429,p 0x2e5a504c839841ca2c418820c2)] []
private def b142 := dl 10000 [(10000,p 0x4a521ce7162108)] []
private def b143 := dl 10003 [(1429,p 0x2e5a504c839839ca)] []
private def b144 := dl 9999 [(3333,a302)] []
private def b145 := dl 9999 [(3333,p 0x44f34b1c318818c2)] []
private def b146 := dl 10003 [(1429,p 0x5c941c420c2c418820c2)] []
private def b147 := dl 9999 [(1111,a431),(2222,a204)] []
private def b148 := dl 9999 [(1111,a205)] []
private def b149 := dl 10003 [(1429,a433)] []
private def b150 := dl 10003 [(1429,p 0xb96941320e61e31482c418820c2),(1429,a115)] []
private def b151 := dl 10003 [(1429,p 0x172d282641cc3c62902946),(1429,a115)] []
private def b152 := dl 9999 [(1111,a204),(1111,a400)] []
private def b153 := dl 9999 [(2222,a204),(1111,a431)] []
private def b154 := dl 9999 [(3333,a335)] []
private def b155 := dl 9996 [(833,a38),(833,a147)] []
private def b156 := dl 9996 [(833,a23),(833,p 0xbae5a0e210610828f2c518828c2)] []
private def b157 := dl 10000 [(10000,p 0x4c84202108)] []
private def b158 := dl 9996 [(833,a203),(833,a401)] []
private def b159 := dl 9999 [(1111,p 0x5cb4a05a4e2c518828c2)] []
private def b160 := dl 9996 [(833,a216),(833,a224)] []
private def b161 := dl 10000 [(10000,p 0x1294863182108)] []
private def b162 := dl 9996 [(476,a34),(476,a233),(476,a224)] []
private def b163 := dl 10002 [(1667,a453)] []
private def b164 := dl 10002 [(1667,a454)] []
private def b165 := dl 10002 [(1667,p 0x44839839ca24418820c2)] []
private def b166 := dl 10002 [(1667,a312),(1667,a204)] []
private def b167 := dl 10002 [(1667,a116),(1667,a115)] []
private def b168 := dl 10002 [(1667,a117),(1667,a115)] []
private def b169 := dl 10002 [(1667,a29)] []
private def b170 := dl 10000 [(10000,p 0x1344739c2108)] []
private def b171 := dl 9999 [(3333,a23),(3333,a201)] []
private def b172 := dl 9999 [(3333,a203)] []
private def b173 := dl 9999 [(3333,a216)] []
private def b174 := dl 10002 [(1667,a326)] []
private def b175 := dl 10002 [(1667,p 0xb96940d24418820c2)] []
private def b176 := dl 10000 [(10000,p 0x132108162108)] []
private def b177 := dl 9996 [(833,a455),(833,a314)] []
private def b178 := dl 9999 [(3333,a207)] []
private def b179 := dl 9996 [(833,a334),(833,a338)] []
private def b180 := dl 9996 [(833,a299),(833,p 0xb94940d24418820c2)] []
private def b181 := dl 10000 [(10000,a353)] []
private def b182 := dl 9997 [(769,a403),(769,a94)] []
private def b183 := dl 10000 [(625,a119),(625,p 0x2e5a502d272239482c518828c2)] []
private def b184 := dl 9999 [(3333,p 0x1321071e318a1c318818c2)] []
private def b185 := dl 9999 [(3333,p 0x26420e1c318818c2)] []
private def b186 := dl 9996 [(952,p 0xb96940b49c4a4c44f2c518828c2),(476,p 0x4a522c91c318818c2)] []
private def b187 := dl 9996 [(952,a405),(476,p 0x94a4294a1c318818c2)] []
private def b188 := dl 10000 [(1000,a404)] []
private def b189 := dl 10003 [(1429,a332),(1429,a420)] []
private def b190 := dl 10003 [(1429,a334),(1429,a68)] []
private def b191 := dl 10003 [(1429,a455)] []
private def b192 := dl 10003 [(1429,a299),(1429,a460)] []
private def b193 := dl 10000 [(1000,p 0x1144f34b1c318818c2),(1000,a424),(1000,a425)] []
private def b194 := dl 10000 [(10000,p 0x4d11ce71218c6)] []
private def b195 := dl 10000 [(10000,p 0x1344739c18c6)] []
private def b196 := dl 9999 [(3333,a201),(3333,a23)] []
private def b197 := dl 10000 [(10000,p 0x4a521ce71218c6)] []
private def b198 := dl 10000 [(10000,a465)] []
private def b199 := dl 10002 [(1667,p 0x175d120e61e394824418820c2)] []
private def b200 := dl 10003 [(833,a297),(417,a480)] []
private def b201 := dl 10000 [(10000,p 0x1321081218c6)] []
private def b202 := dl 10003 [(1429,a241),(1429,p 0x4a523c73982108)] []
private def b203 := dl 10002 [(1667,p 0x172d282241cc44d24418820c2)] []
private def b204 := dl 10003 [(1429,a72),(1429,p 0x113c739869218c6)] []
private def b205 := dl 10000 [(1250,a86),(1250,p 0x113c739869238a1082)] []
private def b206 := dl 9997 [(769,p 0x175cb41c990628f2c518828c2),(769,p 0x1744841c78e628b24318818c2)] []
private def b207 := dl 10000 [(10000,p 0x4c842059218c6)] []
private def b208 := dl 10000 [(10000,p 0x990840529418c6)] []
private def b209 := dl 10000 [(2500,p 0xba6420e21061e2948)] []
private def b210 := dl 10000 [(10000,p 0x4c842018c6)] []
private def b211 := dl 10000 [(10000,p 0x10840529418c6)] []
private def b212 := dl 9997 [(1538,a156),(769,p 0x5cb41c88e628f2c418820c2)] []
private def b213 := dl 10003 [(1429,p 0x2eb9283913c72905922082)] []
private def b214 := dl 9997 [(769,p 0xbae5a0e210610828f34518828c2),(769,a140)] []
private def b215 := dl 10000 [(1000,a35)] []
private def b216 := dl 9997 [(769,a25),(769,a134)] []
private def b217 := dl 10001 [(455,a34),(909,a224)] []
private def b218 := dl 10000 [(10000,p 0x111ce71218c6)] []
private def b219 := dl 10003 [(833,a65),(417,a333)] []
private def b220 := dl 10003 [(1429,a315),(1429,p 0x2278e730629418c6)] []
private def b221 := dl 9996 [(588,p 0x2e525044839839ca24318818c2),(588,a324),(294,a480)] []
private def b222 := dl 10000 [(2000,p 0x1729281a2106)] []
private def b223 := dl 10000 [(2000,p 0xb94940d24318818c2),(2000,a460)] []
private def b224 := dl 10002 [(1667,a296),(1667,a115)] []
private def b225 := dl 10002 [(1667,a241)] []
private def b226 := dl 10003 [(1429,p 0x175c941c420c3c72905922082)] []
private def b227 := dl 10000 [(625,p 0x172d282e49cc4472906962882),(625,p 0x172d282241cc3c62904922082)] []
private def b228 := dl 10000 [(10000,a279)] []
private def b229 := dl 9996 [(833,a66)] []
private def b230 := dl 9996 [(833,p 0xb96940b49c5a4c45134518828c2)] []
private def b231 := dl 10000 [(10000,p 0x842059218c6)] []
private def b232 := dl 9999 [(1111,a544)] []

private def t0 : CertTree := (.advance 0 2 (.branch false (dl 10008 [(556,p 0x2e8a278c628b1c318818c2),(556,a15),(556,p 0x2eba288e628d2c318818c2)] []) [(2,(dl 9999 [(1429,a16),(714,a17)] [])),(3,(dl 10000 [(1000,a18)] [])),(5,(.branch false (dl 10008 [(556,a19),(556,a20),(556,p 0x175d120e60e728d2c318818c2)] []) [(2,b0),(3,(dl 10000 [(1000,a22)] [])),(6,b1),(7,(.branch false (dl 10008 [(556,p 0xb4a488e730b1c318818c2),(556,a25),(556,a26)] []) [(2,(.branch false (dl 10006 [(1538,a27),(385,a28),(385,p 0x5cb4a0a90730839478c41852082902)] []) [(3,(dl 10004 [(1538,p 0x2d292239cc),(385,a29),(385,p 0x5cb4a0a90730839439c8)] [])),(6,(.advance 4 6 (.branch false (dl 9999 [(1765,a30),(588,p 0xb96940a49c78c41852082902)] []) [(3,.conflictDup 0 3 3 5),(8,(dl 9998 [(1765,p 0x2908),(588,p 0x78c41852082902)] []))]))),(8,.conflictDup 1 3 8 11)])),(3,(dl 10005 [(667,a31),(667,a32)] [])),(6,(.branch false b2 [(2,.conflictDup 0 3 5 7),(3,(dl 9997 [(769,a35),(769,a36)] [])),(8,.conflictDup 4 7 7 10)])),(8,.conflictDup 4 6 8 10)])),(8,(dl 10000 [(1000,p 0x2288e730b1c318818c2),(1000,p 0x5d320e60e728d2c418820c2),(1000,a37)] []))])),(6,(dl 9997 [(769,a38),(769,a39)] [])),(7,(.branch false (dl 9996 [(714,a40),(714,p 0x1729282278e628b24318818c2)] []) [(2,(dl 9996 [(714,p 0xb96941744831478c41852082902),(714,p 0x2e525044f1cc5162106)] [])),(3,(dl 9996 [(714,a41),(714,p 0x5ca4a089e398a24318818c2)] [])),(5,(.branch false (dl 9996 [(714,a25),(714,p 0xb9494111ce60e728b24318818c2)] []) [(2,(.branch false (dl 9996 [(714,a42),(714,p 0x1729282239cc1ce5162106)] []) [(3,(dl 9996 [(714,a43),(714,p 0x2e525044739839ca)] [])),(6,(.branch false (dl 9996 [(714,a44),(714,p 0x172928162106)] []) [(3,.conflictDup 1 3 3 5),(8,.conflictDup 5 7 7 9)])),(8,.conflictDup 4 6 8 10)])),(3,(dl 9996 [(714,a31),(714,p 0x2e525044739839ca24318818c2)] [])),(6,(dl 10004 [(811,a33),(541,p 0xb94940b1c318818c2)] [])),(8,(dl 9996 [(714,p 0x1720e610728f34518828c2),(714,p 0x111ce60e728b24318818c2)] []))])),(6,(dl 9996 [(714,p 0xb96940b49c890628f34518828c2),(714,p 0x5ca4a078e628b24318818c2)] [])),(8,(dl 9996 [(714,a45),(714,p 0x2278e628b24318818c2)] []))])),(8,(dl 10000 [(1000,p 0x8a278c628b1c318818c2),(1000,p 0xba688e628d2c418820c2),(1000,a46)] []))]))
private theorem t0_ok : checkTreeNode 12 83 7 [1,6,0,0,4,0,0,0,0,2,3] [] subLbs_12 t0 = true := by
  decide

private def t1 : CertTree := (.branch false (dl 10008 [(556,a12),(556,a13),(556,a14)] []) [(1,t0),(2,(dl 10008 [(556,p 0xba289e318a14840e1882),(556,p 0x2ebae890628f1883162882),(556,a47)] [])),(3,(dl 10008 [(556,p 0x174513c631438e1882),(556,a48),(556,p 0x2eba288e628631058e1882)] [])),(5,(dl 10008 [(556,p 0x174511ce61638e1882),(556,p 0x2ebae41cc20e51e6962882),(556,a49)] [])),(6,(dl 10008 [(556,a50),(556,a51),(556,p 0x2eb9083911cc51a58e1882)] [])),(7,(dl 10008 [(556,p 0x5a5244f18c51638e1882),(556,p 0x2e5a505d120c51e6962882),(556,p 0x2e5a504511cc51a58e1882)] [])),(8,(dl 10008 [(556,p 0x1144f18c51638e1882),(556,a52),(556,p 0x174511cc51a58e1882)] []))])
private theorem t1_ok : checkTreeNode 12 83 6 [1,0,0,0,4,0,0,0,0,2,3] [] subLbs_12 t1 = true := by
  dsimp only [t1, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t0_ok]; decide

private def t2 : CertTree := (.advance 9 11 t1)
private theorem t2_ok : checkTreeNode 12 83 5 [1,0,0,0,4,0,0,0,0,2,3] [] subLbs_12 t2 = true := by
  dsimp only [t2, checkTreeNode]; rw [t1_ok]; decide

private def t3 : CertTree := (.advance 9 11 (.branch false b15 [(1,(.advance 0 2 (.branch false b16 [(2,(dl 10005 [(667,a88),(667,p 0x175cb41c9a278c41852082902),(667,a89)] [])),(3,(dl 9996 [(476,a90),(476,a91),(476,p 0x175ca41c89e39482c418820c2)] [])),(4,(dl 9997 [(769,a39),(769,a38)] [])),(5,(.branch false b17 [(2,b18),(3,(.branch false b19 [(2,(.branch false (dl 9996 [(714,a93),(714,p 0x5d72d071483111ca40c51852882942)] []) [(4,.conflictDup 2 4 4 6),(7,(.advance 5 7 (.branch false (dl 9999 [(3333,p 0x2d291a2948)] []) [(4,.conflictDup 1 4 4 7),(8,.conflictDup 0 4 7 10)]))),(8,.conflictDup 1 3 8 11)])),(4,(dl 9996 [(714,a94),(714,p 0x2eb96838a418420a34518828c2)] [])),(7,(dl 9996 [(714,p 0x2d291a294824318818c2),(714,p 0x5cb4a05a4e292622394834518828c2)] [])),(8,.conflictDup 5 7 8 10)])),(4,(dl 9996 [(714,a95),(714,p 0xbae5a0e290610828f34518828c2)] [])),(7,(dl 9996 [(714,p 0x5a5234b24318818c2),(714,p 0xb96940b49c524c44f34518828c2)] [])),(8,(dl 10000 [(1000,p 0x5c941c420c3cd2c418820c2),(1000,a60),(1000,a69)] []))])),(7,(dl 9999 [(909,p 0x172d2816939544f34518828c2)] [])),(8,(dl 10000 [(1000,p 0xb9283913cd2c418820c2),(1000,a96),(1000,a97)] []))]))),(2,(dl 9996 [(714,a98),(714,p 0x2eb96839544f1883162882)] [])),(3,(dl 9996 [(714,p 0x2e890838f34529048e1882),(714,p 0x2eb9683954472906962882)] [])),(4,(dl 9996 [(714,p 0x2e890838f18c51648e1882),(714,p 0x2eb96839520c51e6962882)] [])),(5,(dl 9996 [(714,a99),(714,p 0x2eb96838a41889e6962882)] [])),(7,(dl 9996 [(714,p 0x2d291e69648e1882),(714,a100)] [])),(8,(dl 9996 [(714,a101),(714,a102)] []))]))
private theorem t3_ok : checkTreeNode 12 83 5 [1,0,0,0,0,0,4,0,0,2,3] [] subLbs_12 t3 = true := by
  decide

private def t4 : CertTree := (.branch false (dl 9996 [(119,a5),(357,a6),(595,a7),(595,a8),(119,p 0xbaeba289e5962882)] []) [(1,.conflictDup 0 2 9 11),(2,(dl 9999 [(189,p 0x5d75d344f1883162882),(94,p 0x55144f34910830e1882),(283,p 0x5d54513cb10830e1882),(283,p 0x5d755144d1883162882),(94,a9),(566,a10),(283,p 0x5d74513cd1483122082)] [])),(3,(dl 10003 [(1429,a11)] [])),(4,t2),(5,(.advance 9 11 (.branch false b3 [(1,(.advance 0 2 (.branch false b4 [(2,b5),(3,(dl 9992 [(769,a55),(256,a56),(256,p 0x175d72ce62241483c618830c2),(513,p 0xaa278e730629418c6)] [])),(4,b6),(6,(.branch false b7 [(2,(dl 10000 [(1250,p 0xbae420e21061e68841842082102),(1250,a60),(1250,p 0x1521081a2108)] [])),(3,(.branch false b8 [(2,b9),(4,b10),(7,b11),(8,.conflictDup 5 7 8 10)])),(4,b12),(7,b13),(8,(dl 9999 [(1111,p 0x5c841c420c3cd24418820c2),(1111,a60),(1111,a69)] []))])),(7,b14),(8,(dl 9999 [(1111,a72),(1111,a73),(1111,a74)] []))]))),(2,(dl 10000 [(500,p 0x2e9a241cc3cd10830e1882),(500,a75),(1000,a76)] [])),(3,(dl 9994 [(789,a77),(263,a78),(263,p 0x2eaa241cc3c72904922082),(263,p 0xba278e730629438a1082)] [])),(4,(dl 10001 [(1000,a79),(333,a80),(667,p 0x2eba241cc1ce51a5922082)] [])),(6,(dl 10000 [(549,p 0x2eb90838841879a4922082),(220,a81),(549,a82),(110,a83),(549,a84)] [])),(7,(dl 9992 [(169,a85),(169,p 0x2e5a505cb39889e5922082),(1017,p 0x2e5a5044839889a5922082),(169,p 0x2e525044839879648e1882)] [])),(8,(dl 10002 [(625,p 0x1344839879a48e1882),(938,a86),(312,p 0x88e738b10840a1082),(312,p 0x1144739869638e1882)] []))]))),(6,t3),(7,(dl 9998 [(370,a103),(185,p 0x5cb4a0ba689e6962882),(185,p 0x5cb4a08a279a4922082),(370,a104),(556,p 0x34529438a1082),(556,a105)] [])),(8,(dl 10000 [(333,a5),(333,p 0x2eba689e6962882),(667,a106),(667,a107)] []))])
private theorem t4_ok : checkTreeNode 12 83 4 [1,0,0,0,0,0,0,0,0,2,3] [] subLbs_12 t4 = true := by
  dsimp only [t4, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t2_ok, t3_ok]; decide

private def t5 : CertTree := (.branch false (dl 9996 [(119,a4),(357,p 0x5cb5a8baeba689e6962882),(595,p 0x5cb5a8ba289e69638e1882),(595,p 0x5cb5a8bae8a279a4922082),(119,p 0x5cb5a8baeba289e5962882)] []) [(1,(dl 9996 [(526,p 0x2e5ad45d75d344f34518828c2),(526,p 0x2e5ad45d144f34b1c318818c2),(526,p 0x2e5ad45d74513cd24418820c2),(3684,a2)] [])),(2,(dl 9996 [(119,a4),(357,p 0x2e5ad45d75d344f1883162882),(595,p 0xb96b5174513cd14840e1882),(595,p 0x2e5ad45d74513cd1083122082),(119,p 0x2e5ad45d75d144f1483162882)] [])),(3,(dl 10007 [(214,p 0xb96b5113cd14a50a1082),(401,p 0x2e5ad45d74513c62904922082),(27,p 0x2e5ad45d74d13c62905922082),(107,p 0x5cb5a8525234b14a40a1082),(241,p 0x2e5ad45d54513c72905962882),(187,p 0xb96b50f18c60a1082),(749,p 0x2e5ad45d75513c72905922082)] [])),(4,(dl 10006 [(207,p 0x2e5ad45d75d320c51e6962882),(517,p 0x2e5ad45d144f18c51638e1882),(207,p 0x2e5ad45d75d120c51e5962882),(165,p 0x2e5ad45d744f1cc51a38e1882),(186,p 0x2e5ad45d544f18c51638e1882),(165,p 0x5cb5a8421018c60a1082),(289,p 0x2e5ad45d75d120c51e69a3082)] [])),(5,(dl 10004 [(42,p 0x5cb5a888e738b10840a1082),(542,p 0x2e5ad45d144739869638e1882),(792,p 0x2e5ad45d744839879a4922082),(125,p 0x2e5ad45d544839879a38e1882),(250,p 0x2e5ad45d75cb3988a279a3082)] [])),(6,(dl 10008 [(556,p 0x2e5ad45d72d072689e6962882),(556,p 0x2e5ad45d121071e69638e1882),(278,p 0x5cb5a8318c10840a1082),(278,p 0x2e5ad45d729072279e5922082),(278,p 0x2e5ad455121071e59238e1882)] [])),(7,(dl 9999 [(387,p 0xb96b50f34b10840a1082),(282,p 0x2e5ad45cb4a0ba689e6962882),(35,p 0x2e5ad45cb4a0ba289e5962882),(704,p 0x2e5ad45cb4a09a279a5922082),(176,p 0x2e5ad45cb4a0baa89a5922082),(704,p 0x2e5ad434529438a1082)] [])),(8,(dl 9996 [(119,a4),(357,p 0x2e5ad42d692eba689e6962882),(595,p 0x2e5ad42d692289e69638e1882),(595,p 0x2e5ad42d692e8a279a4922082),(119,p 0x2e5ad42d692eba289e5962882)] [])),(10,t4)])
private theorem t5_ok : checkTreeNode 12 83 3 [1,0,0,0,0,0,0,0,0,2,0] [] subLbs_12 t5 = true := by
  dsimp only [t5, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t4_ok]; decide

private def t6 : CertTree := (.advance 9 11 (.branch false b23 [(2,b24),(4,b25),(6,(.branch false b26 [(2,b27),(4,(.branch false b28 [(2,.conflictDup 0 3 3 5),(7,(.branch false b29 [(2,.conflictDup 1 3 3 5),(8,.conflictDup 3 7 7 11)])),(8,.conflictDup 4 6 8 10)])),(7,(.branch false b30 [(2,.conflictDup 2 4 5 7),(4,.conflictDup 3 5 5 7),(8,.conflictDup 6 8 8 11)])),(8,.conflictDup 5 7 8 10)])),(7,(.branch false b31 [(2,b32),(4,(.branch false b33 [(2,.conflictDup 0 3 3 5),(6,(.branch false b34 [(2,.conflictDup 1 3 3 5),(8,.conflictDup 5 8 7 10)])),(8,.conflictDup 4 6 8 10)])),(6,(.branch false b35 [(2,.conflictDup 1 4 6 8),(4,(.branch false b34 [(2,.conflictDup 0 3 3 5),(8,.conflictDup 4 8 6 10)])),(8,.conflictDup 5 8 7 10)])),(8,b36)])),(8,(.branch false (dl 10003 [(1429,p 0x5d320e61e31482c418820c2),(1429,a115)] []) [(2,.conflictDup 2 4 8 10),(4,.conflictDup 3 5 8 10),(6,.conflictDup 5 7 8 11),(7,b37)]))]))
private theorem t6_ok : checkTreeNode 12 83 8 [1,3,0,5,0,7,0,0,0,6,2] [] subLbs_12 t6 = true := by
  decide

private def t7 : CertTree := (.branch false (dl 10003 [(1429,p 0x2eba689e39482c418820c2)] []) [(2,(dl 9999 [(3333,p 0x2e8a279a2948)] [])),(4,b22),(5,t6),(6,(.advance 9 11 (.branch false b38 [(2,b39),(4,b40),(5,(.branch false b26 [(2,b27),(4,(.branch false b28 [(2,.conflictDup 0 3 3 5),(7,(.branch false b41 [(2,.conflictDup 1 3 3 5),(8,.conflictDup 3 7 7 11)])),(8,.conflictDup 4 6 8 11)])),(7,(.branch false b30 [(2,.conflictDup 2 4 5 7),(4,.conflictDup 3 5 5 7),(8,.conflictDup 6 8 8 10)])),(8,.conflictDup 5 7 8 10)])),(7,b42),(8,b43)]))),(7,b44),(8,b45)])
private theorem t7_ok : checkTreeNode 12 83 7 [1,3,0,5,0,0,0,0,0,6,2] [] subLbs_12 t7 = true := by
  dsimp only [t7, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t6_ok]; decide

private def t8 : CertTree := (.branch false (dl 10003 [(1429,p 0xbaeba689e39482c418820c2)] []) [(2,(dl 10003 [(1429,p 0x175d74d13c72902946)] [])),(4,(dl 10003 [(1429,p 0x5d75d344731439882c418820c2)] [])),(5,b20),(6,b21),(7,(dl 10003 [(1429,p 0x5d72d282689e39482c418820c2)] [])),(8,(dl 10003 [(1429,a109)] [])),(9,t7)])
private theorem t8_ok : checkTreeNode 12 83 6 [1,3,0,5,0,0,0,0,0,0,2] [] subLbs_12 t8 = true := by
  dsimp only [t8, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t7_ok]; decide

private def t9 : CertTree := (.advance 9 11 (.branch false (dl 9996 [(357,p 0x175d724e610728f34518828c2),(357,a200),(714,a139)] []) [(2,.conflictDup 1 3 4 6),(3,(dl 10000 [(2000,a114),(1000,p 0xbae990730839439c834518828c2)] [])),(6,(.branch false (dl 9996 [(952,a140),(238,p 0xbae5a0e290612829134618830c2),(476,p 0xbae4a0e210610828f2c518828c2)] []) [(2,(dl 9999 [(3333,a201),(3333,a202)] [])),(3,(.branch false (dl 9997 [(833,p 0x2eb928388418420a2c518828c2),(833,a203),(1667,a204)] []) [(2,.conflictDup 0 3 3 5),(7,(dl 9999 [(1111,a205),(2222,a206)] [])),(8,(dl 9999 [(3333,a207),(3333,a208)] []))])),(7,(.branch false (dl 9996 [(952,a34),(238,a141),(476,p 0x172d2812938f2c518828c2)] []) [(2,(dl 10000 [(625,p 0xb96940949c78a41852082902),(1875,a30)] [])),(3,.conflictDup 3 5 5 7),(8,.conflictDup 4 7 7 9)])),(8,.conflictDup 5 7 8 10)])),(7,(.branch false (dl 9996 [(357,a209),(357,a210),(714,a134)] []) [(2,b48),(3,(.branch false (dl 10000 [(2000,a211),(1000,p 0x5cb4a0990730839439c834518828c2)] []) [(2,.conflictDup 0 3 3 5),(6,(dl 10000 [(3000,a206),(1000,p 0x5cb4a04a4e34518828c2)] [])),(8,(.advance 4 6 (.branch false b70 [(2,.conflictDup 1 4 7 10),(6,.conflictDup 3 6 6 8)])))])),(6,(.branch false (dl 9999 [(417,p 0x2e5a502d2712930f34618830c2),(833,a34),(208,a141)] []) [(2,(dl 10000 [(10000,p 0x94a42108)] [])),(3,(.advance 4 6 (.branch false (dl 9996 [(833,a142)] []) [(2,.conflictDup 1 3 3 5),(8,.conflictDup 4 7 7 9)]))),(8,.conflictDup 5 8 7 10)])),(8,(.branch false b71 [(2,b68),(3,.conflictDup 3 5 8 10),(6,.conflictDup 5 8 7 11)]))])),(8,b51)]))
private theorem t9_ok : checkTreeNode 12 83 8 [1,3,0,0,5,7,0,0,0,6,2] [] subLbs_12 t9 = true := by
  decide

private def t10 : CertTree := (.advance 9 11 (.branch false b72 [(2,b73),(3,(dl 9999 [(1111,a212),(1111,a213)] [])),(5,(.branch false b1 [(2,.conflictDup 0 3 4 6),(3,(.branch false b74 [(2,.conflictDup 0 3 3 5),(7,(.branch false b75 [(2,.conflictDup 1 3 3 5),(8,.conflictDup 3 7 7 11)])),(8,(.branch false (dl 9999 [(1111,p 0xb948388418420a2c518828c2)] []) [(2,.conflictDup 1 3 3 5),(7,.conflictDup 3 7 7 11)]))])),(7,(.branch false (dl 9997 [(769,a216),(769,a217)] []) [(2,.conflictDup 1 3 4 6),(3,.conflictDup 3 5 5 7),(8,.conflictDup 4 7 7 9)])),(8,.conflictDup 5 7 8 10)])),(7,(.branch false (dl 9999 [(833,a218),(417,a219),(417,p 0xa4a478c628b1c318818c2)] []) [(2,(.branch false (dl 9996 [(714,a220),(714,p 0x52523c63142908),(714,a221)] []) [(3,.conflictDup 3 5 6 8),(5,.conflictDup 4 6 6 8),(8,(dl 9996 [(714,p 0x44831478a41852082902),(714,a222),(714,a222)] []))])),(3,b76),(5,(.branch false (dl 9999 [(833,a224),(417,a34),(417,a225)] []) [(2,.conflictDup 0 3 4 6),(3,.conflictDup 3 6 5 8),(8,.conflictDup 5 8 7 10)])),(8,.conflictDup 6 8 8 10)])),(8,(.branch false (dl 10002 [(741,a155),(741,a156),(370,a157),(370,a226)] []) [(2,b77),(3,.conflictDup 3 5 8 10),(5,.conflictDup 4 6 8 10),(7,.conflictDup 6 8 8 11)]))]))
private theorem t10_ok : checkTreeNode 12 83 8 [1,3,0,0,5,0,7,0,0,6,2] [] subLbs_12 t10 = true := by
  decide

private def t11 : CertTree := (.branch false (dl 9996 [(357,a198),(357,p 0x2ebae990628f34618830c2),(714,a199)] []) [(2,(dl 10000 [(1000,p 0x175d344731468a41842082102),(1000,a46),(1000,a16)] [])),(3,(dl 9994 [(526,p 0x175d74c8314398834518828c2),(526,p 0xaa279a318a),(526,a111)] [])),(5,t9),(6,t10),(7,(.advance 9 11 (.branch false (dl 9999 [(333,a227),(667,a228),(333,p 0x172d282e990628f2c518828c2)] []) [(2,(dl 10000 [(500,a229),(1000,p 0xb96941544831468a41852082902)] [])),(3,(dl 9999 [(1111,a213),(1111,a230)] [])),(5,(.branch false (dl 9999 [(333,a134),(667,a231),(333,p 0xb96941724e610728f2c518828c2)] []) [(2,.conflictDup 0 3 4 6),(3,(.branch false (dl 9999 [(1111,a232)] []) [(2,.conflictDup 0 3 3 5),(6,(.branch false b75 [(2,.conflictDup 1 3 3 5),(8,.conflictDup 4 7 7 10)])),(8,.conflictDup 3 6 7 10)])),(6,(.branch false (dl 9999 [(333,a34),(667,a233),(333,a234)] []) [(2,.conflictDup 1 3 4 6),(3,(.branch false b41 [(2,.conflictDup 0 3 3 5),(8,.conflictDup 3 7 6 10)])),(8,.conflictDup 4 7 7 10)])),(8,(.branch false (dl 10004 [(385,a136),(385,p 0x1724e610728f2c518828c2),(769,p 0x1320e60e728d2c418820c2)] []) [(2,.conflictDup 1 3 4 6),(3,.conflictDup 3 6 7 11),(6,.conflictDup 4 7 7 11)]))])),(6,(.branch false b78 [(2,b79),(3,b80),(5,(.branch false b81 [(2,.conflictDup 0 3 4 6),(3,.conflictDup 3 6 5 8),(8,.conflictDup 4 7 7 10)])),(8,.conflictDup 6 8 8 10)])),(8,(dl 10004 [(937,a170),(313,a197),(625,p 0x2688e628d2c418820c2),(625,a226)] []))]))),(8,(dl 10000 [(1500,a235),(1000,a191),(500,p 0xbae88e628f2c518828c2)] []))])
private theorem t11_ok : checkTreeNode 12 83 7 [1,3,0,0,5,0,0,0,0,6,2] [] subLbs_12 t11 = true := by
  dsimp only [t11, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t9_ok, t10_ok]; decide

private def t12 : CertTree := (.branch false b46 [(2,.conflictDup 0 3 4 6),(3,(dl 10005 [(667,a132),(667,p 0x2ebaeb92730939439c834618830c2)] [])),(6,(dl 10005 [(667,a133),(667,p 0x2ebae5a0e250612828f34618830c2)] [])),(7,(.branch false (dl 10005 [(667,p 0x175c94a088e730b1c318818c2),(667,p 0x2eb96941724e612728f34618830c2)] []) [(2,.conflictDup 1 3 4 6),(3,(dl 10005 [(667,p 0x5d725282239cc1c318818c2),(667,p 0x175cb4a0b92730939439c834618830c2)] [])),(6,(dl 10005 [(667,p 0x2eb92940b1c318818c2),(667,p 0x175cb4a05a4e252612928f34618830c2)] [])),(8,(dl 10005 [(667,p 0x5cb52488e730b1c318818c2),(667,p 0x172d4916a41724e612728f34618830c2)] [])),(9,(.branch false b47 [(2,b48),(3,(dl 10005 [(667,p 0x1725282239cc1c318818c2),(667,a135)] [])),(6,(dl 10005 [(667,a34),(667,p 0x5cb4a05a4e252612928f34618830c2)] [])),(8,(.advance 9 11 (.advance 4 6 (.branch false b49 [(2,.conflictDup 0 3 7 9),(3,.conflictDup 3 5 8 10),(6,.conflictDup 6 8 8 11)]))))]))])),(8,(dl 9996 [(476,p 0x2e5a925d724e612728f34618830c2),(476,a137),(476,a138),(476,p 0x2e5a925511ce60e728d1c318818c2)] [])),(9,(.branch false (dl 10005 [(667,a139),(667,p 0x175d724e612728f34618830c2)] []) [(2,.conflictDup 1 3 4 6),(3,(dl 10005 [(667,p 0x2e9a239cc1c318818c2),(667,p 0xbaeb92730939439c834618830c2)] [])),(6,(dl 10005 [(667,a140),(667,p 0xbae5a0e250612828f34618830c2)] [])),(7,(.advance 9 11 (.branch false b47 [(2,b48),(3,(dl 9996 [(833,a135)] [])),(6,(.advance 4 6 (.branch false (dl 10000 [(625,a34),(625,a141)] []) [(2,.conflictDup 0 3 5 7),(3,(dl 10000 [(625,a36),(625,a142)] [])),(8,.conflictDup 4 8 7 11)]))),(8,(.advance 4 6 (.branch false b49 [(2,b50),(3,.conflictDup 3 5 8 10),(6,.conflictDup 5 7 7 9)])))]))),(8,b51)]))])
private theorem t12_ok : checkTreeNode 12 83 7 [1,3,0,0,5,6,0,0,0,0,2] [] subLbs_12 t12 = true := by
  decide

private def t13 : CertTree := (.branch false b60 [(2,(dl 10003 [(1429,p 0x2eb96941344831468a41842082102)] [])),(3,(dl 10003 [(1429,p 0x2eb96941344831431882c418820c2)] [])),(5,b61),(6,(dl 10003 [(1429,p 0x2eb96940949c890628d2c418820c2)] [])),(8,(dl 10003 [(1429,p 0x2e5a922d4826890628d2c418820c2)] [])),(9,(.branch false b62 [(2,(dl 9999 [(2222,a163),(1111,a164)] [])),(3,b63),(5,(.advance 9 11 (.branch false b64 [(2,.conflictDup 1 3 4 6),(3,b65),(6,(.branch false b66 [(2,(.branch false b67 [(3,.conflictDup 2 4 4 7),(8,.conflictDup 5 7 7 9)])),(3,.conflictDup 3 6 5 8),(8,.conflictDup 5 8 7 10)])),(8,(.branch false (dl 10003 [(1429,p 0x1320e610728d2c418820c2)] []) [(2,b68),(3,.conflictDup 3 5 7 9),(6,.conflictDup 5 8 7 11)]))]))),(6,(dl 10000 [(1000,a169),(1000,a153)] [])),(8,b69)]))])
private theorem t13_ok : checkTreeNode 12 83 7 [1,3,0,0,5,0,0,6,0,0,2] [] subLbs_12 t13 = true := by
  decide

private def t14 : CertTree := (.branch false (dl 9996 [(357,a126),(357,p 0xbaebae990628f34618830c2),(714,a127)] []) [(2,(dl 10006 [(278,p 0x5d75d74c831478c41862083102),(972,a128),(417,a129),(139,p 0x5d74513c63142908),(417,p 0x5d75d344831468a41852082902)] [])),(3,(dl 9994 [(526,a130),(526,p 0x2eaa279a318a),(526,p 0x5d75d344731439882c518828c2)] [])),(5,t12),(6,(.branch false b52 [(2,b53),(3,(dl 10009 [(303,a143),(758,a144),(152,p 0x2ebae4a0e447314398834518828c2)] [])),(5,b54),(7,b55),(8,(dl 9996 [(833,a146),(833,p 0x2e5a925ca41c890628f2c518828c2)] [])),(9,(.branch false b56 [(2,b57),(3,b58),(5,b1),(7,b59),(8,(.advance 9 11 (.branch false (dl 10005 [(667,a155),(667,a156),(667,a157)] []) [(2,(dl 10005 [(667,a158),(667,a159),(667,p 0x26420e3c73142908)] [])),(3,.conflictDup 3 5 8 10),(5,.conflictDup 4 6 8 10),(7,(dl 10005 [(667,a160),(667,a161),(667,a162)] []))])))]))])),(7,t13),(8,(.branch false (dl 10005 [(440,a171),(126,a172),(63,a173),(881,a174),(252,a175)] []) [(2,(dl 10005 [(440,a176),(126,a177),(63,a178),(881,a179),(252,a180)] [])),(3,(dl 10004 [(492,a181),(656,a182),(492,a183)] [])),(5,(dl 9996 [(714,a184),(952,a137),(238,p 0x5a9444739c2108)] [])),(6,(dl 10006 [(417,a185),(417,p 0x2e5a925c941c88e628f2c518828c2),(833,a146)] [])),(7,(dl 10005 [(440,a186),(126,a187),(63,a188),(881,a189),(252,a190)] [])),(9,(.branch false (dl 9996 [(294,a191),(147,a192),(1029,a193),(588,a194)] []) [(2,(dl 9996 [(294,p 0x44f3463142908),(147,p 0x5d544731478a41852082902),(1029,p 0x4cf3c63142908),(588,p 0x5d74c831478a41852082902)] [])),(3,.conflictDup 3 5 8 10),(5,.conflictDup 4 6 8 10),(6,(dl 10003 [(1333,p 0x942078c628b1c318818c2),(667,a195),(667,a196)] [])),(7,(dl 9996 [(294,p 0x3cd18c51618c6),(147,p 0x2a88e628f2c518828c2),(1029,p 0x1e78c628b1c318818c2),(588,a197)] []))]))])),(9,t11)])
private theorem t14_ok : checkTreeNode 12 83 6 [1,3,0,0,5,0,0,0,0,0,2] [] subLbs_12 t14 = true := by
  dsimp only [t14, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t11_ok, t12_ok, t13_ok]; decide

private def t15 : CertTree := (.branch false (dl 10002 [(1667,a279),(1667,a313)] []) [(2,.conflictDup 0 3 5 7),(4,(.branch false b105 [(2,.conflictDup 0 4 3 6),(7,(.branch false (dl 10002 [(1667,a314)] []) [(2,.conflictDup 1 4 3 6),(8,.conflictDup 3 7 7 11)])),(8,.conflictDup 3 5 8 10)])),(7,(.branch false b106 [(2,.conflictDup 1 3 5 7),(4,(.branch false b34 [(2,.conflictDup 0 4 3 6),(8,.conflictDup 3 8 5 10)])),(8,.conflictDup 6 8 8 11)])),(8,(.branch false (dl 10002 [(1667,a285),(1667,p 0x2a420e21061e314824418820c2)] []) [(2,.conflictDup 1 3 5 7),(4,.conflictDup 4 6 8 10),(7,b107)]))])
private theorem t15_ok : checkTreeNode 12 83 10 [1,3,0,7,0,5,9,0,0,6,2] [] subLbs_12 t15 = true := by
  decide

private def t16 : CertTree := (.branch false (dl 10002 [(1667,a311),(1667,a56)] []) [(2,(dl 10002 [(1667,a311),(1667,p 0x1755120e61e3148)] [])),(4,(.branch false (dl 10002 [(1667,a114),(1667,p 0x5d544839839ca24418820c2)] []) [(2,.conflictDup 0 4 3 6),(6,(.branch false b105 [(2,.conflictDup 1 4 3 6),(7,.conflictDup 3 6 6 8),(8,(.branch false (dl 10002 [(1667,p 0x54841c420c24418820c2)] []) [(2,.conflictDup 0 3 3 5),(7,.conflictDup 3 7 7 11)]))])),(7,(.branch false (dl 10002 [(833,a211),(833,a297),(417,a242)] []) [(2,.conflictDup 1 4 3 6),(6,.conflictDup 3 5 5 7),(8,.conflictDup 3 6 7 9)])),(8,.conflictDup 3 5 8 10)])),(6,t15),(7,(.branch false b31 [(2,b32),(4,(.branch false b108 [(2,.conflictDup 0 4 3 6),(6,(.branch false b34 [(2,.conflictDup 1 4 3 6),(8,.conflictDup 6 8 8 11)])),(8,.conflictDup 3 5 8 10)])),(6,(.branch false b106 [(2,.conflictDup 0 3 5 7),(4,(.branch false b34 [(2,.conflictDup 0 4 3 6),(8,.conflictDup 3 8 5 10)])),(8,.conflictDup 6 8 8 11)])),(8,b36)])),(8,(.branch false b109 [(2,.conflictDup 2 4 8 11),(4,.conflictDup 4 6 8 10),(6,.conflictDup 5 7 8 10),(7,b110)]))])
private theorem t16_ok : checkTreeNode 12 83 9 [1,3,0,7,0,5,0,0,0,6,2] [] subLbs_12 t16 = true := by
  dsimp only [t16, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t15_ok]; decide

private def t17 : CertTree := (.advance 9 11 t16)
private theorem t17_ok : checkTreeNode 12 83 8 [1,3,0,7,0,5,0,0,0,6,2] [] subLbs_12 t17 = true := by
  dsimp only [t17, checkTreeNode]; rw [t16_ok]; decide

private def t18 : CertTree := (.branch false (dl 10000 [(1000,a326),(1000,p 0xb92941120e60e728d24318818c2)] []) [(2,b48),(3,(.branch false (dl 10008 [(556,a297),(1111,a211),(556,a323)] []) [(2,(dl 10007 [(556,a29),(1111,a211),(556,a325)] [])),(6,(.advance 4 6 (.branch false (dl 9996 [(833,p 0xb96940b49c4a4c34618830c2)] []) [(2,.conflictDup 0 3 3 5),(8,.conflictDup 3 7 6 9)]))),(8,.conflictDup 3 5 8 10)])),(6,(.branch false b112 [(2,.conflictDup 0 3 5 7),(3,(.advance 4 6 (.branch false b114 [(2,.conflictDup 2 5 4 8),(8,.conflictDup 4 7 7 9)]))),(8,.conflictDup 6 8 8 11)])),(8,(.branch false b87 [(2,b68),(3,.conflictDup 3 5 8 11),(6,.conflictDup 5 8 7 10)]))])
private theorem t18_ok : checkTreeNode 12 83 10 [1,3,0,0,7,5,0,9,0,6,2] [] subLbs_12 t18 = true := by
  decide

private def t19 : CertTree := (.branch false (dl 10000 [(1000,a316),(1000,a57)] []) [(2,.conflictDup 1 3 4 6),(3,(.branch false (dl 10005 [(435,a317),(435,a247),(1304,a114),(435,a318)] []) [(2,(dl 10004 [(435,a319),(435,p 0xbaeb92730839439c8),(1304,a114),(435,a320)] [])),(6,(.branch false (dl 10000 [(1000,a321),(1000,a204),(500,p 0x5d72d07128308414420834618830c2)] []) [(2,.conflictDup 0 5 3 7),(7,.conflictDup 3 6 6 8),(8,(dl 10000 [(2500,a322),(2500,a208)] []))])),(7,(.branch false (dl 9995 [(526,a323),(1579,a211),(526,a324)] []) [(2,(dl 9995 [(526,a325),(1579,a211),(526,a29)] [])),(6,.conflictDup 3 5 5 7),(8,.conflictDup 3 6 7 9)])),(8,.conflictDup 3 5 8 10)])),(6,(.branch false b12 [(2,.conflictDup 0 3 5 7),(3,(.branch false b10 [(2,.conflictDup 1 5 3 7),(7,(.advance 4 6 (.branch false b111 [(2,.conflictDup 0 3 3 5),(8,.conflictDup 4 8 7 11)]))),(8,.conflictDup 3 5 8 10)])),(7,(.branch false b112 [(2,.conflictDup 1 3 5 7),(3,(.advance 4 6 (.branch false b111 [(2,.conflictDup 2 5 4 8),(8,.conflictDup 3 7 6 9)]))),(8,.conflictDup 4 7 7 9)])),(8,b113)])),(7,t18),(8,b51)])
private theorem t19_ok : checkTreeNode 12 83 9 [1,3,0,0,7,5,0,0,0,6,2] [] subLbs_12 t19 = true := by
  dsimp only [t19, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t18_ok]; decide

private def t20 : CertTree := (.advance 9 11 t19)
private theorem t20_ok : checkTreeNode 12 83 8 [1,3,0,0,7,5,0,0,0,6,2] [] subLbs_12 t20 = true := by
  dsimp only [t20, checkTreeNode]; rw [t19_ok]; decide

private def t21 : CertTree := (.branch false (dl 10003 [(1111,a239),(556,a329),(1667,a279)] []) [(2,(dl 10003 [(1111,a63),(556,a330),(1667,a279)] [])),(4,(.branch false (dl 10002 [(1667,a281),(3333,a204)] []) [(2,.conflictDup 0 4 3 6),(7,(.advance 5 7 (.branch false b114 [(2,.conflictDup 2 4 4 7),(8,.conflictDup 3 8 5 10)]))),(8,.conflictDup 3 5 8 11)])),(7,(.branch false (dl 10008 [(278,a331),(556,a332),(417,a333)] []) [(2,(dl 10001 [(1333,p 0x1725281e3148),(667,p 0x2e5a5025271e3148)] [])),(4,(.advance 5 7 (.branch false b114 [(2,.conflictDup 1 4 3 6),(8,.conflictDup 4 7 7 9)]))),(8,.conflictDup 6 8 8 10)])),(8,(.branch false (dl 10003 [(1111,a284),(556,a293),(1667,a285)] []) [(2,(dl 10003 [(1111,a286),(556,p 0x2e4a0e21061e3148),(1667,a285)] [])),(4,.conflictDup 4 6 8 10),(7,.conflictDup 6 8 8 11)]))])
private theorem t21_ok : checkTreeNode 12 83 10 [1,3,0,9,0,5,7,0,0,6,2] [] subLbs_12 t21 = true := by
  decide

private def t22 : CertTree := (.branch false b12 [(2,.conflictDup 0 3 4 6),(3,(.branch false b10 [(2,.conflictDup 1 4 3 6),(7,(.advance 5 7 (.branch false b111 [(2,.conflictDup 2 5 4 8),(8,.conflictDup 3 8 5 10)]))),(8,.conflictDup 3 5 8 11)])),(7,(.branch false b112 [(2,.conflictDup 1 3 4 6),(3,(.advance 5 7 (.branch false b111 [(2,.conflictDup 0 6 3 8),(8,.conflictDup 4 8 7 11)]))),(8,.conflictDup 4 7 7 9)])),(8,b113)])
private theorem t22_ok : checkTreeNode 12 83 10 [1,3,0,0,9,5,7,0,0,6,2] [] subLbs_12 t22 = true := by
  decide

private def t23 : CertTree := (.branch false b115 [(2,.conflictDup 1 3 5 7),(3,t21),(4,t22),(7,(.branch false (dl 9996 [(714,a334),(357,a288),(357,a289)] []) [(2,(dl 9999 [(1111,p 0x2e5a5025271e68841842082102),(2222,p 0x25291a2108)] [])),(3,(.branch false (dl 10008 [(556,a332),(278,a331),(417,a333)] []) [(2,.conflictDup 2 4 5 8),(4,.conflictDup 3 5 5 8),(8,b116)])),(4,(.branch false (dl 10000 [(476,a249),(317,a34),(635,a248)] []) [(2,.conflictDup 0 3 4 6),(3,.conflictDup 3 5 5 8),(8,(dl 10000 [(476,p 0x91c318818c2),(317,a335),(635,p 0x1134618830c2)] []))])),(8,.conflictDup 6 8 8 10)])),(8,(.branch false (dl 9999 [(1212,a290),(1515,a272),(303,a271),(606,p 0x42103491c318818c2)] []) [(2,(dl 9999 [(1212,a292),(1515,a272),(303,a274),(606,p 0x21081a2108)] [])),(3,(.branch false (dl 9999 [(1333,a293),(667,p 0x8420314a1c318818c2)] []) [(2,.conflictDup 0 3 8 10),(4,(.advance 5 7 (.branch false (dl 9999 [(1333,a336),(667,p 0x42101c318818c2)] []) [(2,.conflictDup 1 4 3 6),(7,(.branch false b117 [(2,.conflictDup 1 8 3 11)]))]))),(7,(dl 9999 [(1333,a287),(667,a294)] []))])),(4,.conflictDup 4 6 8 10),(7,.conflictDup 6 8 8 11)]))])
private theorem t23_ok : checkTreeNode 12 83 9 [1,3,0,0,0,5,7,0,0,6,2] [] subLbs_12 t23 = true := by
  dsimp only [t23, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t21_ok, t22_ok]; decide

private def t24 : CertTree := (.advance 9 11 t23)
private theorem t24_ok : checkTreeNode 12 83 8 [1,3,0,0,0,5,7,0,0,6,2] [] subLbs_12 t24 = true := by
  dsimp only [t24, checkTreeNode]; rw [t23_ok]; decide

private def t25 : CertTree := (.branch false b31 [(2,b32),(4,(.branch false b108 [(2,.conflictDup 0 4 3 6),(6,(.branch false b34 [(2,.conflictDup 1 4 3 6),(8,.conflictDup 3 7 5 9)])),(8,.conflictDup 3 6 7 10)])),(6,(.branch false b106 [(2,.conflictDup 0 3 5 7),(4,(.branch false b34 [(2,.conflictDup 0 4 3 6),(8,.conflictDup 3 8 5 11)])),(8,.conflictDup 6 8 8 10)])),(8,b36)])
private theorem t25_ok : checkTreeNode 12 83 10 [1,3,0,9,0,5,0,7,0,6,2] [] subLbs_12 t25 = true := by
  decide

private def t26 : CertTree := (.branch false b94 [(2,b118),(3,t25),(4,(.branch false b64 [(2,.conflictDup 0 3 4 6),(3,(.branch false b108 [(2,.conflictDup 1 4 3 6),(6,(.branch false b119 [(2,.conflictDup 0 5 3 7),(8,.conflictDup 3 7 5 9)])),(8,.conflictDup 3 6 7 10)])),(6,(.branch false b66 [(2,.conflictDup 1 3 4 6),(3,(.branch false b119 [(2,.conflictDup 1 5 3 7),(8,.conflictDup 3 8 5 11)])),(8,.conflictDup 4 7 7 10)])),(8,(dl 10002 [(1667,p 0x1320e60e728d24418820c2)] []))])),(6,(.branch false (dl 9991 [(256,a289),(769,a300),(256,a337),(256,a338)] []) [(2,.conflictDup 0 3 5 7),(3,(.branch false (dl 10003 [(417,a333),(833,a65)] []) [(2,.conflictDup 1 3 5 7),(4,.conflictDup 3 5 5 8),(8,(dl 10003 [(417,a339),(833,a287)] []))])),(4,(.branch false (dl 9997 [(370,a249),(741,a299),(370,p 0x2e5a502d2716931134618830c2)] []) [(2,.conflictDup 0 3 4 6),(3,.conflictDup 3 5 5 8),(8,.conflictDup 4 7 7 10)])),(8,.conflictDup 6 8 8 10)])),(8,b96)])
private theorem t26_ok : checkTreeNode 12 83 9 [1,3,0,0,0,5,0,7,0,6,2] [] subLbs_12 t26 = true := by
  dsimp only [t26, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t25_ok]; decide

private def t27 : CertTree := (.advance 9 11 t26)
private theorem t27_ok : checkTreeNode 12 83 8 [1,3,0,0,0,5,0,7,0,6,2] [] subLbs_12 t27 = true := by
  dsimp only [t27, checkTreeNode]; rw [t26_ok]; decide

private def t28 : CertTree := (.branch false b4 [(2,(dl 9999 [(1111,a54),(1111,a73),(1111,a310)] [])),(3,t17),(4,t20),(6,t24),(7,t27),(8,(dl 9999 [(1111,a301),(1111,a309),(1111,a308)] []))])
private theorem t28_ok : checkTreeNode 12 83 7 [1,3,0,0,0,5,0,0,0,6,2] [] subLbs_12 t28 = true := by
  dsimp only [t28, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t17_ok, t20_ok, t24_ok, t27_ok]; decide

private def t29 : CertTree := (.branch false b88 [(2,.conflictDup 0 3 5 7),(3,(dl 10002 [(1667,p 0x2ebaa4a0e21061e394824418820c2)] [])),(4,(dl 10000 [(2500,p 0x175d3210710830d24318818c2)] [])),(7,(dl 9996 [(588,a252),(294,p 0x2e4a523491c318818c2),(294,p 0x2eb96940949c4a4c44d24418820c2),(294,a253)] [])),(8,(.branch false (dl 9999 [(667,a254),(667,a255),(444,a256),(222,a257),(444,a258)] []) [(2,.conflictDup 1 3 5 7),(3,(dl 10003 [(1111,a259),(556,a260),(1111,a261)] [])),(4,(dl 10008 [(909,a262),(455,a263),(455,a264),(455,a265)] [])),(7,(dl 9999 [(667,a266),(667,a267),(444,a256),(222,a268),(444,a269)] [])),(9,(.branch false (dl 10000 [(1333,a270),(667,a271),(667,a272)] []) [(2,(dl 10000 [(1333,a273),(667,a274),(667,a272)] [])),(3,b89),(4,(dl 9999 [(1333,p 0x15250710830d24418820c2),(667,p 0x990838b1c318818c2),(667,a196)] [])),(7,.conflictDup 6 8 8 10)]))])),(9,(.branch false (dl 10000 [(1000,a59),(1000,a277)] []) [(2,.conflictDup 1 3 5 7),(3,(.advance 9 11 (.branch false (dl 9997 [(833,a278),(833,a239),(1667,a279)] []) [(2,(dl 9997 [(833,a280),(833,a63),(1667,a279)] [])),(4,(dl 9997 [(833,p 0x1754941c420c24418820c2),(833,a281),(1667,a204)] [])),(7,(dl 10008 [(968,a282),(323,a283)] [])),(8,(.advance 5 7 (.branch false (dl 9997 [(833,a275),(833,a284),(1667,a285)] []) [(2,(dl 9997 [(833,p 0x2a4a0e21061e3148),(833,a286),(1667,a285)] [])),(4,.conflictDup 4 6 8 10),(7,(dl 9997 [(833,a287),(833,a287),(1667,a276)] []))])))]))),(4,b12),(7,(dl 9996 [(612,p 0x5ca4a04a4e3cd24418820c2),(204,a288),(408,p 0xb96940949c4a4c44f24418820c2),(408,a289)] [])),(8,(.advance 9 11 (.branch false b90 [(2,b91),(3,(.advance 5 7 (.branch false b92 [(2,.conflictDup 1 3 8 10),(4,.conflictDup 4 6 8 11),(7,(dl 9999 [(1111,a287),(1111,a294)] []))]))),(4,.conflictDup 4 6 8 10),(7,(dl 9999 [(2222,a272),(1111,a295),(1111,p 0x3491c318818c2)] []))])))]))])
private theorem t29_ok : checkTreeNode 12 83 7 [1,3,0,0,0,5,6,0,0,0,2] [] subLbs_12 t29 = true := by
  decide

private def t30 : CertTree := (.branch false (dl 9994 [(667,a131),(333,p 0x5d75d724e610728f34618830c2),(333,p 0x5d75d728e612728f34618830c2)] []) [(2,.conflictDup 0 3 4 6),(3,(dl 9994 [(667,a132),(333,p 0x2ebaeb92730839439c834618830c2),(333,p 0x2ebaeb94730939439c834618830c2)] [])),(6,(dl 9994 [(667,a133),(333,p 0x2ebae5a0e250610828f34618830c2),(333,p 0x2ebae5a0e290612828f34618830c2)] [])),(7,(.branch false b61 [(2,.conflictDup 1 3 4 6),(3,(dl 10003 [(1429,p 0xbae5a504c839841ca2c418820c2)] [])),(6,(dl 10003 [(1429,p 0x5d72d2812938d2c418820c2)] [])),(8,(dl 10003 [(1429,p 0x172d4916a41320e610728d2c418820c2)] [])),(9,(.branch false b64 [(2,(dl 10003 [(1429,a168),(1429,a241),(1429,a211)] [])),(3,(dl 9997 [(833,a242),(1667,a206)] [])),(6,(dl 9996 [(714,p 0x5cb4a05a4e2d2614929134618830c2)] [])),(8,(.advance 9 11 (.advance 4 6 (.branch false b87 [(2,.conflictDup 0 3 7 9),(3,(.branch false (dl 9999 [(909,a245),(909,p 0x4c839839ca2c418820c2)] []) [(2,.conflictDup 1 3 7 9),(6,.conflictDup 3 5 5 7)])),(6,.conflictDup 5 8 7 10)]))))]))])),(8,(dl 9996 [(476,a246),(476,a137),(952,a138)] [])),(9,(.branch false (dl 9994 [(667,a139),(333,a200),(333,p 0x175d728e612728f34618830c2)] []) [(2,.conflictDup 1 3 4 6),(3,(dl 9996 [(833,a247),(833,a114),(833,a206)] [])),(6,(dl 10005 [(667,p 0xbae5a0e290612828f34618830c2),(667,a23)] [])),(7,(.advance 9 11 (.branch false (dl 9994 [(667,a134),(333,a210),(333,p 0xb96941728e612728f34618830c2)] []) [(2,b48),(3,(dl 9997 [(1667,a206),(833,a242)] [])),(6,(dl 10008 [(556,a248),(556,a249),(556,a250)] [])),(8,(.advance 4 6 (.branch false b87 [(2,b50),(3,.conflictDup 3 5 7 9),(6,.conflictDup 5 8 7 10)])))]))),(8,b51)]))])
private theorem t30_ok : checkTreeNode 12 83 7 [1,3,0,0,6,5,0,0,0,0,2] [] subLbs_12 t30 = true := by
  decide

private def t31 : CertTree := (.branch false b97 [(2,(dl 10000 [(1250,a304),(1250,p 0x5a9444f1ce61a2108)] [])),(3,(.branch false b85 [(2,(dl 10003 [(1429,p 0x5cb524ba641cc3c72902946)] [])),(4,(dl 10003 [(1429,p 0x172d492e990730739439c82c418820c2)] [])),(6,b98),(7,(dl 10003 [(1429,p 0x172d4916a41320e61e39482c418820c2)] [])),(9,(.branch false b86 [(2,.conflictDup 2 4 8 11),(4,.conflictDup 4 6 8 10),(6,.conflictDup 5 7 8 10),(7,b36)]))])),(4,(dl 10008 [(556,a137),(556,p 0x172d492678e730d1c318818c2),(556,p 0x2e5a925d72ce612728f34618830c2)] [])),(6,(.branch false (dl 10000 [(250,a305),(1000,a254),(250,a256),(250,a306),(500,a255)] []) [(2,.conflictDup 0 3 5 7),(3,b99),(4,(dl 10000 [(690,a307),(690,a262),(172,p 0x16a5084202108),(517,a265)] [])),(7,(dl 10000 [(250,p 0x2e5a923cd24318818c2),(1000,a266),(250,a256),(250,a268),(500,a267)] [])),(9,(.branch false b100 [(2,.conflictDup 1 3 5 7),(3,(.advance 9 11 (.branch false b101 [(2,.conflictDup 1 3 8 10),(4,.conflictDup 4 6 8 11),(7,b102)]))),(4,.conflictDup 4 6 8 10),(7,.conflictDup 6 8 8 11)]))])),(7,b103),(9,b104)])
private theorem t31_ok : checkTreeNode 12 83 7 [1,3,0,0,0,5,0,0,6,0,2] [] subLbs_12 t31 = true := by
  decide

private def t32 : CertTree := (.branch false b82 [(2,b83),(3,(.branch false b20 [(2,(dl 10003 [(1429,p 0xbaeba641cc3c72902946)] [])),(4,(dl 10003 [(1429,p 0x2ebae990730739439c82c418820c2)] [])),(6,b84),(7,(dl 10003 [(1429,p 0x2eb96941320e61e39482c418820c2)] [])),(8,b85),(9,(.branch false b23 [(2,b24),(4,(dl 9997 [(1667,a206),(833,p 0xbaeb92730839441c834618830c2)] [])),(6,(dl 9999 [(110,a237),(220,a238),(549,a239),(879,a240)] [])),(7,(dl 10005 [(909,a116),(130,p 0xb9694172ce626414834618828c2),(260,p 0xb96941728e622414834618830c2)] [])),(8,(.advance 9 11 (.branch false b86 [(2,(dl 9999 [(3333,p 0x4511ce61a2948)] [])),(4,.conflictDup 4 6 8 10),(6,.conflictDup 5 7 8 10),(7,b36)])))]))])),(4,t30),(6,t29),(7,(.branch false b93 [(2,(dl 10003 [(1429,p 0x2eb96941320e62268a41842082102)] [])),(3,(dl 10003 [(1429,p 0x2eb96941320e62231482c418820c2)] [])),(4,b61),(6,(dl 10003 [(1429,p 0x175cb4a04a4e44d2c418820c2)] [])),(8,(dl 10003 [(1429,p 0x2e5a922d482641cc44d2c418820c2)] [])),(9,(.branch false b94 [(2,(dl 9997 [(1538,a296),(769,p 0x1294911ce61a2108)] [])),(3,b95),(4,(.advance 9 11 (.branch false b64 [(2,.conflictDup 1 3 4 6),(3,(dl 10003 [(833,a297),(278,a298),(139,a242)] [])),(6,(dl 9996 [(476,a299),(476,a248),(476,a249)] [])),(8,(dl 9996 [(833,a243),(833,p 0x1320e610728d24418820c2)] []))]))),(6,(dl 9991 [(517,a289),(172,a288),(1034,a300)] [])),(8,b96)]))])),(8,t31),(9,t28)])
private theorem t32_ok : checkTreeNode 12 83 6 [1,3,0,0,0,5,0,0,0,0,2] [] subLbs_12 t32 = true := by
  dsimp only [t32, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t28_ok, t29_ok, t30_ok, t31_ok]; decide

private def t33 : CertTree := (.branch false (dl 9996 [(476,a239),(476,a412),(476,a278),(476,a238)] []) [(2,(dl 10000 [(1000,a63),(1000,a280)] [])),(4,(.branch false (dl 10005 [(667,a281),(667,a403)] []) [(2,(dl 10005 [(667,a413),(667,p 0x2eb968389418420a)] [])),(7,(.advance 5 7 (.branch false b41 [(2,.conflictDup 0 4 3 6),(8,.conflictDup 3 8 5 10)]))),(8,.conflictDup 4 6 8 10)])),(7,(.branch false (dl 10000 [(333,a331),(667,a405),(333,a282)] []) [(2,.conflictDup 0 3 6 8),(4,(.advance 5 7 (.branch false (dl 9999 [(417,a406),(833,a404)] []) [(2,.conflictDup 2 5 4 8),(8,.conflictDup 4 7 7 9)]))),(8,(dl 10000 [(333,a287),(667,a407),(333,a287)] []))])),(8,(.branch false b101 [(2,b128),(4,.conflictDup 4 6 8 11),(7,.conflictDup 6 8 8 10)]))])
private theorem t33_ok : checkTreeNode 12 83 10 [1,3,0,9,0,7,5,0,0,6,2] [] subLbs_12 t33 = true := by
  decide

private def t34 : CertTree := (.branch false (dl 10008 [(556,a410),(278,a327),(556,a411),(278,a277)] []) [(2,.conflictDup 1 3 5 7),(3,t33),(4,(.branch false b1 [(2,(dl 9999 [(3333,a202),(3333,a201)] [])),(3,(.branch false b125 [(2,.conflictDup 2 4 4 7),(7,.conflictDup 4 6 6 8),(8,.conflictDup 3 5 8 11)])),(7,(.branch false b126 [(2,.conflictDup 0 3 6 8),(3,(.advance 5 7 (.branch false b127 [(2,.conflictDup 1 4 3 6),(8,.conflictDup 4 8 7 11)]))),(8,.conflictDup 4 7 7 9)])),(8,.conflictDup 4 6 8 10)])),(7,(.branch false b129 [(2,.conflictDup 0 3 6 8),(3,(.branch false b130 [(2,.conflictDup 2 4 5 8),(4,.conflictDup 3 5 5 8),(8,b107)])),(4,(.branch false b131 [(2,.conflictDup 1 3 6 8),(3,.conflictDup 3 5 5 8),(8,.conflictDup 4 8 6 10)])),(8,(dl 10002 [(1667,a295)] []))])),(8,(.branch false (dl 9999 [(1111,a69),(1111,a290),(1111,a272)] []) [(2,(dl 9999 [(1111,p 0x1121071a2908),(1111,a292),(1111,a272)] [])),(3,(.branch false b132 [(2,.conflictDup 0 3 8 10),(4,(.advance 5 7 (.branch false b133 [(2,.conflictDup 2 4 4 7),(7,.conflictDup 4 6 6 8)]))),(7,(dl 9999 [(1111,p 0x1a29481c318818c2),(1111,a287)] []))])),(4,.conflictDup 4 6 8 11),(7,.conflictDup 6 8 8 10)]))])
private theorem t34_ok : checkTreeNode 12 83 9 [1,3,0,0,0,7,5,0,0,6,2] [] subLbs_12 t34 = true := by
  dsimp only [t34, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t33_ok]; decide

private def t35 : CertTree := (.advance 9 11 t34)
private theorem t35_ok : checkTreeNode 12 83 8 [1,3,0,0,0,7,5,0,0,6,2] [] subLbs_12 t35 = true := by
  dsimp only [t35, checkTreeNode]; rw [t34_ok]; decide

private def t36 : CertTree := (.advance 9 11 (.branch false b38 [(2,b39),(4,(.branch false (dl 10008 [(556,a396),(556,a213),(556,a397)] []) [(2,(dl 10008 [(556,a398),(556,a213),(556,a399)] [])),(5,(.branch false b121 [(2,.conflictDup 0 5 3 7),(7,.conflictDup 3 6 5 8),(8,.conflictDup 4 6 8 11)])),(7,(dl 10008 [(556,a402),(556,a213),(556,a223)] [])),(8,.conflictDup 3 5 8 10)])),(5,(.branch false b26 [(2,.conflictDup 0 3 5 7),(4,(.branch false (dl 9999 [(741,a400),(370,a403)] []) [(2,.conflictDup 1 5 3 7),(7,(.branch false (dl 10008 [(556,a215),(556,a404)] []) [(2,.conflictDup 0 6 3 8),(8,.conflictDup 3 7 7 11)])),(8,.conflictDup 3 5 8 10)])),(7,(.branch false b122 [(2,.conflictDup 1 3 5 7),(4,(.branch false b123 [(2,.conflictDup 1 6 3 8),(8,.conflictDup 3 8 5 10)])),(8,(dl 9999 [(833,a407),(417,p 0x1e294824418820c2)] []))])),(8,(.branch false b120 [(2,.conflictDup 1 3 5 7),(4,.conflictDup 3 5 8 11),(7,.conflictDup 6 8 8 10)]))])),(7,(dl 9999 [(833,a408),(417,p 0x5c94a089e294824418820c2)] [])),(8,(.branch false b43 [(2,.conflictDup 2 4 8 11),(4,.conflictDup 3 5 8 11),(5,.conflictDup 5 7 8 10),(7,.conflictDup 6 8 8 10)]))]))
private theorem t36_ok : checkTreeNode 12 83 8 [1,3,0,7,0,0,5,0,0,6,2] [] subLbs_12 t36 = true := by
  decide

private def t37 : CertTree := (.advance 9 11 (.branch false b72 [(2,b73),(3,(.branch false b124 [(2,(dl 9999 [(1111,a213),(1111,p 0xbae520e4483143988)] [])),(5,(.branch false b74 [(2,.conflictDup 0 5 3 7),(7,.conflictDup 3 6 5 8),(8,.conflictDup 4 6 8 10)])),(7,(dl 9999 [(1111,a213),(1111,a409)] [])),(8,.conflictDup 3 5 8 10)])),(5,(.branch false b1 [(2,.conflictDup 0 3 5 7),(3,(.branch false b125 [(2,.conflictDup 1 5 3 7),(7,.conflictDup 4 6 6 8),(8,.conflictDup 3 5 8 10)])),(7,(.branch false b126 [(2,.conflictDup 1 3 5 7),(3,(.branch false b127 [(2,.conflictDup 0 4 3 6),(8,.conflictDup 3 8 5 10)])),(8,.conflictDup 4 7 7 9)])),(8,.conflictDup 4 6 8 10)])),(7,b59),(8,(.branch false (dl 10003 [(1333,a156),(667,a195)] []) [(2,(dl 10003 [(2000,a159),(667,p 0x2e5a0e44731468a41852082902)] [])),(3,.conflictDup 3 5 8 11),(5,.conflictDup 5 7 8 10),(7,.conflictDup 6 8 8 10)]))]))
private theorem t37_ok : checkTreeNode 12 83 8 [1,3,0,0,7,0,5,0,0,6,2] [] subLbs_12 t37 = true := by
  decide

private def t38 : CertTree := (.branch false (dl 10008 [(556,a392),(278,a393),(556,a394),(278,a395)] []) [(2,(dl 10000 [(1000,p 0x1744841c79a2908),(1000,p 0x175c941c89e68a41842082102),(1000,a96)] [])),(3,t36),(4,t37),(5,t35),(7,(dl 10000 [(741,a414),(370,p 0x1729281293913cd24418820c2),(370,p 0x12948f3491c318818c2)] [])),(8,(.advance 9 11 (.branch false b134 [(2,.conflictDup 0 3 8 10),(3,(.branch false b135 [(2,.conflictDup 1 3 8 10),(4,(.branch false (dl 9997 [(769,p 0x1321071e318a24318818c2),(769,a415)] []) [(2,.conflictDup 0 3 8 11),(5,(.branch false (dl 9997 [(769,a322),(769,a416)] []) [(2,.conflictDup 0 5 3 7),(7,.conflictDup 3 7 5 9)])),(7,(dl 9997 [(769,p 0x1e318a24318818c2),(769,p 0x4c731439882c518828c2)] []))])),(5,.conflictDup 5 7 8 11),(7,.conflictDup 6 8 8 11)])),(4,b136),(5,(dl 9999 [(3333,p 0x26420e34b1c318818c2)] [])),(7,(dl 9999 [(3333,a417)] []))])))])
private theorem t38_ok : checkTreeNode 12 83 7 [1,3,0,0,0,0,5,0,0,6,2] [] subLbs_12 t38 = true := by
  dsimp only [t38, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t35_ok, t36_ok, t37_ok]; decide

private def t39 : CertTree := (.branch false (dl 9991 [(508,a251),(678,a351),(169,p 0x5d75cb41c5a0c4d13c618830c2),(339,p 0x5d74c941c420c3cd24418820c2),(339,a352)] []) [(2,.conflictDup 0 3 5 7),(3,(dl 10008 [(698,p 0x2ebaa4a0e21061e314824418820c2),(233,p 0x2ebae5a0e2d062641483c618830c2),(465,p 0x2eba64a0e21061e314824418820c2),(465,p 0x5c94a4294a)] [])),(4,(dl 9997 [(526,p 0x2ebae5a0e2d061282913c618830c2),(1053,a145)] [])),(7,(dl 9991 [(508,a252),(678,p 0xbae4a503cb24318818c2),(169,a253),(339,p 0x175c94a04a4e3cd24418820c2),(339,a352)] [])),(8,(.branch false (dl 9999 [(667,a254),(444,a258),(444,a256),(667,a255),(222,a257)] []) [(2,.conflictDup 1 3 5 7),(3,(dl 10003 [(1111,a261),(1111,a259),(556,a260)] [])),(4,(dl 10008 [(455,a264),(455,a263),(909,a262),(455,a265)] [])),(7,(dl 9999 [(667,a266),(444,a269),(444,a256),(667,a267),(222,a268)] [])),(9,(.branch false b100 [(2,(dl 10000 [(1333,a273),(667,a272),(667,a274)] [])),(3,b89),(4,.conflictDup 4 6 8 10),(7,(dl 10000 [(1333,a295),(667,a272),(667,p 0x3cb1c318818c2)] []))]))])),(9,(.branch false (dl 9991 [(508,a277),(678,p 0x174c841c420c3cb24318818c2),(169,p 0x175cb41c5a0c4d13c618830c2),(339,p 0x174c941c420c3cd24418820c2),(339,a353)] []) [(2,.conflictDup 1 3 5 7),(3,(.advance 9 11 (.branch false (dl 10002 [(1667,a354),(1667,a279)] []) [(2,(dl 10002 [(1667,p 0xba64a0e21061e3148),(1667,a279)] [])),(4,(dl 10002 [(1667,a343),(1667,a204)] [])),(7,(dl 9999 [(891,a355),(198,a283),(297,p 0x5cb4a05a4e25262239482c418820c2)] [])),(8,(.advance 5 7 (.branch false (dl 10002 [(1667,a356),(1667,a285)] []) [(2,(dl 10002 [(1667,p 0x264a0e21061e3148),(1667,a285)] [])),(4,(.branch false (dl 10002 [(1667,p 0x4c941c420c24418820c2)] []) [(2,.conflictDup 0 3 8 10),(7,.conflictDup 4 6 6 8)])),(7,.conflictDup 6 8 8 10)])))]))),(4,(dl 9997 [(526,p 0xbae5a0e2d061282913c618830c2),(1053,a23)] [])),(7,(dl 9999 [(909,a357),(909,p 0x25291648e18c4),(1818,a68)] [])),(8,(.advance 9 11 (.branch false b90 [(2,b91),(3,(.advance 5 7 (.branch false b92 [(2,.conflictDup 1 3 8 10),(4,(.branch false (dl 9999 [(1111,a336),(1111,a207)] []) [(2,.conflictDup 2 4 4 7),(7,.conflictDup 4 6 6 8)])),(7,.conflictDup 6 8 8 11)]))),(4,b113),(7,.conflictDup 6 8 8 10)])))]))])
private theorem t39_ok : checkTreeNode 12 83 7 [1,3,0,0,0,6,5,0,0,0,2] [] subLbs_12 t39 = true := by
  decide

private def t40 : CertTree := (.branch false (dl 10000 [(114,a359),(227,a360),(341,a361),(341,a362),(795,a363),(227,a364)] []) [(2,(dl 10000 [(114,a365),(227,a366),(341,a367),(341,a362),(795,a368),(227,a369)] [])),(3,(dl 10008 [(556,a370),(556,a371),(833,a372),(278,a373)] [])),(4,(dl 9994 [(333,a185),(333,a374),(333,a375),(1000,a349)] [])),(5,(.branch false (dl 9999 [(227,p 0x2e5a925cb41c4a0c44f2c518828c2),(909,a254),(455,a256),(455,a376),(227,a255)] []) [(2,.conflictDup 0 3 5 7),(3,(dl 9996 [(476,p 0x172d492e5a0e25062239482c518828c2),(476,p 0x172d49264a0e21061e394824418820c2),(476,a261)] [])),(4,(dl 10000 [(500,a377),(1000,a262),(500,a265)] [])),(7,(dl 9999 [(227,p 0xb96a48b5205a8e44f2c518828c2),(909,a266),(455,a256),(455,p 0x2e5a923cb24318818c2),(227,a267)] [])),(9,(.branch false b100 [(2,.conflictDup 1 3 5 7),(3,(.advance 9 11 (.branch false b101 [(2,.conflictDup 1 3 8 10),(4,(.advance 5 7 (.branch false (dl 10002 [(1667,p 0x54941c420c24418820c2)] []) [(2,.conflictDup 1 3 8 11),(7,.conflictDup 4 6 6 8)]))),(7,.conflictDup 6 8 8 11)]))),(4,.conflictDup 4 6 8 11),(7,.conflictDup 6 8 8 10)]))])),(7,(dl 10000 [(114,a378),(227,a379),(341,a380),(341,a362),(795,a381),(227,a382)] [])),(9,(.branch false (dl 10005 [(345,a383),(1034,a384),(345,a385),(690,a386),(690,a387)] []) [(2,(dl 10005 [(345,p 0x5cb41c99e78a41852082902),(1034,a384),(345,p 0x5c941c89e68841842082102),(690,p 0x1321071e6962106),(690,p 0x4c841c79a2908)] [])),(3,(dl 10005 [(435,a347),(1304,a388),(435,a389),(870,a390)] [])),(4,(dl 9998 [(526,p 0x5cb41c98e628f2c518828c2),(1053,a226),(526,p 0x4c841c78c628b24318818c2),(1053,a391)] [])),(5,.conflictDup 5 7 8 10),(7,.conflictDup 6 8 8 10)]))])
private theorem t40_ok : checkTreeNode 12 83 7 [1,3,0,0,0,0,5,0,6,0,2] [] subLbs_12 t40 = true := by
  decide

private def t41 : CertTree := (.branch false (dl 10008 [(556,a340),(278,p 0xbae99083913cd24418820c2),(556,a341),(278,p 0xbaea9283913cd24418820c2)] []) [(2,(dl 10002 [(1667,p 0x5d74c941c89e58a41842082102),(1667,p 0x5d321081a294a)] [])),(3,(.branch false b21 [(2,(dl 10003 [(1429,p 0xbaeb9283913c72902946)] [])),(4,(dl 10003 [(1429,p 0x2ebae4a0e44731439882c418820c2)] [])),(5,b84),(7,(dl 10003 [(1429,p 0x2eb96940949c89e39482c418820c2)] [])),(8,(dl 10003 [(1429,p 0x2e5a925c941c89e39482c418820c2)] [])),(9,(.branch false b38 [(2,b39),(4,(dl 10005 [(690,a151),(345,a152)] [])),(5,(.advance 9 11 (.branch false b26 [(2,.conflictDup 1 3 5 7),(4,(dl 10000 [(625,a342),(625,a343)] [])),(7,(dl 10000 [(625,a344),(625,a282)] [])),(8,(.branch false b120 [(2,.conflictDup 2 4 8 10),(4,.conflictDup 3 5 8 10),(7,(dl 10003 [(1429,a345)] []))]))]))),(7,b42),(8,(dl 10008 [(1667,a346),(556,p 0x5ca41c89e39482c518828c2),(556,a347)] []))]))])),(4,(.branch false b52 [(2,b53),(3,(dl 10000 [(308,a143),(769,a144),(154,p 0x2ebaa4a0e44731439882c518828c2)] [])),(5,b54),(7,b55),(8,(dl 9996 [(714,a348),(714,a349)] [])),(9,(.branch false b56 [(2,b57),(3,b58),(5,b1),(7,(dl 9996 [(476,a154),(952,a153)] [])),(8,(.advance 9 11 (.branch false (dl 9996 [(833,a155),(833,p 0x44841c78e628b1c318818c2)] []) [(2,b77),(3,(.branch false (dl 9996 [(833,p 0x2e5a0e44831439882c518828c2),(833,a350)] []) [(2,.conflictDup 0 3 8 10),(5,.conflictDup 3 5 5 7),(7,.conflictDup 3 5 6 8)])),(5,.conflictDup 5 7 8 10),(7,.conflictDup 6 8 8 10)])))]))])),(5,t39),(7,(dl 10002 [(794,a358),(317,p 0x5d729281293913cd24418820c2),(159,p 0xb9294913491c318818c2),(159,p 0x2d4a1e294a1c318818c2)] [])),(8,t40),(9,t38)])
private theorem t41_ok : checkTreeNode 12 83 6 [1,3,0,0,0,0,5,0,0,0,2] [] subLbs_12 t41 = true := by
  dsimp only [t41, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t38_ok, t39_ok, t40_ok]; decide

private def t42 : CertTree := (.branch false b64 [(2,(.branch false b139 [(3,b140),(6,.conflictDup 4 6 6 8),(8,.conflictDup 4 6 7 9)])),(3,(.branch false b141 [(2,b140),(6,.conflictDup 4 6 6 8),(8,.conflictDup 4 6 7 9)])),(6,(.branch false b66 [(2,.conflictDup 0 3 6 8),(3,(.branch false b29 [(2,.conflictDup 0 4 3 6),(8,.conflictDup 3 8 5 11)])),(8,.conflictDup 4 7 6 9)])),(8,.conflictDup 4 6 8 10)])
private theorem t42_ok : checkTreeNode 12 83 10 [1,3,0,0,9,7,0,5,0,6,2] [] subLbs_12 t42 = true := by
  decide

private def t43 : CertTree := (.branch false b94 [(2,b142),(3,(.branch false b31 [(2,b32),(4,(.branch false b33 [(2,b143),(6,(.branch false b29 [(2,.conflictDup 0 6 3 8),(8,.conflictDup 4 7 6 9)])),(8,.conflictDup 4 6 8 10)])),(6,(.branch false b35 [(2,.conflictDup 0 3 6 8),(4,(.branch false b29 [(2,.conflictDup 1 6 3 8),(8,.conflictDup 3 8 5 11)])),(8,.conflictDup 5 8 7 10)])),(8,b36)])),(4,t42),(6,(.branch false (dl 10003 [(1429,a68),(1429,a300)] []) [(2,.conflictDup 0 3 6 8),(3,(.branch false (dl 10003 [(1429,a420),(1429,p 0x2e5a50252722314824418820c2)] []) [(2,.conflictDup 2 4 5 8),(4,.conflictDup 3 5 5 8),(8,.conflictDup 5 7 7 9)])),(4,(.branch false b66 [(2,.conflictDup 1 3 6 8),(3,.conflictDup 3 5 5 8),(8,.conflictDup 4 8 6 10)])),(8,.conflictDup 5 8 7 10)])),(8,b144)])
private theorem t43_ok : checkTreeNode 12 83 9 [1,3,0,0,0,7,0,5,0,6,2] [] subLbs_12 t43 = true := by
  dsimp only [t43, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t42_ok]; decide

private def t44 : CertTree := (.advance 9 11 t43)
private theorem t44_ok : checkTreeNode 12 83 8 [1,3,0,0,0,7,0,5,0,6,2] [] subLbs_12 t44 = true := by
  dsimp only [t44, checkTreeNode]; rw [t43_ok]; decide

private def t45 : CertTree := (.branch false b137 [(2,(dl 10000 [(1000,a418),(1000,a419),(1000,p 0x2d292279a2908)] [])),(3,b44),(4,(.advance 9 11 (.branch false b62 [(2,b138),(3,b63),(5,(.branch false b64 [(2,(.branch false b139 [(3,b140),(6,.conflictDup 4 6 6 8),(8,.conflictDup 4 6 7 9)])),(3,(.branch false b141 [(2,b140),(6,.conflictDup 4 6 6 8),(8,.conflictDup 4 6 7 9)])),(6,(.branch false b66 [(2,.conflictDup 0 3 6 8),(3,(.branch false (dl 10000 [(741,a404),(370,a205)] []) [(2,.conflictDup 0 4 3 6),(8,.conflictDup 3 8 5 10)])),(8,.conflictDup 4 7 6 9)])),(8,.conflictDup 4 6 8 10)])),(6,b78),(8,b69)]))),(5,t44),(6,(dl 9996 [(714,a414),(357,p 0x172d2812939144d24418820c2),(357,a421),(357,a422)] [])),(8,b145)])
private theorem t45_ok : checkTreeNode 12 83 7 [1,3,0,0,0,0,0,5,0,6,2] [] subLbs_12 t45 = true := by
  dsimp only [t45, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t44_ok]; decide

private def t46 : CertTree := (.branch false (dl 10003 [(1429,p 0xbae5a504d144d2c418820c2)] []) [(2,(dl 10003 [(1429,p 0x5d72d28268a268a41842082102)] [])),(3,(dl 10003 [(1429,p 0x5d72d28268a231482c418820c2)] [])),(4,b60),(5,b93),(6,(dl 10003 [(1429,p 0x5d72d2812939144d2c418820c2)] [])),(8,(dl 10003 [(1429,p 0x5cb5245a904d144d2c418820c2)] [])),(9,t45)])
private theorem t46_ok : checkTreeNode 12 83 6 [1,3,0,0,0,0,0,5,0,0,2] [] subLbs_12 t46 = true := by
  dsimp only [t46, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t45_ok]; decide

private def t47 : CertTree := (.branch false (dl 10000 [(227,a364),(341,a362),(341,a361),(795,a363),(114,a359),(227,a360)] []) [(2,(dl 10000 [(227,a369),(341,a362),(341,a367),(795,a368),(114,a365),(227,a366)] [])),(3,(dl 10008 [(833,a372),(556,a371),(556,a370),(278,a373)] [])),(4,(dl 9994 [(333,a375),(333,a374),(1000,a349),(333,a185)] [])),(5,(.branch false (dl 10000 [(1000,a376),(1000,a306)] []) [(2,(dl 10000 [(1000,p 0x2e5a924c841c7962106),(1000,p 0x172d492e4a0e21061e68a41842082102)] [])),(3,(.branch false b98 [(2,.conflictDup 0 3 5 7),(4,(dl 10003 [(1429,p 0x2e5a925c941c420c2c418820c2)] [])),(7,(dl 10003 [(1429,p 0x2e5a922d481e39482c418820c2)] [])),(9,(.branch false (dl 9997 [(769,a356),(769,p 0x2e4a0e25061e39482c418820c2)] []) [(2,.conflictDup 1 3 5 7),(4,(.advance 9 11 (.branch false b146 [(2,.conflictDup 1 4 4 7),(7,.conflictDup 3 6 5 8)]))),(7,.conflictDup 6 8 8 11)]))])),(4,(dl 10000 [(500,a377),(500,a265),(1000,a262)] [])),(7,.conflictDup 5 7 7 9),(9,.conflictDup 5 7 8 10)])),(7,(dl 10000 [(227,a382),(341,a362),(341,a380),(795,a381),(114,a378),(227,a379)] [])),(9,(dl 10005 [(345,a385),(1034,a384),(345,a383),(690,a386),(690,a387)] []))])
private theorem t47_ok : checkTreeNode 12 83 7 [1,3,0,0,0,0,6,0,5,0,2] [] subLbs_12 t47 = true := by
  decide

private def t48 : CertTree := (.branch false (dl 9994 [(580,p 0xb96a4933cf34b1c318818c2),(290,a423),(72,p 0x2d4a1e6962108),(435,p 0xb96a4974d13cf2c418820c2),(72,p 0xb96a4975d33cf2c518828c2),(217,p 0xb96a49344f3cb24318818c2),(217,p 0xb96a4975d344f2c518828c2)] []) [(2,(dl 10000 [(1000,p 0x172d492689e7962106),(1000,p 0x5cb524ba689e68a41842082102)] [])),(3,(dl 9996 [(714,p 0xb52879a294a),(714,a109),(714,p 0x5cb524ba689e31482c418820c2)] [])),(4,(.branch false (dl 10005 [(881,a174),(252,a175),(440,a171),(63,a173),(126,a172)] []) [(2,(dl 10005 [(881,a179),(252,a180),(440,a176),(63,a178),(126,a177)] [])),(3,(dl 10004 [(492,a181),(492,a183),(656,a182)] [])),(5,(dl 9996 [(882,a137),(147,p 0x2e5a925d724e610728f2c518828c2),(588,a184),(147,p 0xb96a4911ce71618c6)] [])),(6,(dl 9998 [(916,p 0xb96a48942078c628b1c318818c2),(305,a185),(382,a348),(76,p 0x2e5a925ca41c88e628f2c518828c2),(153,a375)] [])),(7,(dl 10005 [(881,a189),(252,a190),(440,a186),(63,a188),(126,a187)] [])),(9,(dl 9996 [(1190,a193),(476,a194),(238,a192),(476,a46)] []))])),(5,(.branch false b97 [(2,(dl 9999 [(638,a304),(213,p 0x2e5a925d724e62278c41852082902),(638,p 0x2e52924cf1ce61a2108),(638,p 0x172d492688e730f2c420c2104)] [])),(3,(dl 9997 [(333,p 0x2e5a925d320e61e314824418820c2),(333,p 0x2e5a924cf1ce61a29481c318818c2),(1000,a236),(333,p 0x16a50739c294a)] [])),(4,(dl 9996 [(588,a246),(294,p 0x2e5a924cf1ce61618c6),(882,a137)] [])),(6,(.branch false (dl 9996 [(294,a305),(294,p 0x5cb5244a1034b1c318818c2),(588,a254),(588,a306),(294,a255)] []) [(2,(dl 10002 [(714,p 0x2e5a9225081a2908),(1429,p 0x172d492a4a0e21061e68841842082102)] [])),(3,(.branch false b99 [(2,.conflictDup 0 3 5 7),(4,(dl 10000 [(625,p 0x172d4926420e24318818c2),(625,p 0x2e5a9254941c420c24418820c2),(625,p 0x2e5a925c941c420c24418820c2)] [])),(7,(dl 10000 [(625,p 0x172d491e314824318818c2),(625,p 0x2e5a9229481e314824418820c2),(625,p 0x2e5a922d481e394824418820c2)] [])),(9,(.branch false (dl 10000 [(625,p 0x1321071e314824318818c2),(625,a275),(625,p 0x2e4a0e21061e394824418820c2)] []) [(2,.conflictDup 1 3 5 7),(4,.conflictDup 4 6 8 11),(7,(dl 10000 [(625,p 0x1e314824318818c2),(625,a287),(625,p 0x1e394824418820c2)] []))]))])),(4,(dl 10000 [(500,a307),(1000,a262),(500,a265)] [])),(7,.conflictDup 5 7 7 9),(9,.conflictDup 5 7 8 10)])),(7,b103),(9,(dl 9999 [(1111,a308),(1111,a73),(1111,p 0x89e39cc34b1c318818c2)] []))])),(6,t47),(7,(dl 10002 [(1667,p 0x5cb5245a904d13cd24418820c2)] [])),(9,(dl 10000 [(1000,p 0x133cf34b1c318818c2),(1000,a424),(1000,a425)] []))])
private theorem t48_ok : checkTreeNode 12 83 6 [1,3,0,0,0,0,0,0,5,0,2] [] subLbs_12 t48 = true := by
  dsimp only [t48, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t47_ok]; decide

private def t49 : CertTree := (.branch false b25 [(2,(dl 9999 [(1111,p 0xbae990730739439c8),(2222,a114)] [])),(6,(.branch false b147 [(2,.conflictDup 0 3 3 5),(7,(.branch false b148 [(2,.conflictDup 1 3 3 5),(8,.conflictDup 3 7 6 9)])),(8,.conflictDup 5 7 8 11)])),(7,(.branch false (dl 9999 [(1111,a432),(2222,a211)] []) [(2,.conflictDup 0 3 3 5),(6,(.branch false b148 [(2,.conflictDup 1 3 3 5),(8,.conflictDup 4 8 6 10)])),(8,b149)])),(8,.conflictDup 3 5 8 10)])
private theorem t49_ok : checkTreeNode 12 83 10 [1,3,0,6,9,8,0,0,0,5,2] [] subLbs_12 t49 = true := by
  decide

private def t50 : CertTree := (.branch false (dl 10005 [(870,p 0x175d320e61e31482c418820c2),(435,p 0x175d320e61e39482c518828c2),(870,a311)] []) [(2,(dl 10005 [(870,p 0x2eba641cc3c62902946),(435,p 0xbae990730f1ca40a51852882942),(870,a311)] [])),(4,t49),(6,(.branch false (dl 10005 [(870,a434),(435,p 0xbae4a0e21061e39482c518828c2),(870,a279)] []) [(2,(dl 10005 [(870,a435),(435,p 0x5d7250710830f1ca40a51852882942),(870,a279)] [])),(4,(.branch false b147 [(2,.conflictDup 2 5 4 7),(7,(.branch false b148 [(2,.conflictDup 0 3 3 5),(8,.conflictDup 5 8 7 10)])),(8,.conflictDup 3 5 8 10)])),(7,(.branch false b35 [(2,.conflictDup 2 4 5 7),(4,.conflictDup 3 5 5 7),(8,b102)])),(8,.conflictDup 5 7 8 11)])),(7,(.branch false b150 [(2,b151),(4,(.branch false b33 [(2,b143),(6,(.branch false b34 [(2,.conflictDup 0 3 3 5),(8,.conflictDup 5 8 7 11)])),(8,.conflictDup 3 5 8 10)])),(6,(.branch false b35 [(2,(dl 10003 [(1429,p 0x5cb4a04a4e3c62902946)] [])),(4,.conflictDup 4 6 6 8),(8,.conflictDup 5 8 7 11)])),(8,b37)])),(8,(.branch false (dl 10002 [(1667,a436),(1667,p 0x5d11ce61e314824418820c2)] []) [(2,.conflictDup 0 3 8 10),(4,.conflictDup 3 5 8 11),(6,(.branch false (dl 10002 [(1667,a285),(1667,p 0x1721071e314824418820c2)] []) [(2,.conflictDup 1 3 8 10),(4,(.branch false b146 [(2,.conflictDup 2 5 4 7),(7,(.branch false (dl 10003 [(1429,p 0x2c418820c2)] []) [(2,.conflictDup 0 3 3 5)]))])),(7,b107)])),(7,(dl 10002 [(1667,a115),(1667,p 0x111ce61e314824418820c2)] []))]))])
private theorem t50_ok : checkTreeNode 12 83 9 [1,3,0,6,0,8,0,0,0,5,2] [] subLbs_12 t50 = true := by
  dsimp only [t50, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t49_ok]; decide

private def t51 : CertTree := (.branch false (dl 10000 [(625,p 0x175c941c89e31482c418820c2),(625,a437),(625,p 0x175ca41c89e39482c518828c2)] []) [(2,(dl 10000 [(625,a438),(625,a437),(625,p 0xbae520e44f1ca40a51852882942)] [])),(4,(.branch false (dl 9999 [(1111,a439),(1111,a396)] []) [(2,(dl 9999 [(1111,a439),(1111,a398)] [])),(5,(.branch false b152 [(2,.conflictDup 0 3 3 5),(7,.conflictDup 4 6 6 8),(8,.conflictDup 5 7 8 11)])),(7,(dl 9999 [(1111,a213),(1111,a402)] [])),(8,.conflictDup 3 5 8 10)])),(5,(.branch false (dl 10000 [(625,a434),(625,a279),(625,p 0xbae520e21061e39482c518828c2)] []) [(2,(dl 10000 [(625,a435),(625,a279),(625,p 0x5d7290710830f1ca40a51852882942)] [])),(4,(.branch false b152 [(2,.conflictDup 2 5 4 7),(7,.conflictDup 4 6 6 8),(8,.conflictDup 3 5 8 10)])),(7,(.branch false b35 [(2,.conflictDup 2 4 5 7),(4,.conflictDup 3 5 5 7),(8,.conflictDup 6 8 8 11)])),(8,.conflictDup 5 7 8 11)])),(7,(.branch false (dl 10003 [(1429,a123),(1429,a388)] []) [(2,(dl 10003 [(1429,p 0x172d281293913c62902946),(1429,a388)] [])),(4,(dl 9999 [(1111,p 0x5cb4a05a4e44731439882c518828c2)] [])),(5,(.branch false b35 [(2,.conflictDup 2 4 6 8),(4,.conflictDup 3 6 5 8),(8,.conflictDup 5 8 7 11)])),(8,.conflictDup 6 8 8 11)])),(8,(.branch false (dl 10003 [(1429,p 0x5c941c89e31482c418820c2),(1429,a388)] []) [(2,.conflictDup 0 3 8 10),(4,.conflictDup 3 5 8 11),(5,(.branch false (dl 10003 [(1429,p 0x2e4a0e21061e31482c418820c2)] []) [(2,.conflictDup 1 3 8 10),(4,(.branch false b146 [(2,.conflictDup 1 4 4 6),(7,.conflictDup 4 7 6 9)])),(7,(dl 10003 [(1429,p 0x1e31482c418820c2)] []))])),(7,(dl 10003 [(1429,a440),(1429,a388)] []))]))])
private theorem t51_ok : checkTreeNode 12 83 9 [1,3,0,6,0,0,8,0,0,5,2] [] subLbs_12 t51 = true := by
  decide

private def t52 : CertTree := (.branch false (dl 10005 [(870,a428),(435,p 0x2eba689e39482c518828c2),(870,a429),(870,a430)] []) [(2,(dl 10005 [(870,p 0x5d74d13c62902946),(435,p 0x175d344f1ca40a51852882942),(870,a429),(870,a430)] [])),(4,(dl 9999 [(1111,a111),(2222,a110)] [])),(5,t50),(6,t51),(7,b44),(8,b45)])
private theorem t52_ok : checkTreeNode 12 83 8 [1,3,0,6,0,0,0,0,0,5,2] [] subLbs_12 t52 = true := by
  dsimp only [t52, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t50_ok, t51_ok]; decide

private def t53 : CertTree := (.advance 9 11 t52)
private theorem t53_ok : checkTreeNode 12 83 7 [1,3,0,6,0,0,0,0,0,5,2] [] subLbs_12 t53 = true := by
  dsimp only [t53, checkTreeNode]; rw [t52_ok]; decide

private def t54 : CertTree := (.branch false (dl 9999 [(2222,a114),(1111,a113)] []) [(2,.conflictDup 0 3 3 5),(6,(.branch false b153 [(2,.conflictDup 1 3 3 5),(7,(.branch false b148 [(2,.conflictDup 1 4 3 6),(8,.conflictDup 3 7 6 9)])),(8,(.branch false (dl 9999 [(1111,p 0x5c941c420c2c518828c2)] []) [(2,.conflictDup 1 4 3 6),(7,.conflictDup 3 7 6 9)]))])),(7,(.branch false (dl 9999 [(2222,a211),(1111,a432)] []) [(2,.conflictDup 1 3 3 5),(6,(.branch false b148 [(2,.conflictDup 1 4 3 6),(8,(.branch false (dl 9999 [(1111,a442)] []) [(2,.conflictDup 0 8 3 10)]))])),(8,(.branch false (dl 9999 [(1111,p 0x990730739439c82c518828c2)] []) [(2,.conflictDup 1 4 3 6),(6,.conflictDup 5 7 7 9)]))])),(8,.conflictDup 4 6 8 10)])
private theorem t54_ok : checkTreeNode 12 83 10 [1,3,0,8,6,9,0,0,0,5,2] [] subLbs_12 t54 = true := by
  decide

private def t55 : CertTree := (.branch false b22 [(2,(dl 9999 [(2222,a110),(1111,p 0x175d34473143988)] [])),(5,t54),(6,(.branch false (dl 9999 [(2222,a439),(1111,a152)] []) [(2,.conflictDup 0 3 3 5),(5,(.branch false b153 [(2,.conflictDup 1 3 3 5),(7,(.branch false b148 [(2,.conflictDup 0 4 3 6),(8,.conflictDup 5 8 7 11)])),(8,.conflictDup 4 6 8 10)])),(7,b76),(8,(.branch false (dl 9999 [(2222,a443),(1111,p 0x2e4a0e44731439882c518828c2)] []) [(2,.conflictDup 1 3 3 5),(5,.conflictDup 4 6 8 11),(7,(dl 9999 [(2222,a346),(1111,a444)] []))]))])),(7,(.branch false (dl 10008 [(1667,a163),(556,a445),(556,a230)] []) [(2,.conflictDup 0 3 3 5),(5,(.branch false (dl 10008 [(1667,a211),(556,a446),(556,a232)] []) [(2,.conflictDup 1 3 3 5),(6,(.branch false b148 [(2,.conflictDup 0 4 3 6),(8,.conflictDup 5 7 7 9)])),(8,.conflictDup 4 6 8 10)])),(6,(dl 10008 [(1667,a213),(556,p 0x5cb4a04a4e44731431882c518828c2),(556,a409)] [])),(8,(dl 10008 [(1667,a429),(556,p 0x1344731431882c518828c2),(556,p 0x1544831439882c518828c2)] []))])),(8,.conflictDup 3 5 8 10)])
private theorem t55_ok : checkTreeNode 12 83 9 [1,3,0,8,6,0,0,0,0,5,2] [] subLbs_12 t55 = true := by
  dsimp only [t55, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t54_ok]; decide

private def t56 : CertTree := (.branch false (dl 9996 [(833,a134),(833,p 0xb96941520e610728f2c518828c2)] []) [(2,.conflictDup 0 3 4 6),(3,(.branch false (dl 10000 [(625,a232),(625,a118),(625,a211)] []) [(2,.conflictDup 1 4 3 6),(6,(.branch false b75 [(2,.conflictDup 0 3 3 5),(8,.conflictDup 5 8 7 11)])),(8,.conflictDup 3 5 8 10)])),(6,(.branch false (dl 9996 [(833,a34),(833,p 0x172d2814938f2c518828c2)] []) [(2,.conflictDup 1 3 4 6),(3,(.branch false b41 [(2,.conflictDup 0 5 4 8),(8,.conflictDup 3 8 5 10)])),(8,.conflictDup 5 8 7 11)])),(8,(.branch false b71 [(2,.conflictDup 1 3 4 6),(3,.conflictDup 3 5 8 11),(6,.conflictDup 5 7 7 9)]))])
private theorem t56_ok : checkTreeNode 12 83 10 [1,3,0,0,6,8,0,9,0,5,2] [] subLbs_12 t56 = true := by
  decide

private def t57 : CertTree := (.branch false (dl 9996 [(833,a139),(833,p 0x175d520e610728f2c518828c2)] []) [(2,(dl 9999 [(952,a37),(2381,a21),(476,p 0xbae88e730739468a41852082902)] [])),(3,(.branch false b25 [(2,.conflictDup 0 4 3 6),(6,(.branch false b147 [(2,.conflictDup 0 3 3 5),(7,(.branch false b148 [(2,.conflictDup 1 3 3 5),(8,.conflictDup 3 7 6 9)])),(8,.conflictDup 5 7 8 11)])),(7,(.branch false (dl 10000 [(1875,a211),(625,p 0x5cb4a0990730839439c82c518828c2),(625,a324)] []) [(2,.conflictDup 0 3 3 5),(6,(.branch false b148 [(2,.conflictDup 1 3 3 5),(8,.conflictDup 5 8 7 11)])),(8,(.branch false b149 [(2,.conflictDup 1 3 3 5),(6,.conflictDup 4 7 7 10)]))])),(8,.conflictDup 3 5 8 10)])),(6,(.branch false (dl 9997 [(769,a24),(769,a23)] []) [(2,.conflictDup 0 3 4 6),(3,(.branch false (dl 9996 [(833,a203),(833,a204),(833,a214)] []) [(2,.conflictDup 1 4 3 6),(7,(.branch false b75 [(2,.conflictDup 0 3 3 5),(8,.conflictDup 4 7 7 9)])),(8,.conflictDup 3 5 8 10)])),(7,(.branch false (dl 9997 [(769,a217),(769,a216)] []) [(2,.conflictDup 1 3 4 6),(3,.conflictDup 3 5 5 7),(8,(.branch false b154 [(2,.conflictDup 0 3 8 10),(3,.conflictDup 3 8 5 11)]))])),(8,.conflictDup 5 7 8 11)])),(7,t56),(8,.conflictDup 4 6 8 10)])
private theorem t57_ok : checkTreeNode 12 83 9 [1,3,0,0,6,8,0,0,0,5,2] [] subLbs_12 t57 = true := by
  dsimp only [t57, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t56_ok]; decide

private def t58 : CertTree := (.branch false b156 [(2,b157),(3,(.branch false b158 [(2,.conflictDup 0 4 3 6),(7,(.branch false b159 [(2,.conflictDup 0 3 3 5),(8,.conflictDup 4 7 7 9)])),(8,.conflictDup 3 5 8 10)])),(7,(.branch false b160 [(2,.conflictDup 0 3 4 6),(3,.conflictDup 3 5 5 7),(8,.conflictDup 6 8 8 11)])),(8,.conflictDup 4 6 8 10)])
private theorem t58_ok : checkTreeNode 12 83 10 [1,3,0,0,6,9,8,0,0,5,2] [] subLbs_12 t58 = true := by
  decide

private def t59 : CertTree := (.branch false b155 [(2,b73),(3,(.branch false b124 [(2,(dl 10002 [(1667,p 0xbae420e4473143188)] [])),(5,(.branch false b74 [(2,.conflictDup 0 3 3 5),(7,(.branch false b75 [(2,.conflictDup 1 3 3 5),(8,.conflictDup 6 8 8 11)])),(8,.conflictDup 4 6 8 10)])),(7,b76),(8,.conflictDup 3 5 8 10)])),(5,t58),(7,(.branch false (dl 9996 [(833,p 0xb4a478c628b1c318818c2),(833,a218)] []) [(2,(.branch false b161 [(3,.conflictDup 3 5 6 8),(5,.conflictDup 4 6 6 8),(8,(dl 10000 [(5000,p 0x3463142908)] []))])),(3,b76),(5,(.branch false b160 [(2,(.branch false (dl 9996 [(833,a30),(833,p 0xb96940b49c78a41852082902)] []) [(3,.conflictDup 0 5 4 8),(8,.conflictDup 6 8 8 10)])),(3,.conflictDup 3 6 5 8),(8,.conflictDup 4 8 6 10)])),(8,.conflictDup 6 8 8 11)])),(8,(.branch false b136 [(2,.conflictDup 0 3 8 10),(3,.conflictDup 3 5 8 11),(5,.conflictDup 4 6 8 11),(7,(dl 9999 [(3333,a161)] []))]))])
private theorem t59_ok : checkTreeNode 12 83 9 [1,3,0,0,6,0,8,0,0,5,2] [] subLbs_12 t59 = true := by
  dsimp only [t59, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t58_ok]; decide

private def t60 : CertTree := (.branch false (dl 9996 [(476,a227),(476,a228),(476,p 0x172d282e890628f2c518828c2)] []) [(2,b138),(3,(.branch false (dl 10008 [(556,p 0xb96941744831439882c518828c2),(1111,a163),(556,a445)] []) [(2,(dl 10007 [(556,p 0xb9694174483143988),(1111,a163),(556,a447)] [])),(5,(.branch false (dl 10008 [(556,a448),(1111,a211),(556,a446)] []) [(2,.conflictDup 0 3 3 5),(6,(.branch false b159 [(2,.conflictDup 1 3 3 5),(8,.conflictDup 3 7 6 10)])),(8,.conflictDup 4 6 8 10)])),(6,b76),(8,.conflictDup 3 5 8 10)])),(5,(.branch false (dl 9996 [(476,a134),(476,a231),(476,p 0xb96941720e610728f2c518828c2)] []) [(2,b48),(3,(.branch false (dl 10000 [(625,a448),(625,a118)] []) [(2,.conflictDup 0 4 3 6),(6,(.branch false b159 [(2,.conflictDup 0 3 3 5),(8,.conflictDup 3 7 6 10)])),(8,.conflictDup 3 5 8 10)])),(6,(.branch false b162 [(2,.conflictDup 0 3 4 6),(3,(.branch false b159 [(2,.conflictDup 1 4 3 6),(8,.conflictDup 3 8 5 10)])),(8,.conflictDup 5 7 7 9)])),(8,.conflictDup 4 6 8 10)])),(6,(.branch false (dl 9996 [(476,a449),(476,a450),(476,a218)] []) [(2,(.branch false b161 [(3,.conflictDup 3 5 6 8),(5,.conflictDup 4 6 6 8),(8,(dl 9999 [(1111,p 0x44731468a41842082102),(1111,a222)] []))])),(3,b76),(5,(.branch false b162 [(2,(.branch false (dl 10000 [(500,a451),(1000,p 0xb96940a49c68a41852082902)] []) [(3,.conflictDup 0 5 4 8),(8,.conflictDup 4 7 7 10)])),(3,.conflictDup 3 6 5 8),(8,.conflictDup 4 8 6 10)])),(8,.conflictDup 6 8 8 11)])),(8,b69)])
private theorem t60_ok : checkTreeNode 12 83 9 [1,3,0,0,6,0,0,8,0,5,2] [] subLbs_12 t60 = true := by
  decide

private def t61 : CertTree := (.branch false (dl 9996 [(833,a199),(833,p 0x2ebaa890628f2c518828c2)] []) [(2,(dl 10005 [(1111,a441),(1667,a46),(556,a16),(556,p 0x175d344731468a41852082902)] [])),(3,t55),(5,t57),(6,t59),(7,t60),(8,(.branch false (dl 10002 [(1667,a235),(1667,a46),(1667,a168),(1667,p 0x99e68c628b1c318818c2)] []) [(2,.conflictDup 0 3 8 10),(3,.conflictDup 3 5 8 11),(5,.conflictDup 4 6 8 11),(6,b136),(7,(dl 10002 [(1667,a170),(1667,p 0x3c63182108),(1667,a168),(1667,p 0x1e68c628b1c318818c2)] []))]))])
private theorem t61_ok : checkTreeNode 12 83 8 [1,3,0,0,6,0,0,0,0,5,2] [] subLbs_12 t61 = true := by
  dsimp only [t61, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t55_ok, t57_ok, t59_ok, t60_ok]; decide

private def t62 : CertTree := (.advance 9 11 t61)
private theorem t62_ok : checkTreeNode 12 83 7 [1,3,0,0,6,0,0,0,0,5,2] [] subLbs_12 t62 = true := by
  dsimp only [t62, checkTreeNode]; rw [t61_ok]; decide

private def t63 : CertTree := (.branch false b163 [(2,(dl 10002 [(1667,a320)] [])),(6,(.branch false b164 [(2,.conflictDup 0 4 3 6),(7,(.branch false b34 [(2,.conflictDup 1 4 3 6),(8,.conflictDup 3 8 5 10)])),(8,.conflictDup 5 7 8 10)])),(7,(.branch false b108 [(2,.conflictDup 0 4 3 6),(6,.conflictDup 3 5 5 7),(8,(.branch false b165 [(2,.conflictDup 1 4 3 6),(6,.conflictDup 5 8 7 11)]))])),(8,.conflictDup 4 6 8 10)])
private theorem t63_ok : checkTreeNode 12 83 10 [1,3,0,8,9,6,0,0,0,5,2] [] subLbs_12 t63 = true := by
  decide

private def t64 : CertTree := (.branch false (dl 10002 [(1667,a55),(1667,a115)] []) [(2,b24),(4,t63),(6,(.branch false (dl 10002 [(1667,a313),(1667,a279)] []) [(2,(dl 10002 [(1667,p 0xbaa420e21061e3148),(1667,a279)] [])),(4,(.branch false b166 [(2,.conflictDup 0 5 3 7),(7,(.branch false b34 [(2,.conflictDup 0 4 3 6),(8,(.branch false b117 [(2,.conflictDup 1 4 3 6)]))])),(8,.conflictDup 4 6 8 10)])),(7,(.branch false b106 [(2,.conflictDup 0 3 5 7),(4,.conflictDup 3 6 5 8),(8,b102)])),(8,.conflictDup 5 7 8 10)])),(7,(.branch false b167 [(2,b168),(4,(.branch false b108 [(2,b169),(6,(.branch false b34 [(2,.conflictDup 0 4 3 6),(8,.conflictDup 5 8 7 10)])),(8,.conflictDup 4 6 8 10)])),(6,(.branch false b106 [(2,.conflictDup 2 4 6 8),(4,.conflictDup 3 6 5 8),(8,.conflictDup 5 8 7 10)])),(8,b110)])),(8,(.branch false b109 [(2,.conflictDup 0 3 8 10),(4,.conflictDup 4 6 8 11),(6,.conflictDup 5 7 8 11),(7,b110)]))])
private theorem t64_ok : checkTreeNode 12 83 9 [1,3,0,8,0,6,0,0,0,5,2] [] subLbs_12 t64 = true := by
  dsimp only [t64, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t63_ok]; decide

private def t65 : CertTree := (.branch false b174 [(2,.conflictDup 0 3 4 6),(3,(.branch false b108 [(2,.conflictDup 1 4 3 6),(6,(.branch false b34 [(2,.conflictDup 1 4 4 7),(8,.conflictDup 5 8 7 10)])),(8,.conflictDup 3 5 8 11)])),(6,(.branch false b175 [(2,.conflictDup 1 3 4 6),(3,.conflictDup 3 6 5 8),(8,.conflictDup 5 8 7 10)])),(8,(.branch false b71 [(2,.conflictDup 1 3 4 6),(3,.conflictDup 3 5 7 9),(6,.conflictDup 5 8 7 11)]))])
private theorem t65_ok : checkTreeNode 12 83 10 [1,3,0,0,8,6,0,9,0,5,2] [] subLbs_12 t65 = true := by
  decide

private def t66 : CertTree := (.branch false (dl 9999 [(1111,a19),(1111,a316),(1111,a37)] []) [(2,b170),(3,(.branch false b163 [(2,.conflictDup 0 4 3 6),(6,(.branch false b164 [(2,.conflictDup 1 4 3 6),(7,(.branch false b34 [(2,.conflictDup 0 5 3 7),(8,.conflictDup 3 8 5 10)])),(8,.conflictDup 5 7 8 10)])),(7,(.branch false b108 [(2,.conflictDup 1 4 3 6),(6,.conflictDup 3 5 5 7),(8,(.branch false b165 [(2,.conflictDup 2 4 7 9),(6,.conflictDup 4 7 7 10)]))])),(8,.conflictDup 3 5 8 11)])),(6,(.branch false b171 [(2,.conflictDup 0 3 4 6),(3,(.branch false b172 [(2,.conflictDup 1 4 3 6),(7,(.branch false b34 [(2,.conflictDup 1 5 3 7),(8,.conflictDup 4 7 7 9)])),(8,.conflictDup 3 5 8 11)])),(7,(.branch false b173 [(2,.conflictDup 1 3 4 6),(3,.conflictDup 3 6 5 8),(8,(.branch false b154 [(2,.conflictDup 1 3 5 7),(3,.conflictDup 3 7 6 10)]))])),(8,.conflictDup 5 7 8 10)])),(7,t65),(8,.conflictDup 4 6 8 10)])
private theorem t66_ok : checkTreeNode 12 83 9 [1,3,0,0,8,6,0,0,0,5,2] [] subLbs_12 t66 = true := by
  dsimp only [t66, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t65_ok]; decide

private def t67 : CertTree := (.branch false (dl 9996 [(833,p 0x5d7250710830d24418820c2),(833,p 0x5d5210710830d24418820c2)] []) [(2,.conflictDup 0 3 5 7),(3,(.branch false b164 [(2,.conflictDup 0 4 3 6),(7,.conflictDup 3 6 5 8),(8,(.branch false b178 [(2,.conflictDup 1 4 3 6),(7,.conflictDup 4 7 7 9)]))])),(7,(.branch false b175 [(2,.conflictDup 0 3 4 6),(3,(.branch false b177 [(2,.conflictDup 1 4 3 6),(8,(.branch false b117 [(2,.conflictDup 0 8 3 10)]))])),(8,.conflictDup 6 8 8 11)])),(8,.conflictDup 4 6 8 10)])
private theorem t67_ok : checkTreeNode 12 83 10 [1,3,0,0,9,6,8,0,0,5,2] [] subLbs_12 t67 = true := by
  decide

private def t68 : CertTree := (.branch false (dl 10002 [(1667,a58)] []) [(2,b176),(3,(.branch false (dl 10002 [(1667,a61)] []) [(2,.conflictDup 0 3 5 7),(4,(.branch false b166 [(2,.conflictDup 1 5 3 7),(7,.conflictDup 3 6 5 8),(8,.conflictDup 4 6 8 10)])),(7,(.branch false b106 [(2,.conflictDup 1 3 5 7),(4,(.branch false b177 [(2,.conflictDup 0 4 4 7),(8,.conflictDup 4 8 6 10)])),(8,.conflictDup 6 8 8 11)])),(8,(.branch false b132 [(2,.conflictDup 1 3 5 7),(4,.conflictDup 4 6 8 11),(7,b102)]))])),(4,t67),(7,(.branch false b179 [(2,.conflictDup 0 3 5 7),(3,(.branch false (dl 9996 [(833,a332),(833,p 0x1729281e314824418820c2)] []) [(2,.conflictDup 1 3 5 7),(4,.conflictDup 4 6 6 8),(8,(dl 9996 [(833,a287),(833,a287)] []))])),(4,(.branch false b180 [(2,.conflictDup 1 3 5 7),(3,(.branch false b34 [(2,.conflictDup 0 4 3 6),(8,.conflictDup 3 7 5 9)])),(8,.conflictDup 4 8 6 10)])),(8,.conflictDup 6 8 8 11)])),(8,.conflictDup 5 7 8 10)])
private theorem t68_ok : checkTreeNode 12 83 9 [1,3,0,0,0,6,8,0,0,5,2] [] subLbs_12 t68 = true := by
  dsimp only [t68, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t67_ok]; decide

private def t69 : CertTree := (.branch false (dl 10002 [(1667,a70),(1667,a115)] []) [(2,b142),(3,(.branch false b167 [(2,b168),(4,(.branch false b108 [(2,b169),(6,.conflictDup 3 6 5 8),(8,.conflictDup 3 5 7 9)])),(6,(.branch false b106 [(2,.conflictDup 0 4 5 8),(4,(.branch false b34 [(2,.conflictDup 0 5 3 7),(8,.conflictDup 3 7 5 9)])),(8,.conflictDup 5 8 7 10)])),(8,b110)])),(4,(.branch false b174 [(2,b48),(3,(.branch false b108 [(2,.conflictDup 0 4 3 6),(6,.conflictDup 3 6 5 8),(8,.conflictDup 3 5 7 9)])),(6,(.branch false b175 [(2,.conflictDup 0 3 4 6),(3,(.branch false b34 [(2,.conflictDup 1 4 3 6),(8,.conflictDup 3 7 5 9)])),(8,.conflictDup 5 8 7 10)])),(8,.conflictDup 4 6 8 10)])),(6,(.branch false (dl 10002 [(1667,a67)] []) [(2,b181),(3,(.branch false b106 [(2,.conflictDup 0 3 5 7),(4,.conflictDup 4 6 6 8),(8,b102)])),(4,(.branch false b175 [(2,.conflictDup 0 3 5 7),(3,(.branch false b34 [(2,.conflictDup 0 4 3 6),(8,.conflictDup 3 7 6 11)])),(8,.conflictDup 4 8 6 10)])),(8,.conflictDup 5 8 7 10)])),(8,b144)])
private theorem t69_ok : checkTreeNode 12 83 9 [1,3,0,0,0,6,0,8,0,5,2] [] subLbs_12 t69 = true := by
  decide

private def t70 : CertTree := (.branch false (dl 9999 [(1111,a452),(1111,a53),(1111,a73)] []) [(2,(dl 9999 [(1111,a310),(1111,a54),(1111,a73)] [])),(3,t64),(4,t66),(6,t68),(7,t69),(8,b104)])
private theorem t70_ok : checkTreeNode 12 83 8 [1,3,0,0,0,6,0,0,0,5,2] [] subLbs_12 t70 = true := by
  dsimp only [t70, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t64_ok, t66_ok, t68_ok, t69_ok]; decide

private def t71 : CertTree := (.advance 9 11 t70)
private theorem t71_ok : checkTreeNode 12 83 7 [1,3,0,0,0,6,0,0,0,5,2] [] subLbs_12 t71 = true := by
  dsimp only [t71, checkTreeNode]; rw [t70_ok]; decide

private def t72 : CertTree := (.branch false (dl 9997 [(769,a412),(769,a92)] []) [(2,b27),(4,(.branch false b182 [(2,.conflictDup 0 5 3 7),(7,(.branch false b159 [(2,.conflictDup 1 5 3 7),(8,.conflictDup 4 8 6 11)])),(8,.conflictDup 3 5 8 11)])),(7,(.branch false b183 [(2,.conflictDup 0 3 5 7),(4,(.branch false b159 [(2,.conflictDup 1 5 3 7),(8,.conflictDup 3 8 5 11)])),(8,.conflictDup 6 8 8 10)])),(8,.conflictDup 5 7 8 10)])
private theorem t72_ok : checkTreeNode 12 83 10 [1,3,0,8,0,9,6,0,0,5,2] [] subLbs_12 t72 = true := by
  decide

private def t73 : CertTree := (.branch false (dl 9997 [(769,a456),(769,a90)] []) [(2,b39),(4,(.branch false (dl 10008 [(556,a213),(556,a396),(556,a397)] []) [(2,(dl 9999 [(3333,a457)] [])),(5,(.branch false b121 [(2,.conflictDup 2 4 4 6),(7,.conflictDup 3 6 5 8),(8,.conflictDup 5 7 8 10)])),(7,b76),(8,.conflictDup 3 5 8 11)])),(5,t72),(7,(.branch false (dl 10000 [(625,a123),(625,a458)] []) [(2,(dl 9999 [(3333,p 0xb4a479a2948)] [])),(4,b76),(5,(.branch false b183 [(2,.conflictDup 0 3 6 8),(4,(.branch false b159 [(2,.conflictDup 0 5 3 7),(8,.conflictDup 3 8 5 11)])),(8,.conflictDup 5 8 7 10)])),(8,.conflictDup 6 8 8 10)])),(8,(.branch false (dl 10005 [(1379,a388),(345,a124),(690,a390),(690,a389)] []) [(2,.conflictDup 0 3 8 10),(4,(.branch false (dl 9999 [(1111,p 0x2e5a0e44731439882c518828c2)] []) [(2,.conflictDup 1 3 8 10),(5,(.branch false (dl 9999 [(1111,p 0x5cb41c420c2c518828c2)] []) [(2,.conflictDup 0 3 8 11),(7,.conflictDup 3 6 5 8)])),(7,(dl 9999 [(1111,a444)] []))])),(5,.conflictDup 5 7 8 11),(7,.conflictDup 6 8 8 11)]))])
private theorem t73_ok : checkTreeNode 12 83 9 [1,3,0,8,0,0,6,0,0,5,2] [] subLbs_12 t73 = true := by
  dsimp only [t73, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t72_ok]; decide

private def t74 : CertTree := (.branch false b156 [(2,b157),(3,(.branch false b158 [(2,.conflictDup 0 5 3 7),(7,.conflictDup 4 6 6 8),(8,.conflictDup 3 5 8 11)])),(7,(.branch false (dl 9996 [(833,a234),(833,a225)] []) [(2,.conflictDup 0 3 5 7),(3,(.branch false b159 [(2,.conflictDup 1 5 3 7),(8,.conflictDup 3 8 5 11)])),(8,.conflictDup 6 8 8 10)])),(8,.conflictDup 5 7 8 10)])
private theorem t74_ok : checkTreeNode 12 83 10 [1,3,0,0,8,9,6,0,0,5,2] [] subLbs_12 t74 = true := by
  decide

private def t75 : CertTree := (.branch false b155 [(2,b73),(3,(.branch false (dl 9996 [(833,p 0x5d121071e318a1c318818c2),(833,a397)] []) [(2,(dl 9996 [(833,a457),(833,a399)] [])),(5,(.branch false b158 [(2,.conflictDup 0 4 4 7),(7,.conflictDup 3 6 5 8),(8,.conflictDup 5 7 8 10)])),(7,b76),(8,.conflictDup 3 5 8 11)])),(5,t74),(7,(.branch false (dl 9996 [(476,a218),(476,a153),(476,p 0xa4a478c62891c318818c2)] []) [(2,b161),(3,b76),(5,(.branch false (dl 9996 [(476,a224),(476,a234),(476,p 0x1494891c318818c2)] []) [(2,.conflictDup 0 3 6 8),(3,(.branch false b159 [(2,.conflictDup 0 5 3 7),(8,.conflictDup 3 8 5 11)])),(8,.conflictDup 4 8 6 11)])),(8,.conflictDup 6 8 8 10)])),(8,(.branch false b136 [(2,.conflictDup 0 3 8 10),(3,(.branch false b184 [(2,.conflictDup 1 3 8 10),(5,(.branch false b185 [(2,.conflictDup 1 4 4 7),(7,.conflictDup 3 6 5 8)])),(7,(dl 9999 [(1111,p 0x4c831439882c518828c2)] []))])),(5,.conflictDup 5 7 8 11),(7,.conflictDup 6 8 8 11)]))])
private theorem t75_ok : checkTreeNode 12 83 9 [1,3,0,0,8,0,6,0,0,5,2] [] subLbs_12 t75 = true := by
  dsimp only [t75, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t74_ok]; decide

private def t76 : CertTree := (.branch false (dl 10008 [(556,p 0x5d121071a29481c318818c2),(556,a412),(278,a278),(278,a239)] []) [(2,.conflictDup 0 3 5 7),(4,(.branch false (dl 10003 [(667,a203),(667,a403),(333,a281)] []) [(2,.conflictDup 1 5 3 7),(7,(.branch false b41 [(2,.conflictDup 1 4 4 7),(8,.conflictDup 3 8 5 11)])),(8,.conflictDup 4 6 8 11)])),(7,(.branch false b122 [(2,.conflictDup 1 3 5 7),(4,(.branch false b123 [(2,.conflictDup 0 6 3 8),(8,.conflictDup 3 6 6 9)])),(8,.conflictDup 6 8 8 10)])),(8,(.branch false b132 [(2,.conflictDup 1 3 5 7),(4,(.branch false b133 [(2,.conflictDup 0 4 4 7),(7,.conflictDup 3 6 6 9)])),(7,.conflictDup 6 8 8 11)]))])
private theorem t76_ok : checkTreeNode 12 83 10 [1,3,0,9,0,8,6,0,0,5,2] [] subLbs_12 t76 = true := by
  decide

private def t77 : CertTree := (.branch false (dl 10008 [(556,a410),(556,a411),(278,a277),(278,a327)] []) [(2,b176),(3,t76),(4,(.branch false b1 [(2,.conflictDup 0 3 5 7),(3,(.branch false b125 [(2,.conflictDup 1 5 3 7),(7,.conflictDup 4 6 6 8),(8,(.branch false b178 [(2,.conflictDup 0 3 8 10),(7,.conflictDup 4 7 7 9)]))])),(7,(.branch false b126 [(2,.conflictDup 1 3 5 7),(3,(.branch false b127 [(2,.conflictDup 0 6 3 8),(8,.conflictDup 3 6 6 9)])),(8,.conflictDup 6 8 8 10)])),(8,.conflictDup 4 6 8 11)])),(7,(.branch false b186 [(2,.conflictDup 0 3 5 7),(3,(.branch false b187 [(2,.conflictDup 1 3 5 7),(4,(.branch false b127 [(2,.conflictDup 1 6 3 8),(8,.conflictDup 3 7 5 9)])),(8,b102)])),(4,(.branch false b126 [(2,.conflictDup 1 3 5 7),(3,(.branch false b127 [(2,.conflictDup 1 6 3 8),(8,.conflictDup 3 7 5 9)])),(8,.conflictDup 4 8 6 11)])),(8,.conflictDup 6 8 8 10)])),(8,.conflictDup 5 7 8 10)])
private theorem t77_ok : checkTreeNode 12 83 9 [1,3,0,0,0,8,6,0,0,5,2] [] subLbs_12 t77 = true := by
  dsimp only [t77, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t76_ok]; decide

private def t78 : CertTree := (.branch false (dl 9996 [(952,a414),(476,a421)] []) [(2,(dl 10000 [(1250,p 0x94a47962108),(1250,p 0xb96940949c89e68a41842082102)] [])),(3,(.branch false (dl 9996 [(952,a408),(476,p 0x25291e294a1c318818c2)] []) [(2,.conflictDup 0 3 6 8),(4,b76),(5,(.branch false b187 [(2,.conflictDup 0 4 5 8),(4,(.branch false b188 [(2,.conflictDup 0 5 3 7),(8,.conflictDup 3 7 5 9)])),(8,.conflictDup 5 8 7 10)])),(8,(dl 9996 [(952,p 0x9a239482c518828c2),(476,p 0x1e294a1c318818c2)] []))])),(4,(.branch false (dl 9996 [(952,a153),(476,p 0x25290e63091c318818c2)] []) [(2,.conflictDup 0 3 6 8),(3,b76),(5,(.branch false b126 [(2,.conflictDup 1 3 6 8),(3,(.branch false b188 [(2,.conflictDup 0 5 3 7),(8,.conflictDup 3 7 5 9)])),(8,.conflictDup 4 7 6 9)])),(8,(dl 9996 [(952,p 0x990628f2c518828c2),(476,p 0xe63091c318818c2)] []))])),(5,(.branch false b186 [(2,.conflictDup 0 3 6 8),(3,(.branch false b187 [(2,.conflictDup 0 3 5 7),(4,(.branch false b127 [(2,.conflictDup 1 5 3 7),(8,.conflictDup 4 7 6 9)])),(8,(dl 9996 [(952,a407),(476,p 0x294a1c318818c2)] []))])),(4,(.branch false b126 [(2,.conflictDup 0 3 5 7),(3,(.branch false b127 [(2,.conflictDup 1 5 3 7),(8,.conflictDup 4 8 6 11)])),(8,.conflictDup 4 7 6 9)])),(8,.conflictDup 5 8 7 10)])),(8,.conflictDup 6 8 8 10)])
private theorem t78_ok : checkTreeNode 12 83 9 [1,3,0,0,0,0,6,8,0,5,2] [] subLbs_12 t78 = true := by
  decide

private def t79 : CertTree := (.branch false (dl 10008 [(556,a392),(556,a394),(278,a395),(278,a393)] []) [(2,(dl 10000 [(1250,a96),(2500,a89),(1250,p 0x174c841c79a58841842082102)] [])),(3,t73),(4,t75),(5,t77),(7,t78),(8,(.branch false b134 [(2,.conflictDup 0 3 8 10),(3,(.branch false b135 [(2,.conflictDup 1 3 8 10),(4,(.branch false b184 [(2,.conflictDup 0 3 8 11),(5,(.branch false b185 [(2,.conflictDup 2 4 4 6),(7,.conflictDup 4 7 7 11)])),(7,.conflictDup 3 5 7 9)])),(5,(.branch false (dl 10000 [(714,p 0x2e520e21061e314824418820c2),(1429,p 0x1321071a294824318818c2)] []) [(2,.conflictDup 0 3 8 11),(4,(.branch false (dl 10000 [(714,p 0x5ca41c420c24418820c2),(1429,a322)] []) [(2,.conflictDup 0 5 3 7),(7,.conflictDup 3 7 5 9)])),(7,(dl 10000 [(714,a287),(1429,a459)] []))])),(7,(dl 10002 [(1667,p 0x89e314824418820c2)] []))])),(4,b136),(5,.conflictDup 5 7 8 11),(7,.conflictDup 6 8 8 11)]))])
private theorem t79_ok : checkTreeNode 12 83 8 [1,3,0,0,0,0,6,0,0,5,2] [] subLbs_12 t79 = true := by
  dsimp only [t79, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t73_ok, t75_ok, t77_ok, t78_ok]; decide

private def t80 : CertTree := (.advance 9 11 t79)
private theorem t80_ok : checkTreeNode 12 83 7 [1,3,0,0,0,0,6,0,0,5,2] [] subLbs_12 t80 = true := by
  dsimp only [t80, checkTreeNode]; rw [t79_ok]; decide

private def t81 : CertTree := (.branch false (dl 10003 [(1429,p 0xb96941320e60e728d2c418820c2)] []) [(2,(.branch false b48 [(3,b169),(6,.conflictDup 4 6 6 8),(8,.conflictDup 4 6 7 9)])),(3,(.branch false b33 [(2,b169),(6,.conflictDup 3 5 5 7),(8,.conflictDup 4 6 7 9)])),(6,(.branch false b66 [(2,(.branch false b67 [(3,.conflictDup 0 4 4 7),(8,.conflictDup 4 8 6 10)])),(3,(.branch false b29 [(2,.conflictDup 0 6 3 8),(8,.conflictDup 3 6 6 9)])),(8,.conflictDup 4 7 6 9)])),(8,.conflictDup 4 6 8 11)])
private theorem t81_ok : checkTreeNode 12 83 10 [1,3,0,0,9,8,0,6,0,5,2] [] subLbs_12 t81 = true := by
  decide

private def t82 : CertTree := (.branch false (dl 10003 [(1429,p 0x172d282641cc3cd2c418820c2),(1429,a115)] []) [(2,(dl 9997 [(1538,a301),(769,a296),(769,p 0xb96941320e61e58841842082102)] [])),(3,(.branch false b150 [(2,b151),(4,(.branch false b33 [(2,b143),(6,.conflictDup 3 5 5 7),(8,.conflictDup 4 6 8 11)])),(6,(.branch false b189 [(2,.conflictDup 0 4 5 8),(4,(.branch false b29 [(2,.conflictDup 0 6 3 8),(8,.conflictDup 3 6 6 9)])),(8,.conflictDup 5 8 7 11)])),(8,b37)])),(4,t81),(6,(.branch false b190 [(2,b181),(3,(.branch false b189 [(2,.conflictDup 0 3 6 8),(4,(.branch false b191 [(2,.conflictDup 1 6 3 8),(8,.conflictDup 4 8 6 11)])),(8,.conflictDup 5 7 7 9)])),(4,(.branch false b192 [(2,.conflictDup 0 3 6 8),(3,(.branch false b191 [(2,.conflictDup 1 6 3 8),(8,.conflictDup 4 7 6 9)])),(8,.conflictDup 4 8 6 11)])),(8,.conflictDup 5 8 7 11)])),(8,b144)])
private theorem t82_ok : checkTreeNode 12 83 9 [1,3,0,0,0,8,0,6,0,5,2] [] subLbs_12 t82 = true := by
  dsimp only [t82, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t81_ok]; decide

private def t83 : CertTree := (.branch false (dl 10005 [(870,a388),(870,p 0x172d281293913cd24418820c2),(435,p 0x172d2816939144d2c518828c2),(870,a422)] []) [(2,(dl 10005 [(870,a388),(870,p 0xb96940949c89e68841842082102),(435,p 0xb96940b49c8a268a41852082902),(870,a384)] [])),(3,(.branch false (dl 10003 [(1429,a388),(1429,a123)] []) [(2,.conflictDup 0 3 6 8),(4,b80),(5,(.branch false b189 [(2,.conflictDup 0 4 5 8),(4,(.branch false b29 [(2,.conflictDup 2 4 4 6),(8,.conflictDup 5 7 7 9)])),(8,.conflictDup 5 8 7 11)])),(8,(dl 10003 [(1429,a388),(1429,a440)] []))])),(4,(.branch false b78 [(2,.conflictDup 0 3 6 8),(3,b80),(5,(.branch false b81 [(2,.conflictDup 1 3 6 8),(3,(.branch false b188 [(2,.conflictDup 0 4 4 7),(8,.conflictDup 4 8 6 11)])),(8,.conflictDup 5 8 7 11)])),(8,(dl 9999 [(1111,p 0x890628d2c518828c2)] []))])),(5,(.branch false b190 [(2,.conflictDup 0 3 6 8),(3,(.branch false b189 [(2,.conflictDup 1 3 6 8),(4,(.branch false b191 [(2,(.branch false (dl 10003 [(1429,p 0x5cb4a04a4e)] []) [(8,.conflictDup 0 7 4 11)])),(8,.conflictDup 5 8 7 10)])),(8,.conflictDup 5 7 7 9)])),(4,(.branch false b192 [(2,.conflictDup 1 3 6 8),(3,(.branch false b191 [(2,.conflictDup 0 4 4 7),(8,.conflictDup 4 8 6 11)])),(8,.conflictDup 5 7 7 9)])),(8,.conflictDup 5 8 7 11)])),(8,.conflictDup 6 8 8 10)])
private theorem t83_ok : checkTreeNode 12 83 9 [1,3,0,0,0,0,8,6,0,5,2] [] subLbs_12 t83 = true := by
  decide

private def t84 : CertTree := (.branch false b137 [(2,(dl 10001 [(1111,a418),(1667,a419),(556,p 0x1725282279a2108)] [])),(3,b44),(4,(.branch false b62 [(2,b138),(3,(.branch false (dl 10003 [(1429,a165),(1429,a429)] []) [(2,(dl 10003 [(1429,a447),(1429,a429)] [])),(5,(.branch false b33 [(2,b143),(6,.conflictDup 3 6 5 8),(8,.conflictDup 3 5 7 9)])),(6,b80),(8,.conflictDup 3 5 8 11)])),(5,(.branch false b64 [(2,(.branch false b48 [(3,b143),(6,.conflictDup 4 6 6 8),(8,.conflictDup 4 6 7 9)])),(3,(.branch false b33 [(2,b143),(6,.conflictDup 4 6 6 8),(8,.conflictDup 4 6 7 9)])),(6,(.branch false b66 [(2,(.branch false b67 [(3,.conflictDup 0 4 4 7),(8,.conflictDup 4 8 6 10)])),(3,.conflictDup 3 5 5 7),(8,.conflictDup 4 7 6 9)])),(8,.conflictDup 4 6 8 11)])),(6,(.branch false b78 [(2,b79),(3,b80),(5,(.branch false b81 [(2,.conflictDup 0 3 6 8),(3,.conflictDup 3 5 5 7),(8,.conflictDup 4 8 6 11)])),(8,.conflictDup 6 8 8 10)])),(8,b69)])),(5,t82),(6,t83),(8,b145)])
private theorem t84_ok : checkTreeNode 12 83 8 [1,3,0,0,0,0,0,6,0,5,2] [] subLbs_12 t84 = true := by
  dsimp only [t84, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t82_ok, t83_ok]; decide

private def t85 : CertTree := (.advance 9 11 t84)
private theorem t85_ok : checkTreeNode 12 83 7 [1,3,0,0,0,0,0,6,0,5,2] [] subLbs_12 t85 = true := by
  dsimp only [t85, checkTreeNode]; rw [t84_ok]; decide

private def t86 : CertTree := (.branch false (dl 9994 [(526,p 0x5d75d344f34518828c2),(526,a426),(526,p 0x5d74513cd24418820c2)] []) [(2,(dl 10000 [(1000,p 0x2e8a279a2908),(1000,a427),(1000,a425)] [])),(3,t53),(4,t62),(5,t71),(6,t80),(7,t85),(8,b193)])
private theorem t86_ok : checkTreeNode 12 83 6 [1,3,0,0,0,0,0,0,0,5,2] [] subLbs_12 t86 = true := by
  dsimp only [t86, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t53_ok, t62_ok, t71_ok, t80_ok, t85_ok]; decide

private def t87 : CertTree := (.branch false (dl 9994 [(526,p 0x175d75d344f34518828c2),(526,a108),(526,p 0x175d74513cd24418820c2)] []) [(2,(dl 10000 [(1250,p 0xbaeba689e68a41842082102),(1250,p 0xba689e7962108)] [])),(3,t8),(4,t14),(5,t32),(6,t41),(7,t46),(8,t48),(9,t86)])
private theorem t87_ok : checkTreeNode 12 83 5 [1,3,0,0,0,0,0,0,0,0,2] [] subLbs_12 t87 = true := by
  dsimp only [t87, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t8_ok, t14_ok, t32_ok, t41_ok, t46_ok, t48_ok, t86_ok]; decide

private def t88 : CertTree := (.advance 0 2 t87)
private theorem t88_ok : checkTreeNode 12 83 4 [1,3,0,0,0,0,0,0,0,0,2] [] subLbs_12 t88 = true := by
  dsimp only [t88, checkTreeNode]; rw [t87_ok]; decide

private def t89 : CertTree := (.branch false (dl 10004 [(732,a199),(244,p 0x2ebaa890628f34518828c2),(244,a198),(244,p 0x2ebae992628f34618830c2)] []) [(2,(dl 10000 [(1250,a441),(625,p 0x175d544831478c41852082902),(625,a46)] [])),(3,(dl 10000 [(1000,p 0x175d5448314398834518828c2),(1000,a463)] [])),(5,(.advance 9 11 (.branch false b194 [(2,b170),(3,b195),(6,b196),(7,(.advance 4 6 (.branch false b197 [(2,(dl 9999 [(2727,a211),(909,a464)] [])),(3,(dl 10000 [(10000,p 0x12948739c18c6)] [])),(6,(dl 9998 [(526,a34),(1053,a250),(526,p 0x172d2812938f34518828c2)] [])),(8,(.branch false b198 [(2,.conflictDup 0 3 8 10),(3,b70),(6,.conflictDup 5 8 7 11)]))]))),(8,b51)]))),(6,(dl 9996 [(833,p 0x175ca41c890628f2c518828c2),(833,a466)] [])),(7,(.advance 9 11 (.branch false (dl 9997 [(571,a227),(571,p 0x172d282e990628f34518828c2),(286,p 0x172d2826890628d2c518828c2)] []) [(2,(dl 9999 [(909,a229),(909,a164)] [])),(3,(dl 10005 [(690,a166),(345,p 0xb96941344831431882c518828c2)] [])),(5,(.branch false (dl 9997 [(571,a134),(571,a209),(286,p 0xb96941320e610728d2c518828c2)] []) [(2,(dl 9999 [(909,a467),(909,p 0x5cb4a0990730839468a41852082902)] [])),(3,b65),(6,(.branch false (dl 9997 [(571,a34),(571,a217),(286,p 0x172d2812938d2c518828c2)] []) [(2,(.advance 4 6 (.branch false (dl 9999 [(909,a451),(909,p 0xb96940949c68a41852082902)] []) [(3,.conflictDup 0 3 3 5),(8,.conflictDup 5 8 7 10)]))),(3,(dl 9997 [(571,a36),(571,a122),(286,a205)] [])),(8,.conflictDup 5 8 7 11)])),(8,(.branch false (dl 10000 [(2500,p 0x111ce60e728d24318818c2)] []) [(2,.conflictDup 0 3 8 10),(3,.conflictDup 3 6 7 10),(6,.conflictDup 4 7 7 10)]))])),(6,(dl 10010 [(455,a468),(455,a219),(455,a450)] [])),(8,(dl 9997 [(571,a170),(571,p 0x2e990628f34518828c2),(286,p 0x26890628d2c518828c2)] []))]))),(8,(dl 9993 [(1000,a235),(333,p 0xbaa890628f34518828c2),(333,p 0xbae990628f34518828c2),(333,a191)] []))])
private theorem t89_ok : checkTreeNode 12 83 7 [1,4,0,0,3,0,0,0,0,6,2] [] subLbs_12 t89 = true := by
  decide

private def t90 : CertTree := (.branch false (dl 10004 [(732,a127),(244,p 0xbaebaa890628f34518828c2),(244,a126),(244,p 0xbaebae992628f34618830c2)] []) [(2,(dl 10001 [(1095,a128),(511,p 0x5d75d544831478c41852082902),(73,p 0x5d75d74c831478c41852082902),(73,p 0x5d75d74c931478c41862083102),(438,a129)] [])),(3,(dl 10007 [(312,p 0x5d75d5448314398834518828c2),(313,a130),(313,p 0x5d75d74c9314398834618830c2)] [])),(5,b46),(6,(dl 9997 [(769,p 0x5d75cb41c990628f34518828c2),(769,p 0x5d744841c78c628b1c318818c2)] [])),(7,b60),(8,(dl 10001 [(950,p 0x5cb5249a278c628b1c318818c2),(317,p 0x5cb524baa890628f34518828c2),(317,a171),(45,p 0x5cb524bae992628f34618830c2),(271,a172)] [])),(9,t89)])
private theorem t90_ok : checkTreeNode 12 83 6 [1,4,0,0,3,0,0,0,0,0,2] [] subLbs_12 t90 = true := by
  dsimp only [t90, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t89_ok]; decide

private def t91 : CertTree := (.advance 0 2 t90)
private theorem t91_ok : checkTreeNode 12 83 5 [1,4,0,0,3,0,0,0,0,0,2] [] subLbs_12 t91 = true := by
  dsimp only [t91, checkTreeNode]; rw [t90_ok]; decide

private def t92 : CertTree := (.branch false (dl 10007 [(233,a461),(116,a462),(465,p 0x175d75d120c51e6962882),(233,p 0x175d344f1cc51638e1882),(465,p 0x175d344f18c51638e1882),(233,p 0x175d755120c51e6962882),(233,p 0x175d544f1cc51a48e1882)] []) [(1,t91),(2,(dl 10003 [(185,a461),(185,p 0x2eba689e398a14840e1882),(741,p 0x2eba689e318a14840e1882),(556,p 0xbaebaa890628f1883162882),(185,p 0xbaebae990628f1883162882)] [])),(3,(dl 10007 [(233,a461),(116,a462),(465,p 0xbaebae89062873106962882),(233,p 0x5d74d13c731438e1882),(465,p 0x5d74d13c631438e1882),(233,p 0xbaebaa89062873106962882),(233,p 0xbaeaa278e628631048e1882)] [])),(5,(dl 10004 [(402,p 0x5a9421080a1082),(517,p 0xbae9a239cc1ce51638e1882),(460,p 0xbaebaa41cc20e51e6962882),(460,p 0xbaeaa239cc1ce51a48e1882),(115,p 0xbaeba641cc1ce51a5922082),(115,p 0xbaebae49cc20e51e6962882)] [])),(6,(dl 9998 [(385,a462),(769,p 0xbaeb96839120c51e6962882),(769,p 0xbae990838f1cc51638e1882)] [])),(7,(dl 10008 [(556,a469),(556,p 0xbae4a5044f18c51638e1882),(556,p 0xbae5a505d320c51e6962882),(278,p 0xbae5a5055120c51a6962882)] [])),(8,(dl 9996 [(588,p 0xb96a4975d120c51e6962882),(588,p 0xb96a49344f18c51638e1882),(588,p 0xb96a49544f1cc51a48e1882)] [])),(9,(.branch false (dl 10007 [(233,a470),(116,a471),(465,a13),(233,p 0x5d344f1cc51638e1882),(465,a472),(233,p 0x5d755120c51e6962882),(233,p 0x5d544f1cc51a48e1882)] []) [(1,.conflictDup 0 2 9 11),(2,(dl 9996 [(833,p 0xba689e398a14840e1882),(833,a473)] [])),(3,(dl 9996 [(714,a471),(714,a48),(714,p 0x2eaa278e628631048e1882)] [])),(5,(dl 10007 [(263,a471),(263,p 0x2e9a239cc1ce51638e1882),(395,a474),(789,p 0x2eaa239cc1ce51a48e1882),(132,a475),(395,a476)] [])),(6,(dl 9998 [(385,a471),(769,a51),(769,a477)] [])),(7,(dl 10003 [(714,a471),(1429,a478)] [])),(8,(dl 9996 [(294,a471),(588,a52),(588,a479),(588,p 0x1544f1cc51a48e1882)] []))]))])
private theorem t92_ok : checkTreeNode 12 83 4 [1,0,0,0,3,0,0,0,0,0,2] [] subLbs_12 t92 = true := by
  dsimp only [t92, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t91_ok]; decide

private def t93 : CertTree := (.advance 9 11 (.branch false b199 [(2,b24),(4,(.branch false (dl 10007 [(625,a453),(625,a317),(313,p 0xbaeb96730839441c834618830c2)] []) [(2,(dl 10007 [(625,a320),(625,a319),(313,p 0xbaeb96730839441c8)] [])),(6,(dl 10007 [(625,a454),(625,a321),(313,p 0x5d72d07168308414420834618830c2)] [])),(7,b200),(8,.conflictDup 3 5 8 10)])),(6,(dl 9996 [(811,a313),(270,a237),(270,a240)] [])),(7,(dl 10005 [(966,a116),(276,p 0xb9694172ce626414834618830c2),(69,p 0xb96941524e62241483c618830c2)] [])),(8,(.branch false b109 [(2,.conflictDup 0 3 8 10),(4,.conflictDup 3 5 8 11),(6,(.branch false (dl 10002 [(1667,p 0x2e420e21061e314824418820c2)] []) [(2,.conflictDup 1 3 8 10),(4,(.branch false (dl 10002 [(1667,p 0x5c841c420c24418820c2)] []) [(2,.conflictDup 0 4 4 7),(7,.conflictDup 3 7 6 9)])),(7,b102)])),(7,b110)]))]))
private theorem t93_ok : checkTreeNode 12 83 8 [1,4,0,7,0,3,0,0,0,6,2] [] subLbs_12 t93 = true := by
  decide

private def t94 : CertTree := (.advance 9 11 (.branch false b194 [(2,b170),(3,(dl 10002 [(741,p 0xbae992730839439c834618830c2),(370,a204),(2593,a114),(370,p 0x2e89e39cc1c318818c2)] [])),(6,b201),(7,(.advance 4 6 (.branch false b197 [(2,(.branch false b202 [(3,(dl 10003 [(1429,a29),(1429,p 0x25291e39cc)] [])),(6,.conflictDup 1 3 5 7),(8,(.branch false (dl 10000 [(5000,p 0x3c73982108)] []) [(3,.conflictDup 0 4 7 11),(6,.conflictDup 0 3 5 7)]))])),(3,(dl 9996 [(333,a298),(500,p 0x5cb4a0a92730839439c834618830c2)] [])),(6,b131),(8,(.branch false b198 [(2,.conflictDup 0 3 8 10),(3,.conflictDup 3 5 8 11),(6,(dl 9999 [(3333,p 0xd1c318818c2)] []))]))]))),(8,(dl 10002 [(1667,p 0x2678e730d1c318818c2),(1667,a208),(1667,p 0x4d11ce60e728d1c318818c2)] []))]))
private theorem t94_ok : checkTreeNode 12 83 8 [1,4,0,0,7,3,0,0,0,6,2] [] subLbs_12 t94 = true := by
  decide

private def t95 : CertTree := (.branch false b4 [(2,(dl 10001 [(1216,a54),(541,a310),(541,p 0x134511ce61a2108),(135,p 0x174d120e61e68c41842082102)] [])),(3,t93),(4,t94),(6,(.advance 9 11 (.branch false b115 [(2,b176),(3,(.advance 5 7 (.branch false (dl 10001 [(1000,a62),(333,a239),(667,a329)] []) [(2,(dl 10001 [(1000,a63),(333,a63),(667,a330)] [])),(4,(dl 10001 [(1000,a64),(333,a281),(667,p 0x175c941c420c24418820c2)] [])),(7,(dl 10008 [(968,a331),(323,a283)] [])),(8,(.branch false (dl 10002 [(1667,a284),(1667,a285)] []) [(2,.conflictDup 0 3 8 10),(4,(dl 10002 [(1667,p 0x4c841c420c24418820c2),(1667,a208)] [])),(7,.conflictDup 6 8 8 11)]))]))),(4,b12),(7,(dl 10000 [(2500,a196),(2500,p 0x2e4a503cb24318818c2)] [])),(8,(dl 9999 [(3333,a60),(3333,a196),(3333,a291)] []))]))),(7,(.advance 9 11 (.branch false b203 [(2,b118),(3,b95),(4,(.branch false (dl 10002 [(1667,p 0xb96941120e610728d24418820c2)] []) [(2,b202),(3,(dl 10000 [(800,a297),(400,a298)] [])),(6,(dl 9996 [(588,a34),(588,p 0x5cb4a05a4e2d261292913c618830c2)] [])),(8,b87)])),(6,(dl 9990 [(370,a67),(370,p 0x52523491c318818c2),(370,a300),(370,a337)] [])),(8,b96)]))),(8,b204)])
private theorem t95_ok : checkTreeNode 12 83 7 [1,4,0,0,0,3,0,0,0,6,2] [] subLbs_12 t95 = true := by
  dsimp only [t95, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t93_ok, t94_ok]; decide

private def t96 : CertTree := (.branch false b82 [(2,b83),(3,(dl 10002 [(1667,p 0x5d75d120e61e394824418820c2)] [])),(4,(dl 9994 [(160,p 0x5d75d72ce612729134618830c2),(374,p 0x5d75d524e610728f34618830c2),(695,p 0x174c842018c6),(267,p 0xb5284210),(963,p 0x5d74d11ce60e728d1c318818c2)] [])),(6,b88),(7,(dl 10002 [(1667,p 0x5d72d282241cc44d24418820c2)] [])),(8,b97),(9,t95)])
private theorem t96_ok : checkTreeNode 12 83 6 [1,4,0,0,0,3,0,0,0,0,2] [] subLbs_12 t96 = true := by
  dsimp only [t96, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t95_ok]; decide

private def t97 : CertTree := (.advance 0 2 t96)
private theorem t97_ok : checkTreeNode 12 83 5 [1,4,0,0,0,3,0,0,0,0,2] [] subLbs_12 t97 = true := by
  dsimp only [t97, checkTreeNode]; rw [t96_ok]; decide

private def t98 : CertTree := (.branch false (dl 10000 [(1000,p 0x175d744839879a4922082),(1000,p 0x175d344839879a48e1882)] []) [(1,t97),(2,(dl 10001 [(667,p 0xbae9a241cc3cd10830e1882),(1000,p 0xbaeba641cc3cd1483122082),(333,p 0x2e9a278e730d10840e1882)] [])),(3,(dl 10002 [(1667,p 0xbaeba241cc3c72904922082)] [])),(4,(dl 9995 [(463,p 0xbae9a241cc1ce51a48e1882),(370,p 0x5d74511ce61638e1882),(370,p 0xbaeba649cc20e51e69a3082),(185,p 0x5d321080a1082),(648,p 0xbaeba241cc1ce51a48e1882)] [])),(6,(dl 10002 [(952,p 0xbae990838841879a48e1882),(40,p 0x2d4a10840b10840a1082),(317,p 0x2e4a5210840a1082),(635,a481),(119,p 0xbaeb96838b41889e6922082),(159,p 0xbaeb96838b41889e7922082)] [])),(7,(dl 10002 [(1667,p 0xbae5a5044839889a4922082)] [])),(8,(dl 10000 [(500,p 0xb96a49344839879a48e1882),(750,p 0xb96a4974c839879a5922082),(250,p 0xb96a4913c739869638a1082),(250,p 0xb96a4933c739869238e1882),(250,p 0xb96a4974c939879e5922082)] [])),(9,(.branch false b3 [(1,.conflictDup 0 2 9 11),(2,(dl 9994 [(268,p 0xaa278e730d10840e1882),(893,a76),(446,a75),(89,p 0x2ebae59cc4cf1c831a3082),(89,p 0x2ebae59cc4d11c831a3082)] [])),(3,(dl 10000 [(921,a77),(263,a78),(132,p 0x2e9a241cc3c62904922082),(132,p 0xf1ce60a1082),(263,p 0x2e89e39cc34529038a1082)] [])),(4,(dl 10004 [(705,a79),(256,p 0x2239ce10840a1082),(256,a476),(385,a482),(449,p 0x2e99e39cc1ce51a48e1882),(513,a80)] [])),(6,(dl 10005 [(435,p 0x2e990838841879a48e1882),(435,p 0x2e890838841879a4922082),(435,p 0x4a5210840a1082),(435,p 0x2eb96838b41889e6962082),(435,p 0x2e890838841879248e1882)] [])),(7,(dl 10005 [(769,a85),(220,p 0x529438a1082),(220,p 0x2e5a505cb3988a269a3082),(440,p 0x2e5a5044839889a4921882),(110,p 0x4a5244839869238e1882)] [])),(8,b205)]))])
private theorem t98_ok : checkTreeNode 12 83 4 [1,0,0,0,0,3,0,0,0,0,2] [] subLbs_12 t98 = true := by
  dsimp only [t98, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t97_ok]; decide

private def t99 : CertTree := (.advance 9 11 (.branch false (dl 9994 [(263,a456),(263,p 0x175cb41c99e39482c518828c2),(263,a213),(263,p 0x174c941c89e314824418820c2),(526,p 0x1754941c89e39482c418820c2)] []) [(2,b39),(4,(dl 10000 [(625,a213),(625,p 0xbaa4a0e44731439882c418820c2),(625,a397)] [])),(5,(.branch false (dl 10010 [(455,a412),(455,a354),(455,p 0xbaa4a0e21061e39482c418820c2)] []) [(2,b27),(4,(.branch false (dl 10005 [(435,a403),(870,p 0x1754941c420c2c418820c2)] []) [(2,.conflictDup 1 4 4 7),(7,(dl 10005 [(435,a404),(870,p 0x5ca4a04a4e2c418820c2)] [])),(8,.conflictDup 3 5 8 10)])),(7,(dl 10005 [(667,a405),(667,a355)] [])),(8,(.branch false (dl 10010 [(455,p 0x2e5a0e25062239482c518828c2),(455,a356),(455,p 0x2a4a0e21061e39482c418820c2)] []) [(2,.conflictDup 0 3 8 10),(4,.conflictDup 3 5 8 11),(7,(dl 10010 [(455,a407),(455,a287),(455,a345)] []))]))])),(7,(dl 10005 [(667,a408),(667,p 0xb92940949c89e314824418820c2)] [])),(8,(.branch false (dl 10001 [(909,a347),(455,a486),(455,a388)] []) [(2,.conflictDup 0 3 8 10),(4,.conflictDup 3 5 8 11),(5,(.branch false (dl 10001 [(909,p 0x2e5a0e25061e39482c518828c2),(455,p 0x1121071a294824318818c2)] []) [(2,.conflictDup 1 3 8 10),(4,(.branch false (dl 10001 [(909,a416),(455,a487)] []) [(2,.conflictDup 0 4 4 7),(7,.conflictDup 4 7 6 9)])),(7,(dl 10001 [(909,p 0x1e39482c518828c2),(455,a459)] []))])),(7,(dl 10001 [(909,p 0x99e39482c518828c2),(455,p 0x79a294824318818c2),(455,a388)] []))]))]))
private theorem t99_ok : checkTreeNode 12 83 8 [1,4,0,7,0,0,3,0,0,6,2] [] subLbs_12 t99 = true := by
  decide

private def t100 : CertTree := (.branch false (dl 10005 [(690,a394),(345,p 0x2e890838f3cb24318818c2),(345,p 0x2e99283913cb24418820c2),(345,a485)] []) [(2,(dl 10000 [(2000,p 0x174c941c89e58841842082102)] [])),(3,t99),(4,b206),(5,(.advance 9 11 (.branch false b207 [(2,b176),(3,(.advance 5 7 (.branch false b208 [(2,b209),(4,(.branch false b210 [(2,.conflictDup 2 4 4 7),(7,(dl 9999 [(606,a404),(303,p 0x172d2816938b4984a4a3c718838c2)] [])),(8,.conflictDup 4 6 8 10)])),(7,b130),(8,(.branch false b211 [(2,.conflictDup 0 3 8 10),(4,.conflictDup 4 6 8 11),(7,(dl 10000 [(625,p 0x22394834518828c2),(625,a287)] []))]))]))),(4,b196),(7,b129),(8,(dl 9997 [(526,p 0x5cb41c4a0c44f2c418820c2),(2105,a291),(1579,a272),(2105,a196)] []))]))),(7,(dl 10005 [(690,a414),(345,p 0x16948f3cb24318818c2),(345,p 0x1725281293913cb24418820c2),(345,a485)] [])),(8,(.advance 9 11 (.branch false (dl 9998 [(833,a97),(417,p 0x890838f34b24318818c2),(833,a488),(417,a384)] []) [(2,.conflictDup 1 3 8 10),(3,(.branch false (dl 9999 [(909,a486),(909,a489),(909,a388)] []) [(2,.conflictDup 0 3 8 11),(4,(dl 10001 [(455,a490),(909,a415)] [])),(5,.conflictDup 5 7 8 10),(7,.conflictDup 6 8 8 10)])),(4,b212),(5,(dl 9997 [(1538,a69),(769,p 0x5cb41c420c3cf2c418820c2)] [])),(7,(dl 9998 [(833,a417),(417,p 0xf34b24318818c2),(833,p 0x113cf2c418820c2),(417,a384)] []))])))])
private theorem t100_ok : checkTreeNode 12 83 7 [1,4,0,0,0,0,3,0,0,6,2] [] subLbs_12 t100 = true := by
  dsimp only [t100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t99_ok]; decide

private def t101 : CertTree := (.branch false (dl 10005 [(690,a341),(345,p 0xbae890838f3cb24318818c2),(345,p 0xbae99283913cb24418820c2),(345,a484)] []) [(2,(dl 10005 [(690,p 0x5d75cb41c9a278a41852082902),(345,p 0x175d121071e7962106),(345,p 0x5d74c941c89e58841842082102),(345,p 0x5c94a47962108)] [])),(3,(dl 10000 [(625,p 0x5d75cb41c99e39482c518828c2),(625,p 0x5d754941c89e39482c418820c2)] [])),(4,(dl 9997 [(769,p 0x5d75cb41c990628f2c518828c2),(769,p 0x5d744841c78e628b24318818c2)] [])),(5,(dl 10000 [(1000,a351),(1000,p 0x5d754941c420c3cf24418820c2)] [])),(7,(dl 10005 [(690,a358),(345,p 0xb96948f3cb24318818c2),(345,p 0x5d725281293913cb24418820c2),(345,a484)] [])),(8,(dl 10007 [(385,p 0x2d4a1e59218c6),(385,p 0x5cb524b9683933cf2c518820c2),(385,a361),(769,a363)] [])),(9,t100)])
private theorem t101_ok : checkTreeNode 12 83 6 [1,4,0,0,0,0,3,0,0,0,2] [] subLbs_12 t101 = true := by
  dsimp only [t101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t100_ok]; decide

private def t102 : CertTree := (.advance 0 2 t101)
private theorem t102_ok : checkTreeNode 12 83 5 [1,4,0,0,0,0,3,0,0,0,2] [] subLbs_12 t102 = true := by
  dsimp only [t102, checkTreeNode]; rw [t101_ok]; decide

private def t103 : CertTree := (.branch false (dl 10004 [(122,p 0x175d32107227964922082),(122,a483),(610,p 0x175d72d072689e5962882),(244,p 0x175d121071e79648e1882),(122,p 0x175d72d072689e5922082),(488,p 0x175d121071e69648e1882),(244,a469)] []) [(1,t102),(2,(dl 10004 [(426,p 0xbae99083913cb1083122082),(532,p 0xbaeb96839344f1483162882),(213,p 0xbae890838f3cb10830e1882),(106,p 0xbaeb96839344f1483122082),(213,p 0xbae890838f34b10830e1882),(213,p 0x2eba2420e3cd14840e1882)] [])),(3,(dl 10003 [(1429,p 0xbaeb9283913c72905922082)] [])),(4,(dl 9997 [(769,p 0xbaeb96839320c51e5962882),(769,p 0xbae890838f1cc51648e1882)] [])),(5,(dl 9994 [(333,a481),(333,p 0x5a9410840a1082),(667,p 0x5d744841c79648e1882),(444,p 0xbaeb96838941889e5922082),(222,p 0xbaeb96838941889e6962882)] [])),(7,(dl 10004 [(122,p 0x5d72528227964922082),(122,a483),(610,p 0xbae5a502d272689e5962882),(244,p 0x172d291e79648e1882),(122,p 0xbae5a502d272689e5922082),(488,p 0x172d291e69648e1882),(244,a469)] [])),(8,(dl 9996 [(833,p 0xb96a49121071e79648e1882),(833,p 0xb96a4972d072679e5962082)] [])),(9,(.branch false (dl 9998 [(182,p 0x318c10840a1082),(636,p 0x5d72d072689e5962882),(91,p 0x5d72d072689e5922082),(727,a87),(182,a491),(182,p 0x5d121072279648e1882)] []) [(1,.conflictDup 0 2 9 11),(2,(dl 10008 [(644,a98),(297,p 0x2e89083913cb10830e1882),(495,a492),(149,a493),(50,p 0x2a890838f2c910830e1882),(248,p 0x2eb9483913cb1483122082)] [])),(3,b213),(4,(dl 9997 [(769,p 0x2eb96839320c51e6962882),(769,a50)] [])),(5,(dl 9998 [(472,p 0x10840a1082),(377,p 0x2eb96838941889e5922082),(660,a99),(472,a82),(283,p 0x2eb96838941889e6962882)] [])),(7,(dl 10000 [(1000,p 0x2e5a502d272689e5962882),(1000,a491)] [])),(8,(dl 9994 [(111,p 0x172d072689e5962882),(333,p 0x172d072689e5922082),(1111,a101),(444,a494),(222,p 0x172d072689e6962882)] []))]))])
private theorem t103_ok : checkTreeNode 12 83 4 [1,0,0,0,0,0,3,0,0,0,2] [] subLbs_12 t103 = true := by
  dsimp only [t103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t102_ok]; decide

private def t104 : CertTree := (.branch false b216 [(2,(.branch false (dl 10006 [(417,a42),(1250,a27),(417,a28)] []) [(3,(dl 10002 [(1667,a29),(1667,a514)] [])),(6,(.advance 4 6 (.branch false (dl 10003 [(667,a44),(1333,a30)] []) [(3,.conflictDup 0 3 3 5),(8,.conflictDup 1 3 8 10)]))),(8,.conflictDup 1 3 8 11)])),(3,(.branch false (dl 9999 [(909,a31),(909,p 0x14948739c18c6)] []) [(2,(dl 9999 [(909,a43),(909,p 0xa4a439ce)] [])),(6,(.advance 4 6 (.branch false b215 [(2,.conflictDup 1 5 3 7),(8,.conflictDup 3 7 6 9)]))),(8,.conflictDup 3 5 8 10)])),(6,(.branch false b2 [(2,.conflictDup 0 3 5 7),(3,(.advance 4 6 (.branch false b215 [(2,.conflictDup 1 6 3 8),(8,.conflictDup 4 7 7 9)]))),(8,(dl 9999 [(3333,a335),(3333,a196)] []))])),(8,b198)])
private theorem t104_ok : checkTreeNode 12 83 10 [1,6,0,0,4,8,0,9,0,3,2] [] subLbs_12 t104 = true := by
  decide

private def t105 : CertTree := (.branch false (dl 9997 [(769,a20),(769,a139)] []) [(2,(.branch false (dl 9997 [(2105,a511),(526,p 0xbae990730839478c41852082902),(1579,a512)] []) [(3,(dl 9997 [(2105,p 0x2e89e39cc),(526,p 0xbae990730839439c8),(1579,a512)] [])),(6,(dl 9997 [(2105,p 0x5c84202908),(526,p 0x5d7250710830841478c41852082902),(1579,a208)] [])),(7,(.branch false (dl 9997 [(526,p 0x5a523c73982908),(526,a464),(1579,a27)] []) [(3,.conflictDup 1 3 3 5),(6,(.advance 4 6 (.branch false (dl 9997 [(2105,a30),(526,p 0xb96940949c78c41852082902)] []) [(3,.conflictDup 0 5 4 8),(8,.conflictDup 4 7 7 9)]))),(8,.conflictDup 0 3 8 11)])),(8,.conflictDup 1 3 8 11)])),(3,(dl 9999 [(909,a22),(909,p 0x1544739c18c6)] [])),(6,(.branch false b214 [(2,.conflictDup 0 3 5 7),(3,(.branch false (dl 9999 [(909,a513),(909,p 0x54842018c6)] []) [(2,.conflictDup 1 5 3 7),(7,(.advance 4 6 (.branch false b215 [(2,.conflictDup 0 6 3 8),(8,(.advance 3 5 (.branch false (dl 1 [] []) [(2,.conflictDup 0 3 3 6)])))]))),(8,.conflictDup 3 5 8 10)])),(7,(.branch false b2 [(2,.conflictDup 1 3 5 7),(3,(.advance 4 6 (.branch false b215 [(2,.conflictDup 1 6 3 8),(8,.conflictDup 3 7 6 9)]))),(8,.conflictDup 4 7 7 9)])),(8,b113)])),(7,t104),(8,.conflictDup 4 6 8 10)])
private theorem t105_ok : checkTreeNode 12 83 9 [1,6,0,0,4,8,0,0,0,3,2] [] subLbs_12 t105 = true := by
  dsimp only [t105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t104_ok]; decide

private def t106 : CertTree := (.branch false b216 [(2,(.branch false (dl 9997 [(769,a42),(769,a467)] []) [(3,b169),(6,(.branch false (dl 9997 [(769,a44),(769,a451)] []) [(3,.conflictDup 1 3 3 5),(8,.conflictDup 5 7 7 9)])),(8,.conflictDup 1 3 8 11)])),(3,(.branch false (dl 9996 [(952,a31),(476,p 0x16948739c18c6)] []) [(2,(dl 9996 [(952,a43),(476,p 0xb4a439ce)] [])),(6,(.branch false b215 [(2,.conflictDup 0 6 3 8),(8,.conflictDup 3 7 6 10)])),(8,.conflictDup 3 5 8 10)])),(6,(.branch false b2 [(2,.conflictDup 0 3 6 8),(3,(.branch false b41 [(2,.conflictDup 0 5 3 7),(8,.conflictDup 3 8 5 10)])),(8,.conflictDup 5 7 7 9)])),(8,.conflictDup 4 6 8 10)])
private theorem t106_ok : checkTreeNode 12 83 10 [1,6,0,0,4,9,0,8,0,3,2] [] subLbs_12 t106 = true := by
  decide

private def t107 : CertTree := (.branch false (dl 9997 [(769,a40),(769,a227)] []) [(2,(.branch false (dl 10001 [(455,a229),(455,a429),(909,p 0xb96941744831468c41852082902)] []) [(3,(dl 10001 [(455,p 0x5c94a089e318a),(455,a429),(909,p 0x172d282e89062863103186)] [])),(5,(.branch false (dl 10001 [(455,a467),(909,p 0x5cb4a0b90730839468c41852082902)] []) [(3,.conflictDup 1 3 3 5),(6,(.branch false (dl 10001 [(455,a451),(909,p 0xb96940b49c68c41852082902)] []) [(3,.conflictDup 0 3 3 5),(8,.conflictDup 4 7 7 11)])),(8,.conflictDup 4 6 8 10)])),(6,(.branch false b79 [(3,.conflictDup 1 3 3 5),(5,.conflictDup 1 3 4 6),(8,.conflictDup 0 3 8 11)])),(8,.conflictDup 1 3 8 11)])),(3,(dl 9996 [(952,a41),(476,p 0x16948f34631418c6)] [])),(5,t106),(6,(.branch false (dl 10001 [(455,a449),(455,a169),(909,a218)] []) [(2,.conflictDup 0 3 6 8),(3,(dl 99999 [(4545,p 0x1725281e318a1c318818c2),(4545,a169),(9091,a223)] [])),(5,(.branch false b217 [(2,.conflictDup 1 3 6 8),(3,b159),(8,.conflictDup 4 8 6 10)])),(8,(dl 10001 [(455,a161),(455,a169),(909,a160)] []))])),(8,(dl 9997 [(769,a45),(769,a170)] []))])
private theorem t107_ok : checkTreeNode 12 83 9 [1,6,0,0,4,0,0,8,0,3,2] [] subLbs_12 t107 = true := by
  dsimp only [t107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t106_ok]; decide

private def t108 : CertTree := (.branch false (dl 10005 [(667,a16),(667,a17),(667,a463),(667,a509)] []) [(3,(dl 10005 [(667,p 0xba289e318a),(667,p 0x2ebaa89062863103186),(667,a463),(667,p 0xba689e318a)] [])),(5,(.branch false b0 [(3,.conflictDup 1 3 3 5),(6,(dl 10000 [(1875,a202),(625,p 0x5d7250710830841468c41852082902)] [])),(7,(.branch false (dl 10000 [(1875,a27),(625,p 0x5cb4a0990730839468c41852082902)] []) [(3,.conflictDup 0 3 3 5),(6,(.branch false (dl 10000 [(1875,a30),(625,p 0xb96940949c68c41852082902)] []) [(3,.conflictDup 2 5 4 7),(8,.conflictDup 0 3 8 10)])),(8,.conflictDup 1 3 8 10)])),(8,.conflictDup 4 6 8 10)])),(6,(.branch false (dl 9999 [(3333,p 0x2e890838f18c5162106)] []) [(3,.conflictDup 1 3 3 5),(5,.conflictDup 1 3 4 6),(7,(.branch false (dl 10003 [(1333,a221),(667,a510)] []) [(3,.conflictDup 0 3 3 5),(5,.conflictDup 0 3 4 6),(8,.conflictDup 1 3 8 10)])),(8,.conflictDup 0 3 8 11)])),(7,(.branch false (dl 10000 [(625,p 0xb96941544831468c41852082902),(1250,a429),(1250,p 0x2e4a5044f18c5162106)] []) [(3,.conflictDup 1 3 3 5),(5,.conflictDup 1 3 4 6),(6,(.branch false (dl 9997 [(769,p 0xb92940f18c5162106),(769,p 0x5cb4a05a4e44831468c41852082902)] []) [(3,.conflictDup 0 3 3 5),(5,.conflictDup 0 3 4 6),(8,.conflictDup 1 3 8 10)])),(8,.conflictDup 0 3 8 11)])),(8,.conflictDup 1 3 8 11)])
private theorem t108_ok : checkTreeNode 12 83 9 [1,6,8,0,4,0,0,0,0,3,2] [] subLbs_12 t108 = true := by
  decide

private def t109 : CertTree := (.branch false (dl 9997 [(769,a15),(769,a199)] []) [(2,t108),(3,(dl 9996 [(952,a18),(476,p 0x1744f34631418c6)] [])),(5,t105),(6,(.branch false (dl 9997 [(769,p 0x175cb41c890628f34518828c2),(769,a466)] []) [(2,(.branch false (dl 10003 [(667,p 0xbae5a0e44831478c41852082902),(1333,a150)] []) [(3,(dl 10002 [(667,a515),(1333,a457)] [])),(5,(dl 10003 [(667,p 0x5d72d0710830841478c41852082902),(1333,a202)] [])),(7,(.branch false (dl 10003 [(667,a510),(1333,a221)] []) [(3,.conflictDup 1 3 3 5),(5,.conflictDup 1 3 4 6),(8,.conflictDup 0 3 8 11)])),(8,.conflictDup 1 3 8 11)])),(3,(dl 9996 [(952,p 0xbae5a0e448314398834518828c2),(476,p 0x2e421034631418c6)] [])),(5,(.branch false b214 [(2,.conflictDup 0 3 5 7),(3,(dl 9996 [(952,a513),(476,a516)] [])),(7,(.branch false b2 [(2,.conflictDup 1 3 5 7),(3,(.branch false b41 [(2,.conflictDup 1 6 3 8),(8,.conflictDup 3 8 5 10)])),(8,.conflictDup 4 7 7 9)])),(8,.conflictDup 4 6 8 10)])),(7,(.branch false (dl 10001 [(455,a219),(455,a169),(909,a218)] []) [(2,.conflictDup 0 3 6 8),(3,(dl 99999 [(4545,p 0x1725281e398a1c318818c2),(4545,a169),(9091,a223)] [])),(5,(.branch false b217 [(2,.conflictDup 0 3 5 7),(3,b159),(8,.conflictDup 4 8 6 10)])),(8,(dl 10001 [(455,a162),(455,a169),(909,a160)] []))])),(8,(dl 10000 [(2500,p 0x421018c61618c6),(2500,a391)] []))])),(7,t107),(8,(dl 9996 [(588,p 0xbae890628f34518828c2),(1176,a235),(588,a191)] []))])
private theorem t109_ok : checkTreeNode 12 83 8 [1,6,0,0,4,0,0,0,0,3,2] [] subLbs_12 t109 = true := by
  dsimp only [t109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t105_ok, t107_ok, t108_ok]; decide

private def t110 : CertTree := (.advance 0 2 t109)
private theorem t110_ok : checkTreeNode 12 83 7 [1,6,0,0,4,0,0,0,0,3,2] [] subLbs_12 t110 = true := by
  dsimp only [t110, checkTreeNode]; rw [t109_ok]; decide

private def t111 : CertTree := (.branch false (dl 10011 [(684,a49),(632,a518),(53,a475),(316,a519),(211,a474),(947,a520)] []) [(1,(.advance 0 2 (.branch false b194 [(2,(dl 9999 [(1905,a512),(2381,a208),(476,p 0xbae890730839478c41852082902),(2381,a511)] [])),(3,b195),(6,b196),(7,(.advance 4 6 (.branch false (dl 10002 [(1667,a465),(1667,a26)] []) [(2,(.branch false (dl 10002 [(1667,a168),(1667,p 0x172d282241cc1ce51a2906)] []) [(3,(dl 9997 [(769,a29),(769,p 0x5cb4a0990730839439c8)] [])),(6,.conflictDup 1 3 5 7),(8,(dl 10002 [(1667,a168),(1667,p 0x2241cc1ce51a2906)] []))])),(3,(dl 10008 [(795,a32),(455,p 0x5cb4a0a90730839439c834518828c2),(114,p 0x5cb4a0b96730a39441c83c618830c2)] [])),(6,(dl 10005 [(667,p 0x5cb4a05a4e2d261692913c618830c2)] [])),(8,(dl 10002 [(1667,a465),(1667,p 0x1120e60e728d2c318818c2)] []))]))),(8,b218)]))),(2,(dl 9994 [(789,a517),(789,a521),(526,a500),(263,p 0x175d520e610728f1883162882)] [])),(3,(dl 10011 [(684,p 0xbae890730739458e1882),(632,a522),(53,p 0x175d72ce614728839079a3082),(316,a519),(211,p 0x175d520e61072873906962882),(947,a523)] [])),(6,(dl 10011 [(684,p 0xbae420e21061a58e1882),(632,a524),(53,p 0x175cb41c5a0c29052279a3082),(316,a476),(211,p 0x175ca41c420c21051e6962882),(947,a525)] [])),(7,(dl 10008 [(1048,p 0x172d282241cc1ce51a58e1882),(81,p 0x172d282e59cc28e52279a3082),(484,p 0x739c38a1082),(323,p 0x172d282a41cc20e51e6962882)] [])),(8,.conflictDup 4 6 8 10)])
private theorem t111_ok : checkTreeNode 12 83 7 [1,0,0,0,4,6,0,0,0,3,2] [] subLbs_12 t111 = true := by
  decide

private def t112 : CertTree := (.branch false (dl 10002 [(227,a12),(455,a491),(682,a13),(455,a472),(227,a14)] []) [(1,t110),(2,(.branch false (dl 10004 [(132,a47),(395,a473),(263,a495),(132,a496),(132,a470),(921,a497)] []) [(1,(dl 10005 [(667,a17),(667,a463),(667,a16),(667,a509)] [])),(3,(dl 10004 [(132,p 0xbae8a2398a18c40e1882),(395,p 0x175d5448314318818c3162882),(263,a498),(132,a496),(132,a470),(921,a499)] [])),(5,(dl 9996 [(294,a517),(588,p 0x175d520e610728d1883162882),(294,a500),(882,a501)] [])),(6,(dl 10004 [(132,p 0x175c841c88e628d14830e1882),(395,p 0x175ca41c890628d1883162882),(263,a502),(132,a470),(132,a470),(921,a503)] [])),(7,(dl 10005 [(667,p 0x172d282288e628d14830e1882),(667,a504),(667,a505)] [])),(8,(dl 10004 [(132,p 0xba288e628d14830e1882),(395,p 0xbaa890628d1883162882),(263,a506),(132,a496),(132,a470),(921,a507)] []))])),(3,(dl 10000 [(1000,a491),(1000,a48)] [])),(5,t111),(6,(dl 9997 [(769,a51),(769,a477)] [])),(7,(.branch false (dl 10003 [(1429,a478)] []) [(1,(.advance 0 2 (.branch false b62 [(2,(dl 9999 [(1111,p 0xb96941744831468a41852082902)] [])),(3,b63),(5,(.branch false b64 [(2,(.branch false b139 [(3,b140),(6,.conflictDup 1 3 6 8),(8,.conflictDup 1 3 7 9)])),(3,(dl 9996 [(588,a118),(588,a167)] [])),(6,(dl 10001 [(741,a217),(370,p 0x172d2812938d2c318818c2)] [])),(8,.conflictDup 4 6 8 10)])),(6,(dl 9996 [(816,a468),(204,p 0xb96940b49c890628d2c318818c2)] [])),(8,b69)]))),(2,(dl 10003 [(1429,p 0x172d2826890628d1483122082)] [])),(3,(dl 10003 [(1429,p 0x172d282689062863105922082)] [])),(5,(dl 10003 [(1429,p 0x172d282641cc20e51a5922082)] [])),(6,(dl 10003 [(1429,p 0x172d2812939120c51a5922082)] [])),(8,(dl 10003 [(1429,p 0x4d120c51a5922082)] []))])),(8,(dl 9994 [(312,a52),(938,a479),(312,p 0x175d320c51e6962882),(625,p 0x113cd18c51638a1082)] []))])
private theorem t112_ok : checkTreeNode 12 83 6 [1,0,0,0,4,0,0,0,0,3,2] [] subLbs_12 t112 = true := by
  dsimp only [t112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t110_ok, t111_ok]; decide

private def t113 : CertTree := (.advance 9 11 t112)
private theorem t113_ok : checkTreeNode 12 83 5 [1,0,0,0,4,0,0,0,0,3,2] [] subLbs_12 t113 = true := by
  dsimp only [t113, checkTreeNode]; rw [t112_ok]; decide

private def t114 : CertTree := (.branch false (dl 9999 [(909,a326),(909,a532),(909,a465)] []) [(2,(.branch false b225 [(3,b169),(6,(.branch false (dl 10002 [(1667,p 0x5cb4a068841842082102)] []) [(3,(.advance 4 6 (.branch false (dl 10002 [(1667,p 0x2e5a50)] []) [(8,.conflictDup 0 8 3 10)]))),(8,.conflictDup 5 8 7 10)])),(8,.conflictDup 1 3 8 11)])),(3,(.branch false b200 [(2,b169),(6,.conflictDup 3 6 5 8),(8,.conflictDup 3 5 7 9)])),(6,(.branch false b223 [(2,.conflictDup 0 3 6 8),(3,(.branch false b114 [(2,.conflictDup 1 6 3 8),(8,.conflictDup 3 7 5 9)])),(8,.conflictDup 5 8 7 10)])),(8,.conflictDup 4 6 8 10)])
private theorem t114_ok : checkTreeNode 12 83 10 [1,6,0,0,9,4,0,8,0,3,2] [] subLbs_12 t114 = true := by
  decide

private def t115 : CertTree := (.branch false b14 [(2,(.branch false b224 [(3,b168),(4,(.branch false b225 [(3,b169),(6,.conflictDup 1 3 5 7),(8,.conflictDup 4 6 8 10)])),(6,(.branch false (dl 10002 [(1667,p 0x172d281e68841842082102)] []) [(3,(dl 10002 [(1667,p 0x172d281e3148)] [])),(4,.conflictDup 1 3 4 6),(8,.conflictDup 5 8 7 10)])),(8,.conflictDup 1 3 8 11)])),(3,(.branch false b167 [(2,b168),(4,(.branch false b108 [(2,b169),(6,.conflictDup 3 6 5 8),(8,.conflictDup 3 5 7 9)])),(6,(.branch false b106 [(2,.conflictDup 0 3 6 8),(4,(.branch false b34 [(2,.conflictDup 1 6 3 8),(8,.conflictDup 3 7 5 9)])),(8,.conflictDup 5 8 7 10)])),(8,b110)])),(4,t114),(6,(.branch false b13 [(2,.conflictDup 0 3 6 8),(3,(.branch false b219 [(2,.conflictDup 2 4 5 8),(4,.conflictDup 3 5 5 8),(8,(dl 10003 [(833,a287),(417,a339)] []))])),(4,(.branch false b223 [(2,.conflictDup 1 3 6 8),(3,.conflictDup 3 5 5 8),(8,.conflictDup 4 8 6 10)])),(8,.conflictDup 5 8 7 10)])),(8,(dl 9999 [(909,a303),(909,p 0x2241cc3cd24318818c2),(909,a71)] []))])
private theorem t115_ok : checkTreeNode 12 83 9 [1,6,0,0,0,4,0,8,0,3,2] [] subLbs_12 t115 = true := by
  dsimp only [t115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t114_ok]; decide

private def t116 : CertTree := (.branch false (dl 10000 [(1000,a55),(1000,p 0x174d120e61e314824318818c2)] []) [(2,(dl 10000 [(1000,a526),(1000,p 0x174d120e61e3148)] [])),(4,(.branch false (dl 9999 [(606,a453),(303,a527),(303,a528),(303,a529)] []) [(2,.conflictDup 0 3 3 5),(6,(.branch false (dl 9996 [(476,a516),(476,a530),(476,a531)] []) [(2,.conflictDup 1 3 3 5),(7,.conflictDup 3 6 6 8),(8,.conflictDup 5 7 8 10)])),(7,(.branch false b200 [(2,.conflictDup 1 3 3 5),(6,.conflictDup 3 6 6 8),(8,.conflictDup 3 6 7 9)])),(8,.conflictDup 4 6 8 10)])),(6,(.branch false b8 [(2,b9),(4,(.branch false b10 [(2,.conflictDup 0 3 3 5),(7,(.branch false b114 [(2,.conflictDup 1 3 3 5),(8,.conflictDup 4 7 7 9)])),(8,.conflictDup 4 6 8 10)])),(7,(.branch false b219 [(2,.conflictDup 2 4 6 8),(4,.conflictDup 3 6 5 8),(8,b102)])),(8,.conflictDup 5 7 8 10)])),(7,(.branch false b167 [(2,b168),(4,(.branch false b108 [(2,.conflictDup 0 3 3 5),(6,(.branch false b34 [(2,.conflictDup 1 3 3 5),(8,.conflictDup 5 8 7 10)])),(8,.conflictDup 4 6 8 10)])),(6,(.branch false b106 [(2,.conflictDup 2 4 6 8),(4,.conflictDup 3 6 5 8),(8,.conflictDup 5 8 7 10)])),(8,b110)])),(8,b220)])
private theorem t116_ok : checkTreeNode 12 83 9 [1,6,0,8,0,4,0,0,0,3,2] [] subLbs_12 t116 = true := by
  decide

private def t117 : CertTree := (.branch false b6 [(2,(dl 9999 [(1111,p 0xbae890730739468a41842082102),(1111,p 0x5513c73982108),(1111,p 0x4d13c73982108)] [])),(3,(.branch false (dl 9996 [(690,p 0x5d544839839ca24318818c2),(517,a318),(172,a528),(345,a317)] []) [(2,.conflictDup 0 3 3 5),(6,(.branch false b10 [(2,.conflictDup 1 3 3 5),(7,.conflictDup 3 6 6 8),(8,.conflictDup 5 7 8 10)])),(7,(.branch false b221 [(2,.conflictDup 1 3 3 5),(6,.conflictDup 3 6 6 8),(8,.conflictDup 3 6 7 9)])),(8,(dl 10000 [(10000,p 0x44739c18c6)] []))])),(6,b12),(7,(.branch false (dl 10000 [(1250,a532),(625,a533),(625,a465)] []) [(2,(.branch false (dl 10000 [(1250,p 0x1729282241cc1ce51a2106),(625,a28),(625,a168)] []) [(3,(dl 10000 [(1250,p 0x2e525044839839ca),(625,a29),(625,a514)] [])),(6,(.advance 4 6 (.branch false b222 [(3,.conflictDup 2 4 4 7),(8,.conflictDup 1 3 8 10)]))),(8,.conflictDup 1 3 8 11)])),(3,(.branch false b221 [(2,.conflictDup 0 3 3 5),(6,(.advance 4 6 (.branch false b114 [(2,.conflictDup 0 6 3 8),(8,.conflictDup 3 8 5 11)]))),(8,(dl 10001 [(1333,a245),(667,a433)] []))])),(6,(.branch false b223 [(2,(.advance 4 6 (.branch false b222 [(3,.conflictDup 0 4 4 8),(8,.conflictDup 4 7 7 9)]))),(3,.conflictDup 3 6 5 8),(8,.conflictDup 5 8 7 10)])),(8,(dl 10000 [(1250,a244),(625,a534),(625,a465)] []))])),(8,.conflictDup 4 6 8 10)])
private theorem t117_ok : checkTreeNode 12 83 9 [1,6,0,0,8,4,0,0,0,3,2] [] subLbs_12 t117 = true := by
  decide

private def t118 : CertTree := (.branch false b4 [(2,b5),(3,t116),(4,t117),(6,(.branch false b7 [(2,b18),(3,(.branch false b8 [(2,b9),(4,(.branch false b10 [(2,(dl 10000 [(2500,a413)] [])),(7,.conflictDup 3 6 5 8),(8,.conflictDup 4 6 8 10)])),(7,(.branch false b11 [(2,.conflictDup 0 3 6 8),(4,(.advance 5 7 (.branch false b114 [(2,.conflictDup 0 3 3 5),(8,.conflictDup 4 7 7 9)]))),(8,b116)])),(8,b211)])),(4,b12),(7,(.branch false b13 [(2,.conflictDup 0 3 6 8),(3,(.branch false (dl 10003 [(833,a65),(417,a420),(417,p 0x5cb4a05a4e2d2622414834618828c2)] []) [(2,.conflictDup 2 4 5 8),(4,.conflictDup 3 5 5 8),(8,(dl 10003 [(833,a287),(417,a420),(417,p 0x22414834618828c2)] []))])),(4,(.branch false b223 [(2,.conflictDup 1 3 6 8),(3,.conflictDup 3 5 5 8),(8,.conflictDup 4 8 6 10)])),(8,(dl 9999 [(909,a295),(909,p 0x3cd24318818c2),(909,a68)] []))])),(8,.conflictDup 5 7 8 10)])),(7,t115),(8,b204)])
private theorem t118_ok : checkTreeNode 12 83 8 [1,6,0,0,0,4,0,0,0,3,2] [] subLbs_12 t118 = true := by
  dsimp only [t118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t115_ok, t116_ok, t117_ok]; decide

private def t119 : CertTree := (.advance 0 2 t118)
private theorem t119_ok : checkTreeNode 12 83 7 [1,6,0,0,0,4,0,0,0,3,2] [] subLbs_12 t119 = true := by
  dsimp only [t119, checkTreeNode]; rw [t118_ok]; decide

private def t120 : CertTree := (.branch false (dl 10005 [(455,a482),(455,a518),(909,p 0x2eaa241cc1ce51a48e1882),(909,a520)] []) [(1,(.advance 0 2 (.branch false b194 [(2,(dl 9999 [(3333,a37),(3333,a208),(3333,a511)] [])),(3,(dl 9999 [(1111,a527),(1111,p 0xbae890730839439c834418820c2),(1111,a208)] [])),(6,b201),(7,(.advance 4 6 (.branch false (dl 10003 [(1667,a465),(1111,a537),(556,a533)] []) [(2,(.branch false (dl 10002 [(1667,a168),(1667,p 0x172d282241cc1ce51a2106)] []) [(3,.conflictDup 1 3 3 5),(6,(dl 10002 [(1667,a196),(1667,p 0x172d281a2106)] [])),(8,(dl 10002 [(1667,a168),(1667,p 0x2241cc1ce51a2106)] []))])),(3,(.branch false (dl 10002 [(1667,p 0x739c18c6),(1667,p 0x2e5a5044839839ca24318818c2)] []) [(2,(.branch false b169 [(6,.conflictDup 2 4 4 7),(8,(dl 8335 [(1667,p 0x44839839ca)] []))])),(6,.conflictDup 3 6 6 8),(8,.conflictDup 3 6 7 9)])),(6,(dl 10003 [(1667,a460),(1111,p 0xb96940d24318818c2),(556,p 0xb96940d2c418820c2)] [])),(8,(dl 10003 [(1667,a465),(1111,a244),(556,a534)] []))]))),(8,b218)]))),(2,(dl 10000 [(500,a535),(500,a521),(1000,p 0x1755120e60e728d10830e1882)] [])),(3,(dl 10005 [(455,p 0xbae89073083946922082),(455,a522),(909,p 0xbaa890730739448e1882),(909,a523)] [])),(6,(dl 10005 [(455,p 0x175c841c420c21051a6922082),(455,a524),(909,p 0xbaa420e21061a48e1882),(909,a525)] [])),(7,(dl 10000 [(625,p 0x172d282241cc20e51a6922082),(1250,p 0x1729282241cc1ce51a48e1882)] [])),(8,.conflictDup 4 6 8 10)])
private theorem t120_ok : checkTreeNode 12 83 7 [1,0,0,0,6,4,0,0,0,3,2] [] subLbs_12 t120 = true := by
  decide

private def t121 : CertTree := (.branch false (dl 9996 [(98,a81),(490,a84),(490,a82),(294,a83),(392,a538),(490,p 0x2ea90838841879a4922082)] []) [(1,(.advance 0 2 (.branch false b207 [(2,b18),(3,(.advance 5 7 (.branch false b208 [(2,(.branch false b228 [(4,(dl 9999 [(3333,p 0x1744841c420c)] [])),(7,.conflictDup 1 3 6 8),(8,(.branch false b128 [(4,.conflictDup 4 6 8 11),(7,.conflictDup 0 3 6 8)]))])),(4,b10),(7,b229),(8,b211)]))),(4,b201),(7,b230),(8,b231)]))),(2,(dl 10002 [(667,p 0x1744841c420c3cb10830e1882),(333,p 0x175cb41c5a0c44f1883162882),(500,p 0x1754841c420c3cd1083122082),(167,p 0x175c841c420c3cd1083122082),(167,p 0x2e421034910830e1882)] [])),(3,(dl 9991 [(370,p 0x175cb41c5a0c44829079a3082),(1111,p 0x94a438a1082),(370,a539)] [])),(4,(dl 9996 [(98,p 0x175cb41c5a0c21052279a3082),(490,p 0x1521081238a1082),(490,p 0xba2420e21061648e1882),(294,p 0x175cb41c5a0c21051e6962882),(392,a525),(490,p 0xbaa420e21061a4922082)] [])),(7,(dl 9996 [(98,p 0x172d2816938b4988a279a3082),(490,p 0xa4a459238a1082),(490,p 0xb4a479648e1882),(294,p 0x172d2816938b49889e6962882),(392,a540),(490,p 0x5ca4a079a4922082)] [])),(8,.conflictDup 5 7 8 10)])
private theorem t121_ok : checkTreeNode 12 83 7 [1,0,0,0,0,4,6,0,0,3,2] [] subLbs_12 t121 = true := by
  decide

private def t122 : CertTree := (.branch false (dl 10002 [(1667,p 0x2e5a5044839889a4922082)] []) [(1,(.advance 0 2 (.branch false b203 [(2,(.branch false b224 [(3,b168),(4,(.branch false b225 [(3,b169),(6,.conflictDup 0 3 6 8),(8,.conflictDup 0 3 7 9)])),(6,.conflictDup 1 3 6 8),(8,.conflictDup 1 3 7 9)])),(3,b95),(4,(dl 9999 [(545,a537),(182,p 0xb9694172ce61272913c618830c2),(727,p 0xb96941120e610728d2c418820c2)] [])),(6,b230),(8,b144)]))),(2,(dl 10003 [(1429,p 0x172d282641cc44d1483122082)] [])),(3,b227),(4,(dl 10002 [(556,p 0x172d282241cc20e51a48e1882),(1111,p 0x172d282241cc20e51a5922082)] [])),(6,(dl 9994 [(526,p 0x5cb4a079a4922082),(526,p 0x172d2816938b4989a27962882)] [])),(8,(dl 10007 [(385,p 0x4c839879a5922082),(385,p 0x5c939889e6962882),(1154,p 0x44739869638e1882)] []))])
private theorem t122_ok : checkTreeNode 12 83 7 [1,0,0,0,0,4,0,6,0,3,2] [] subLbs_12 t122 = true := by
  decide

private def t123 : CertTree := (.branch false b3 [(1,t119),(2,(.branch false (dl 10000 [(1000,p 0x2e9a241cc3cb10830e1882),(1000,a76)] []) [(1,(dl 10000 [(1000,p 0x175d120e61e68a41842082102),(1000,p 0x1544f1ce61a2108),(1000,p 0x5514473986922106)] [])),(3,(dl 10002 [(1667,p 0x175d120e61e314814a3122082)] [])),(4,(dl 10002 [(473,p 0x174d120e60e728b10830e1882),(473,a517),(405,p 0x2a89e39cc10840e1882),(676,a535),(135,p 0x1744f1ce60e728b10830e1882)] [])),(6,(dl 10003 [(1250,p 0xba2420e34910830e1882),(417,p 0x175cb41c5a0c4511c831a3082),(104,a536)] [])),(7,(dl 10000 [(625,p 0x1725282241cc34910830e1882),(1250,p 0x172d282241cc44d1483122082)] [])),(8,(dl 10000 [(1250,p 0xba641cc3cd1483122082),(1250,p 0x2278e730d10840a1082)] []))])),(3,(.branch false (dl 10002 [(1667,p 0x2eba241cc3c72904922082)] []) [(1,(.advance 0 2 (.branch false b199 [(2,(dl 9999 [(1111,a436),(1111,a112),(1111,a526)] [])),(4,(dl 9999 [(667,a512),(667,a527),(1333,a529)] [])),(6,(.branch false (dl 10002 [(1667,p 0xbae420e21061e394824418820c2)] []) [(2,b9),(4,(dl 9996 [(476,a516),(476,a531),(476,a530)] [])),(7,b11),(8,.conflictDup 5 7 8 10)])),(7,b95),(8,b220)]))),(2,(dl 10002 [(1111,p 0x175d320e61e314814a3122082),(556,p 0x174d120e61e314814a3122082)] [])),(4,(dl 10004 [(625,p 0x175d724e61072873906962882),(313,p 0x175d120e60e72873906922082),(625,p 0x5d13c739848a1082)] [])),(6,b226),(7,b227),(8,(dl 9996 [(714,p 0xba641cc3c62905922082),(714,p 0xba241cc3c62904922082),(714,p 0x89e39cc34529038a1082)] []))])),(4,t120),(6,t121),(7,t122),(8,b205)])
private theorem t123_ok : checkTreeNode 12 83 6 [1,0,0,0,0,4,0,0,0,3,2] [] subLbs_12 t123 = true := by
  dsimp only [t123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t119_ok, t120_ok, t121_ok, t122_ok]; decide

private def t124 : CertTree := (.advance 9 11 t123)
private theorem t124_ok : checkTreeNode 12 83 5 [1,0,0,0,0,4,0,0,0,3,2] [] subLbs_12 t124 = true := by
  dsimp only [t124, checkTreeNode]; rw [t123_ok]; decide

private def t125 : CertTree := (.branch false (dl 9997 [(571,a92),(571,p 0xbae5a0e250622394834518828c2),(286,p 0xbae5a0e21061e39482c418820c2)] []) [(2,(.branch false b209 [(4,.conflictDup 1 4 4 7),(7,.conflictDup 1 4 5 8),(8,.conflictDup 1 3 8 11)])),(4,(.branch false (dl 9997 [(571,a94),(571,a342),(286,a541)] []) [(2,.conflictDup 0 3 3 5),(7,(.branch false b41 [(2,.conflictDup 1 3 3 5),(8,.conflictDup 3 6 6 9)])),(8,(.branch false (dl 9999 [(909,a487),(909,p 0x5cb41c420c2c418820c2)] []) [(2,.conflictDup 1 3 3 5),(7,.conflictDup 3 6 6 9)]))])),(7,(.branch false (dl 10000 [(1000,a405)] []) [(2,(.branch false (dl 10000 [(1000,p 0x2e5a502d271293111ca40a51852882942)] []) [(4,.conflictDup 1 4 4 7),(8,.conflictDup 0 4 6 9)])),(4,(.branch false b188 [(2,.conflictDup 0 3 3 5),(8,(dl 9000 [(1000,a442)] []))])),(8,.conflictDup 6 8 8 10)])),(8,.conflictDup 5 7 8 10)])
private theorem t125_ok : checkTreeNode 12 83 10 [1,6,0,8,0,9,4,0,0,3,2] [] subLbs_12 t125 = true := by
  decide

private def t126 : CertTree := (.branch false (dl 9997 [(571,a90),(571,a91),(286,p 0x175cb41c89e39482c418820c2)] []) [(2,(.branch false (dl 9999 [(3333,p 0x21081a294a),(3333,p 0x1744841c7962948)] []) [(4,(dl 9996 [(833,a457),(833,a515)] [])),(5,(.branch false b27 [(4,(dl 9999 [(3333,p 0xba2420e)] [])),(7,.conflictDup 1 3 6 8),(8,.conflictDup 5 7 8 10)])),(7,(dl 9996 [(833,p 0xb4a47962948),(833,p 0x5cb4a05a4e4511ca40a51852882942)] [])),(8,.conflictDup 1 3 8 11)])),(4,(.branch false (dl 9999 [(606,p 0x5d121071e318a24318818c2),(303,p 0xbae5a0e44731439882c418820c2),(606,a397)] []) [(2,.conflictDup 0 3 3 5),(5,(.branch false (dl 9999 [(606,a94),(303,a541),(606,a401)] []) [(2,.conflictDup 1 3 3 5),(7,b159),(8,.conflictDup 5 7 8 10)])),(7,b76),(8,(.branch false (dl 9999 [(909,a490),(909,a542)] []) [(2,.conflictDup 1 3 3 5),(5,.conflictDup 5 7 8 11),(7,.conflictDup 6 8 8 11)]))])),(5,t125),(7,(dl 10008 [(1111,a169),(556,a458),(556,p 0xb96940b49c8a239482c418820c2)] [])),(8,(dl 9999 [(909,a486),(909,a489)] []))])
private theorem t126_ok : checkTreeNode 12 83 9 [1,6,0,8,0,0,4,0,0,3,2] [] subLbs_12 t126 = true := by
  dsimp only [t126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t125_ok]; decide

private def t127 : CertTree := (.branch false b17 [(2,b18),(3,(.branch false b19 [(2,(.branch false b209 [(4,.conflictDup 2 4 4 6),(7,(.advance 5 7 (.branch false (dl 10000 [(2500,p 0x1725281e2948)] []) [(4,.conflictDup 1 4 4 7),(8,.conflictDup 1 3 8 10)]))),(8,.conflictDup 1 3 8 11)])),(4,(.branch false (dl 10000 [(800,a94),(400,a342),(400,a543)] []) [(2,.conflictDup 0 4 3 6),(7,(.advance 5 7 (.branch false b232 [(2,.conflictDup 1 3 3 5),(8,.conflictDup 3 7 6 10)]))),(8,(.advance 5 7 (.branch false (dl 10000 [(10000,p 0x842018c6)] []) [(2,.conflictDup 1 3 3 5),(7,.conflictDup 3 7 6 10)])))])),(7,(.branch false (dl 9999 [(1111,a420),(1111,p 0x2e5a502d272239482c418820c2)] []) [(2,(.advance 5 7 (.branch false (dl 9999 [(1111,p 0x5cb4a05a4e4472902946)] []) [(4,.conflictDup 3 5 5 8),(8,.conflictDup 0 4 6 9)]))),(4,(dl 9999 [(1111,p 0x18c6),(1111,a544)] [])),(8,.conflictDup 6 8 8 10)])),(8,b211)])),(4,(.branch false (dl 10005 [(667,a95),(667,p 0xbae5a0e210610828f2c418820c2),(667,p 0x5d1210710830b24318818c2)] []) [(2,.conflictDup 0 3 4 6),(3,(.branch false (dl 10005 [(667,a94),(667,a543),(667,p 0x1744841c420c24318818c2)] []) [(2,.conflictDup 1 4 3 6),(7,(.advance 5 7 (.branch false b232 [(2,.conflictDup 1 3 3 5),(8,.conflictDup 3 7 6 10)]))),(8,(dl 10000 [(625,p 0xb968388418420a2c418820c2),(1875,a207)] []))])),(7,(dl 9997 [(833,p 0x172d2816938f2c418820c2),(833,a216),(1667,a460)] [])),(8,b113)])),(7,(dl 10000 [(1000,a357),(2000,a68)] [])),(8,.conflictDup 5 7 8 10)])
private theorem t127_ok : checkTreeNode 12 83 9 [1,6,0,0,0,8,4,0,0,3,2] [] subLbs_12 t127 = true := by
  decide

private def t128 : CertTree := (.branch false b16 [(2,(dl 10006 [(1111,a88),(556,p 0x1344841c7962108),(556,a89),(556,p 0x175cb41c8a278a41852082902)] [])),(3,t126),(4,(.branch false b206 [(2,(.branch false (dl 9996 [(588,p 0x2e890838f1cc5162106),(784,a149),(196,a443),(392,p 0xba2420e3c63142108)] []) [(3,(dl 9996 [(588,p 0x5d121071e398a),(784,a399),(196,a443),(392,a457)] [])),(5,(dl 9999 [(3333,p 0x5d12107162106)] [])),(7,(.branch false (dl 9996 [(952,a220),(476,p 0x5a523c63142108)] []) [(3,(dl 9996 [(952,p 0x5cb4a05a4e4483143988),(476,p 0x2d291e318a)] [])),(5,.conflictDup 1 3 5 7),(8,.conflictDup 6 8 8 10)])),(8,.conflictDup 1 3 8 11)])),(3,(.branch false (dl 10001 [(455,p 0x5d121071e398a24318818c2),(909,a397),(455,a213)] []) [(2,.conflictDup 0 3 3 5),(5,(.branch false (dl 10001 [(455,a94),(909,a401)] []) [(2,.conflictDup 1 3 3 5),(7,b159),(8,.conflictDup 5 7 8 10)])),(7,(dl 99999 [(4545,p 0x2d291e398a24318818c2),(9091,a223),(4545,a213)] [])),(8,(.branch false (dl 9997 [(1538,a350),(769,a542)] []) [(2,.conflictDup 1 3 3 5),(5,.conflictDup 5 7 8 11),(7,.conflictDup 6 8 8 11)]))])),(5,(.branch false (dl 9997 [(769,p 0xbae5a0e250610828f2c518828c2),(769,a95)] []) [(2,.conflictDup 0 3 4 6),(3,(.branch false b182 [(2,.conflictDup 0 3 3 5),(7,(.branch false b41 [(2,.conflictDup 1 3 3 5),(8,.conflictDup 3 6 6 9)])),(8,(dl 10000 [(2500,a207),(2500,p 0x44841c18c6)] []))])),(7,(.branch false (dl 9997 [(769,a234),(769,p 0x16948b24318818c2)] []) [(2,.conflictDup 1 3 4 6),(3,(.branch false b41 [(2,.conflictDup 0 3 3 5),(8,.conflictDup 4 8 6 11)])),(8,.conflictDup 4 7 7 9)])),(8,.conflictDup 5 7 8 10)])),(7,(dl 10000 [(1000,a153),(1000,a169)] [])),(8,b212)])),(5,t127),(7,(dl 9999 [(1111,p 0x172d2816939144d2c418820c2),(2222,a422)] [])),(8,(dl 9997 [(1538,a97),(769,a488)] []))])
private theorem t128_ok : checkTreeNode 12 83 8 [1,6,0,0,0,0,4,0,0,3,2] [] subLbs_12 t128 = true := by
  dsimp only [t128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t126_ok, t127_ok]; decide

private def t129 : CertTree := (.advance 0 2 t128)
private theorem t129_ok : checkTreeNode 12 83 7 [1,6,0,0,0,0,4,0,0,3,2] [] subLbs_12 t129 = true := by
  dsimp only [t129, checkTreeNode]; rw [t128_ok]; decide

private def t130 : CertTree := (.branch false (dl 10007 [(556,a99),(556,p 0x2eb96838b41889e7962882),(1667,a538)] []) [(1,(.advance 0 2 (.branch false b207 [(2,b18),(3,(.advance 5 7 (.branch false b208 [(2,(.branch false b228 [(4,.conflictDup 1 4 3 6),(7,(.branch false (dl 10000 [(1000,p 0xb96940b49c4a4c4472902946)] []) [(4,.conflictDup 0 4 3 6),(8,.conflictDup 0 4 7 10)])),(8,(.branch false b128 [(4,.conflictDup 0 4 3 6),(7,.conflictDup 0 4 7 10)]))])),(4,(.branch false b210 [(2,.conflictDup 0 3 3 5),(7,(dl 9996 [(833,p 0xb96940b49c5a4c3c518828c2)] [])),(8,.conflictDup 4 6 8 11)])),(7,b229),(8,b211)]))),(4,b196),(7,b129),(8,b231)]))),(2,(dl 10005 [(667,p 0xba2420e34b10830e1882),(667,a536)] [])),(3,(dl 10005 [(667,p 0xba2420e34529048e1882),(667,a539)] [])),(4,(dl 10007 [(556,p 0x5d121071648e1882),(556,p 0x175cb41c5a0c21051e7962882),(1667,a525)] [])),(7,(dl 10007 [(556,p 0xb4a469648e1882),(556,p 0x172d2816938b49889e7962882),(1667,a540)] [])),(8,.conflictDup 5 7 8 10)])
private theorem t130_ok : checkTreeNode 12 83 7 [1,0,0,0,0,6,4,0,0,3,2] [] subLbs_12 t130 = true := by
  decide

private def t131 : CertTree := (.branch false b15 [(1,t129),(2,(dl 10003 [(360,a98),(631,a492),(90,p 0x2eb96839144d1483162082),(180,a493),(541,a508)] [])),(3,(.branch false b213 [(1,(.advance 0 2 (.branch false b38 [(2,(dl 10000 [(500,a438),(500,p 0xbae5a0e4d11ca40c51852882942),(500,a121)] [])),(4,b40),(5,(.branch false b26 [(2,(.branch false (dl 10003 [(1429,p 0x175c941c420c3c72902946)] []) [(4,.conflictDup 1 3 3 5),(7,.conflictDup 0 4 5 8),(8,.conflictDup 2 4 8 11)])),(4,(.branch false b28 [(2,.conflictDup 0 4 3 6),(7,b41),(8,.conflictDup 3 5 8 11)])),(7,(dl 9996 [(588,a119),(588,a344)] [])),(8,.conflictDup 5 7 8 10)])),(7,b42),(8,(dl 10004 [(435,a486),(870,p 0x5cb41c89e39482c518820c2),(1304,p 0x42103c529418c6)] []))]))),(2,(dl 10003 [(1429,p 0x175c941c89e394814a3122082)] [])),(4,(dl 10003 [(1429,p 0x175c941c88e62873105922082)] [])),(5,b226),(7,(dl 10003 [(1429,p 0x172d281293913c72905922082)] [])),(8,(dl 10003 [(1429,p 0xb9283913c72905922082)] []))])),(4,(dl 9996 [(833,p 0x2e890838f1cc51648e1882),(833,p 0x2eb96839120c51e5962082)] [])),(5,t130),(7,(dl 9999 [(909,a100)] [])),(8,(dl 9996 [(714,a101),(357,a102),(357,a494),(357,p 0x1121071e69638e1882),(357,p 0x172d072279e5922082)] []))])
private theorem t131_ok : checkTreeNode 12 83 6 [1,0,0,0,0,0,4,0,0,3,2] [] subLbs_12 t131 = true := by
  dsimp only [t131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t129_ok, t130_ok]; decide

private def t132 : CertTree := (.advance 9 11 t131)
private theorem t132_ok : checkTreeNode 12 83 5 [1,0,0,0,0,0,4,0,0,3,2] [] subLbs_12 t132 = true := by
  dsimp only [t132, checkTreeNode]; rw [t131_ok]; decide

private def t133 : CertTree := (.branch false (dl 10003 [(208,p 0xbae9a279a5922082),(208,a5),(417,a6),(625,a7),(417,a8)] []) [(1,.conflictDup 0 2 9 11),(2,(.advance 9 11 (.branch false (dl 10008 [(909,a10),(455,a9),(455,p 0x5d74d144d1883122082)] []) [(1,(dl 10000 [(1000,p 0xba289e6922106),(1000,a427),(1000,a425)] [])),(3,(dl 10000 [(667,p 0x2eba689e314814a3122082),(333,p 0x113cd14a50a1082),(333,p 0x2ebae9a2394818a3162882),(667,p 0x174513cd14a40e1882)] [])),(4,(.branch false (dl 10007 [(429,a495),(143,p 0x2eba6890628d1883122082),(286,p 0x2eba288e628d1483122082),(286,a496),(857,a497)] []) [(1,(dl 10007 [(429,p 0x175d744831468c41852082902),(143,p 0x175d344831468c41842082102),(286,p 0x175d144731468a41842082102),(286,a463),(857,p 0x5d344f1cc5162106)] [])),(3,(dl 10007 [(429,a498),(143,p 0x175d3448314318818c3122082),(286,p 0xbae8a2398a18c4122082),(286,a496),(857,a499)] [])),(5,(.branch false (dl 9999 [(625,p 0x175d320e610728d1883122082),(312,p 0x175d120e60e728d1483122082),(312,a500),(938,a501)] []) [(1,.conflictDup 0 3 4 6),(3,(dl 9999 [(625,p 0x2eba641cc20e5122082),(312,p 0x2eba241cc1ce5122082),(312,a500),(938,p 0x2e9a239cc1ce50e1882)] [])),(6,(dl 10000 [(500,p 0x2e990838b10830e1882),(500,p 0xbae5a0e250610828f1883162882),(1000,p 0x2e890838b10830e1882)] [])),(7,(dl 10003 [(690,p 0xb96941320e610728d1883122082),(345,p 0xb96941120e60e728d1483122082),(862,p 0x1ce70a1082),(517,p 0xb96941120e60e728b14830e1882)] [])),(8,.conflictDup 4 6 8 11)])),(6,(dl 10004 [(500,a502),(333,a470),(833,a503),(167,p 0x175cb41c990628f1883162882),(167,p 0x1744841c78e628b14830e1882)] [])),(7,(dl 10002 [(606,a504),(303,p 0x172d282288e628d1483122082),(758,a505),(455,p 0x172d282288e628b14830e1882)] [])),(8,(dl 10007 [(429,a506),(143,p 0xba6890628d1883122082),(286,p 0xba288e628d1483122082),(286,a496),(857,a507)] []))])),(5,(dl 10000 [(1000,p 0x2e8a239cc34910830e1882),(1000,p 0x2eba641cc44d1883122082)] [])),(6,(dl 10003 [(926,a508),(185,p 0x2eb96839144d1883162882),(185,a494),(556,a492)] [])),(7,(dl 10000 [(500,p 0x3cd14a50a1082),(1000,p 0x2e5a504d144d1483122082),(500,p 0x2e5a504513cb1483122082)] [])),(8,(dl 9994 [(789,p 0x1144f34910830e1882),(789,p 0x174d13cd1483122082),(263,p 0x175d344f1883162882)] []))]))),(3,(dl 10003 [(1429,a11),(714,a471)] [])),(4,t113),(5,t124),(6,t132),(7,(dl 10000 [(400,a104),(200,a103),(200,p 0xf34529438a1082),(200,p 0x14a50a1082),(200,a105),(800,p 0x5cb4a09a289a5922082),(200,a491)] [])),(8,(dl 9999 [(1154,a107),(192,a5),(192,a106),(577,p 0x79e59238a1082),(192,p 0x2e9a279a48e1882)] []))])
private theorem t133_ok : checkTreeNode 12 83 4 [1,0,0,0,0,0,0,0,0,3,2] [] subLbs_12 t133 = true := by
  dsimp only [t133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t113_ok, t124_ok, t132_ok]; decide

private def t134 : CertTree := (.branch false (dl 10003 [(208,p 0x2ebae9a279a5922082),(208,p 0x5a9444f34b10840a1082),(417,p 0x2ebaeba689e6962882),(625,p 0x2eba289e69638e1882),(417,p 0x2ebae8a279a4922082)] []) [(1,t88),(2,(dl 10008 [(455,p 0x175d75d144d1883162882),(455,p 0x175d74d144d1883122082),(909,p 0x175d144f34910830e1882)] [])),(3,(dl 9998 [(465,p 0x175d74d13c62905922082),(465,p 0x16a50f18c60a1082),(116,p 0x175d74d13c72905962882),(233,p 0x5d344f34b14a40a1082),(814,p 0x175d74d13c72905922082)] [])),(4,t92),(5,t98),(6,t103),(7,(dl 10005 [(696,p 0x175cb4a09a279a5922082),(261,p 0x175cb4a0ba689e6962882),(435,p 0x16a50d14a50a1082),(87,p 0x175cb4a0aa289a5922082),(87,p 0xb52889a59238a1082),(261,p 0x175cb4a09a289a4922082),(261,p 0x16a50f34529438a1082)] [])),(8,(dl 10001 [(273,p 0x172d492e9a279a5922082),(273,p 0x172d492eba689e6962882),(164,p 0x294a1e318c10840a1082),(55,p 0x172d492e9a679e4922082),(765,p 0x172d492679e69638e1882),(55,p 0x172d492689e79a48e1882),(273,p 0x172d492eba679e5962082),(55,p 0x172d492699e79a4922082)] [])),(9,t133)])
private theorem t134_ok : checkTreeNode 12 83 3 [1,0,0,0,0,0,0,0,0,0,2] [] subLbs_12 t134 = true := by
  dsimp only [t134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t88_ok, t92_ok, t98_ok, t103_ok, t133_ok]; decide

private def t135 : CertTree := (.branch false (dl 10003 [(208,p 0xbaebae9a279a5922082),(208,p 0x2e5a9444f34b10840a1082),(417,p 0xbaebaeba689e6962882),(625,p 0xbaeba289e69638e1882),(417,p 0xbaebae8a279a4922082)] []) [(1,(dl 9997 [(526,p 0x5d75d75d344f34518828c2),(3158,a2),(1053,a3),(526,p 0x5d75d54513cd24418820c2),(526,p 0x5d75d344f34b1c318818c2)] [])),(2,(dl 10003 [(554,p 0x5d75d74d13cd1483122082),(346,p 0x5d75d75d344f1883162882),(138,p 0xb96a5113cd18a50e1882),(104,p 0x5d75d745144d1883162082),(588,p 0x5d75d144f34910830e1882),(69,p 0x5d75d34513cb10830e1882)] [])),(3,(dl 9996 [(819,p 0x5d75d74d13c62905922082),(441,p 0xb96a5113cd14a50a1082),(252,p 0x5d75d75d34472906962882),(84,p 0x175d744f3cb14a40a1082),(252,p 0x2eb94948f18c60a1082),(21,p 0x5d75d144f3462904922082),(231,p 0x5d75d34513c72905922082)] [])),(4,(dl 10000 [(75,p 0x5d75d75d320c51e6962882),(526,p 0x5d75d144f18c51638e1882),(150,p 0x5d75d744f1cc51a38e1882),(226,p 0x5d75d744f1cc51638e1882),(150,p 0x5cb528421018c60a1082),(451,p 0x5d75d755120c51e6962882),(226,p 0x5d75d755120c51e5962882)] [])),(5,(dl 100005 [(2920,p 0x5d75d144739869638e1882),(9489,p 0x5d75d744839879a4922082),(1095,p 0x5d75d75cb3989a279e3882),(365,p 0x5d75d75cb398ba279a3082),(730,p 0x5d75d75cb398aa269a3082),(730,p 0xb96a5113c739869238e1882),(2190,p 0x5d75513c739869238a1082)] [])),(6,(dl 10005 [(233,p 0x5cb528318c10840a1082),(233,p 0x5d75d32507227964922082),(116,p 0x5d75d121071e59238e1882),(698,p 0x5d75d72d072689e5962882),(465,p 0x5d75d121071e79648e1882),(465,a3),(116,p 0x5d725291e59238a1082)] [])),(7,(dl 10003 [(333,p 0x5d75cb4a09a279a5922082),(333,p 0xb96a50f34b10840a1082),(467,p 0x5d75cb4a0ba689e6962882),(267,p 0x5d75cb4a08a279a4922082),(200,p 0x5d75cb4a08a269638e1882),(200,p 0x2e5a9434529438a1082),(200,p 0x175c94a489a69238e1882)] [])),(8,(dl 9994 [(444,p 0x5d72d492e9a279a5922082),(444,p 0x5d72d492eba689e6962882),(74,p 0x5d72d492eaa679e4922082),(148,p 0x5d72d491e398c10840a1082),(667,p 0x5d72d492679e69638e1882)] [])),(9,t5),(10,t134)])
private theorem t135_ok : checkTreeNode 12 83 2 [1,0,0,0,0,0,0,0,0,0,0] [] subLbs_12 t135 = true := by
  dsimp only [t135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t5_ok, t134_ok]; decide

private def t136 : CertTree := (.advance 9 11 (.branch false (dl 9999 [(1111,a452),(1111,a73),(1111,a53)] []) [(2,(dl 9999 [(1111,a310),(1111,a73),(1111,a54)] [])),(3,(dl 10002 [(1667,a55)] [])),(4,(.branch false (dl 9999 [(1111,a19),(1111,a37),(1111,a316)] []) [(2,(dl 9999 [(1111,a21),(1111,a37),(1111,p 0xbae890730739468841842082102)] [])),(3,b163),(6,(.branch false b171 [(2,.conflictDup 0 3 4 6),(3,(.branch false b172 [(2,.conflictDup 0 5 3 7),(7,(.branch false b34 [(2,.conflictDup 1 4 4 7),(8,.conflictDup 4 7 7 9)])),(8,.conflictDup 3 5 8 11)])),(7,(.branch false b173 [(2,.conflictDup 0 3 5 7),(3,.conflictDup 3 6 5 8),(8,b154)])),(8,.conflictDup 5 7 8 10)])),(7,b174),(8,.conflictDup 4 6 8 10)])),(6,(.branch false (dl 9996 [(833,a328),(833,p 0x1754841c420c3cd24418820c2)] []) [(2,(dl 9996 [(833,p 0xbae4a0e21061e68841842082102),(833,p 0xbaa420e21061e68841842082102)] [])),(3,(dl 9996 [(833,a329),(833,a313)] [])),(4,(.branch false b196 [(2,.conflictDup 0 3 5 7),(3,(.branch false b172 [(2,.conflictDup 0 4 3 6),(7,.conflictDup 3 6 5 8),(8,b178)])),(7,(.branch false b180 [(2,.conflictDup 0 3 4 6),(3,(.branch false (dl 9999 [(3333,p 0x5a521c318818c2)] []) [(2,.conflictDup 2 4 4 7),(8,b117)])),(8,.conflictDup 6 8 8 11)])),(8,.conflictDup 4 6 8 10)])),(7,b179),(8,.conflictDup 5 7 8 10)])),(7,(dl 10002 [(1667,a70)] [])),(8,(dl 9999 [(1111,a74),(1111,a73),(1111,a72)] []))]))
private theorem t136_ok : checkTreeNode 12 83 7 [3,1,0,0,0,6,0,0,0,5,2] [] subLbs_12 t136 = true := by
  decide

private def t137 : CertTree := (.branch false (dl 10000 [(500,a426),(500,p 0x5d74d13cd24418820c2),(500,p 0x5d75d344f34618828c2)] []) [(2,.conflictDup 1 3 9 11),(3,(dl 10008 [(417,p 0x2ebae9a2394834618828c2),(417,a428),(417,p 0x2eba289e314824418820c2),(417,p 0x94a479a294a)] [])),(4,(dl 9996 [(714,p 0x2ebae990628f34618828c2),(714,a199)] [])),(5,t136),(6,(dl 10003 [(556,a392),(185,p 0x2eb9283913cd24418820c2),(370,a393),(556,a394)] [])),(7,(dl 9996 [(714,p 0x2e5a504d13cd24418820c2),(714,a125),(714,p 0x2e5a504d144d2c518820c2)] [])),(8,b193)])
private theorem t137_ok : checkTreeNode 12 83 6 [3,1,0,0,0,0,0,0,0,5,2] [] subLbs_12 t137 = true := by
  dsimp only [t137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t136_ok]; decide

private def t138 : CertTree := (.branch false (dl 10000 [(500,a108),(500,p 0x175d74d13cd24418820c2),(500,p 0x175d75d344f34618828c2)] []) [(2,(dl 10000 [(500,p 0xbae8a279a2908),(500,p 0xbaeba689e68841842082102),(500,p 0xbaebae9a278c41862082902)] [])),(3,(dl 10000 [(500,p 0xbae8a279a29481c318818c2),(500,p 0xbaeba689e314824418820c2),(500,p 0xbaebae9a2394834618828c2)] [])),(4,(dl 10000 [(500,p 0xbae8a278c628b1c318818c2),(500,p 0xbaeba688e628d24418820c2),(500,p 0xbaebae990628f34618828c2)] [])),(5,(dl 10000 [(500,p 0xbae8a239cc34b1c318818c2),(500,p 0xbaeba641cc3cd24418820c2),(500,p 0xbaebae49cc44f34618828c2)] [])),(6,(dl 10000 [(500,a340),(500,p 0xbaeb9283913cd24418820c2),(500,p 0xbaeb96839344f34618828c2)] [])),(7,(dl 10000 [(500,p 0x2e5a5244f34b1c318818c2),(500,p 0xbae5a504d13cd24418820c2),(500,p 0xbae5a505d344f34618828c2)] [])),(8,(dl 10000 [(500,p 0xb96a49144f34b1c318818c2),(500,a423),(500,p 0xb96a4975d344f34618828c2)] [])),(9,t137)])
private theorem t138_ok : checkTreeNode 12 83 5 [3,1,0,0,0,0,0,0,0,0,2] [] subLbs_12 t138 = true := by
  dsimp only [t138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t137_ok]; decide

private def t139 : CertTree := (.advance 0 2 t138)
private theorem t139_ok : checkTreeNode 12 83 4 [3,1,0,0,0,0,0,0,0,0,2] [] subLbs_12 t139 = true := by
  dsimp only [t139, checkTreeNode]; rw [t138_ok]; decide

private def t140 : CertTree := (.branch false (dl 10000 [(500,p 0x2eba289e6963863107),(1000,a546),(500,p 0x2ebae9a279a4883109),(500,p 0x2ebaeba689e68c310b)] []) [(0,t139),(2,(dl 10000 [(500,p 0x2eba289e68a4207),(1000,a546),(500,p 0x175d74d13cd1083084109),(500,p 0x175d75d344f18830c410b)] [])),(3,(dl 10000 [(500,p 0x175d144f3452903863107),(1000,a546),(500,p 0x175d74d13c62904883109),(500,p 0x175d75d344729068c310b)] [])),(4,(dl 10000 [(500,p 0x175d144f18c5163863107),(1000,a546),(500,p 0x175d74d11cc51a4883109),(500,p 0x175d75d320c51e68c310b)] [])),(5,(dl 10000 [(500,p 0x175d14473986963863107),(1000,a546),(500,p 0x175d74c839879a4883109),(500,p 0x175d75c939889e68c310b)] [])),(6,(dl 10000 [(500,p 0x175d121071e6963863107),(1000,a546),(500,p 0x175d725072279a4883109),(500,p 0x175d72d072689e68c310b)] [])),(7,(dl 10000 [(500,p 0x5cb4a489e6963863107),(1000,a546),(500,p 0x175cb4a09a279a4883109),(500,p 0x175cb4a0ba689e68c310b)] [])),(8,(dl 10000 [(500,p 0x172d492289e6963863107),(1000,a546),(500,p 0x172d492e9a279a4883109),(500,p 0x172d492eba689e68c310b)] [])),(9,(dl 10000 [(500,p 0xba289e6963863107),(1000,p 0x5),(500,p 0xbae9a279a4883109),(500,p 0xbaeba689e68c310b)] []))])
private theorem t140_ok : checkTreeNode 12 83 3 [0,1,0,0,0,0,0,0,0,0,2] [] subLbs_12 t140 = true := by
  dsimp only [t140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t139_ok]; decide

private def t141 : CertTree := (.branch false (dl 10000 [(2000,a1),(500,p 0xbaeba289e6963863107),(1000,a545),(500,p 0xbaebae9a279a4883109),(500,p 0xbaebaeba689e68c310b)] []) [(0,(dl 10000 [(2000,a2),(500,p 0x5d75d144f34b1c318818c2),(1000,a3),(500,p 0x5d75d74d13cd24418820c2),(500,p 0x5d75d75d344f34618828c2)] [])),(2,(dl 10000 [(2000,a1),(500,p 0xbaeba289e68a4207),(1000,a545),(500,p 0x5d75d74d13cd1083084109),(500,p 0x5d75d75d344f18830c410b)] [])),(3,(dl 10000 [(2000,a1),(500,p 0x5d75d144f3452903863107),(1000,a545),(500,p 0x5d75d74d13c62904883109),(500,p 0x5d75d75d344729068c310b)] [])),(4,(dl 10000 [(2000,a1),(500,p 0x5d75d144f18c5163863107),(1000,a545),(500,p 0x5d75d74d11cc51a4883109),(500,p 0x5d75d75d320c51e68c310b)] [])),(5,(dl 10000 [(2000,a1),(500,p 0x5d75d14473986963863107),(1000,a545),(500,p 0x5d75d74c839879a4883109),(500,p 0x5d75d75c939889e68c310b)] [])),(6,(dl 10000 [(2000,a1),(500,p 0x5d75d121071e6963863107),(1000,a545),(500,p 0x5d75d725072279a4883109),(500,p 0x5d75d72d072689e68c310b)] [])),(7,(dl 10000 [(2000,a1),(500,p 0x175cb4a489e6963863107),(1000,a545),(500,p 0x5d75cb4a09a279a4883109),(500,p 0x5d75cb4a0ba689e68c310b)] [])),(8,(dl 10000 [(2000,a1),(500,p 0x5d72d492289e6963863107),(1000,a545),(500,p 0x5d72d492e9a279a4883109),(500,p 0x5d72d492eba689e68c310b)] [])),(9,(dl 10000 [(2000,a1),(500,p 0x5cb5a8ba289e6963863107),(1000,p 0x16b585),(500,p 0x5cb5a8bae9a279a4883109),(500,p 0x5cb5a8baeba689e68c310b)] [])),(10,t140)])
private theorem t141_ok : checkTreeNode 12 83 2 [0,1,0,0,0,0,0,0,0,0,0] [] subLbs_12 t141 = true := by
  dsimp only [t141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t140_ok]; decide

private def t142 : CertTree := (.branch true (dl 10003 [(208,p 0x175d75d344f34b249),(208,a0),(417,p 0x175d75d74d13cd2cb),(3125,a1),(625,p 0x175d74513cd2c71c7),(417,p 0x175d75d144f349249)] []) [(0,t135),(1,t141),(2,(dl 10003 [(208,p 0xbaebae9a279a2906249),(208,a0),(417,p 0xbaebaeba689e31062cb),(3125,a1),(625,p 0x2ebae8a279a29081c7),(417,p 0xbaebae8a279a2106249)] [])),(3,(dl 10003 [(230,p 0xbaebae9a278c520b249),(57,p 0x172d4a2279a294a145),(460,p 0xbaebaeba688e520d2cb),(3017,a1),(460,p 0xbaebae8a278c5209249),(86,p 0xbaeba279e68c5209145),(86,p 0xbaebae89e78e520d2cb),(259,p 0x5d725291e318c145),(345,p 0x5cb52839ce145)] [])),(4,(dl 10003 [(457,p 0xbaebaeba6418a3cd2cb),(3198,a1),(609,p 0xbaeba289e318a2c71c7),(25,p 0xbaebae89e398a34b2cb),(203,p 0xbaebaeba2418a3cd34d),(127,p 0xbaebae89e398a3471c7),(102,p 0xbaebae89e398a3491c7),(51,p 0xbaebaa89a318a2c71c7),(254,p 0x5cb5284210145)] [])),(5,(dl 10005 [(152,p 0xb96a5111ce7162108145),(455,p 0xbaebaeb9273113cd2cb),(3182,a1),(606,p 0xbaeba288e730d2c71c7),(606,p 0xbaebae890730f349249)] []))])
private theorem t142_ok : checkTreeNode 12 83 1 [0,0,0,0,0,0,0,0,0,0,0] [] subLbs_12 t142 = true := by
  dsimp only [t142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]; rw [t135_ok, t141_ok]; decide

private def root_12 : CertTree := t142
private theorem root_12_ok : checkTree 12 83 subLbs_12 root_12 = true := by
  unfold checkTree root_12; have hr := t142_ok; simpa [fgInit] using hr

/-- Certified shifted-rank polymatroid lower bound `G(12) >= 83` (`3770` tree nodes). -/
theorem gap_lower_12 : GolombGapLowerBound 12 83 :=
  golombGapLowerBound_of_checkTree subLbs_12_valid root_12_ok

/-- Official `LeapsInBounds.Golomb.LowerBound 12 83` theorem. -/
theorem lower_12 : LowerBound 12 83 :=
  lowerBound_of_golombGapLowerBound (by decide) gap_lower_12

end LeapsInBounds.Proofs.GolombShiftedPolymatroid.Golomb_n12
