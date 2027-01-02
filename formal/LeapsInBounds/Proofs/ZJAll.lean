import LeapsInBounds.Proofs.ZJProof0
import LeapsInBounds.Proofs.ZJProof1
import LeapsInBounds.Proofs.ZJProof2
import LeapsInBounds.Proofs.ZJProof3
import LeapsInBounds.Proofs.ZJProof4
import LeapsInBounds.Proofs.ZJProof5
import LeapsInBounds.Proofs.ZJProof6
import LeapsInBounds.Proofs.ZJProof7
import LeapsInBounds.Proofs.ZJProof8
import LeapsInBounds.Proofs.ZJProof9
import LeapsInBounds.Proofs.ZJProof10
import LeapsInBounds.Proofs.ZJProof11
import LeapsInBounds.Proofs.ZJProof12
import LeapsInBounds.Proofs.ZJProof13
import LeapsInBounds.Proofs.ZJProof14
import LeapsInBounds.Proofs.ZJProof15
import LeapsInBounds.Proofs.ZJProof16
import LeapsInBounds.Proofs.ZJProof17
import LeapsInBounds.Proofs.ZJProof18
import LeapsInBounds.Proofs.ZJProof19
import LeapsInBounds.Proofs.ZJProof20
import LeapsInBounds.Proofs.ZJProof21
import LeapsInBounds.Proofs.ZJProof22
import LeapsInBounds.Proofs.ZJProof23
import LeapsInBounds.Proofs.ZJProof24
import LeapsInBounds.Proofs.ZJProof25
import LeapsInBounds.Proofs.ZJProof26
import LeapsInBounds.Proofs.ZJProof27
import LeapsInBounds.Proofs.ZJProof28
import LeapsInBounds.Proofs.ZJProof29
import LeapsInBounds.Proofs.ZJProof30
import LeapsInBounds.Proofs.ZJProof31
import LeapsInBounds.Proofs.ZJProof32
import LeapsInBounds.Proofs.ZJProof33
import LeapsInBounds.Proofs.ZJProof34
import LeapsInBounds.Proofs.ZJProof35
import LeapsInBounds.Proofs.ZJProof36
import LeapsInBounds.Proofs.ZJProof37
import LeapsInBounds.Proofs.ZJProof38
import LeapsInBounds.Proofs.ZJProof39

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem h8_2 : Safe (spec 8) d8_2 :=
  finish u2 (start (spec 8))

theorem h8_1 : Safe (spec 8) d8_1 :=
  finish u1 h8_2

theorem h8_0 : Safe (spec 8) d8_0 :=
  finish u0 h8_1

theorem r8 : Reject (spec 8) [] := from_first h8_0 (by decide) (by decide)

theorem h9_3 : Safe (spec 9) d9_3 :=
  finish u6 (start (spec 9))

theorem h9_2 : Safe (spec 9) d9_2 :=
  finish u5 h9_3

theorem h9_1 : Safe (spec 9) d9_1 :=
  finish u4 h9_2

theorem h9_0 : Safe (spec 9) d9_0 :=
  finish u3 h9_1

theorem r9 : Reject (spec 9) [] := from_first h9_0 (by decide) (by decide)

theorem h10_7 : Safe (spec 10) d10_7 :=
  finish u14 (start (spec 10))

theorem h10_6 : Safe (spec 10) d10_6 :=
  finish u13 h10_7

theorem h10_5 : Safe (spec 10) d10_5 :=
  finish u12 h10_6

theorem h10_4 : Safe (spec 10) d10_4 :=
  finish u11 h10_5

theorem h10_3 : Safe (spec 10) d10_3 :=
  finish u10 h10_4

theorem h10_2 : Safe (spec 10) d10_2 :=
  finish u9 h10_3

theorem h10_1 : Safe (spec 10) d10_1 :=
  finish u8 h10_2

theorem h10_0 : Safe (spec 10) d10_0 :=
  finish u7 h10_1

theorem r10 : Reject (spec 10) [] := from_first h10_0 (by decide) (by decide)

theorem h11_14 : Safe (spec 11) d11_14 :=
  finish u66 (start (spec 11))

theorem h11_13 : Safe (spec 11) d11_13 :=
  finish u65 h11_14

theorem h11_12 : Safe (spec 11) d11_12 :=
  finish u64 h11_13

theorem h11_11 : Safe (spec 11) d11_11 :=
  finish u63 h11_12

theorem h11_10 : Safe (spec 11) d11_10 :=
  finish (splice u61 u62) h11_11

theorem h11_9 : Safe (spec 11) d11_9 :=
  finish (splice (splice u55 (splice u56 u57)) (splice u58 (splice u59 u60))) h11_10

theorem h11_8 : Safe (spec 11) d11_8 :=
  finish (splice (splice (splice u45 u46) (splice u47 (splice u48 u49))) (splice (splice u50 u51) (splice u52 (splice u53 u54)))) h11_9

theorem h11_7 : Safe (spec 11) d11_7 :=
  finish (splice (splice (splice u35 u36) (splice u37 (splice u38 u39))) (splice (splice u40 u41) (splice u42 (splice u43 u44)))) h11_8

theorem h11_6 : Safe (spec 11) d11_6 :=
  finish (splice (splice (splice u27 u28) (splice u29 u30)) (splice (splice u31 u32) (splice u33 u34))) h11_7

theorem h11_5 : Safe (spec 11) d11_5 :=
  finish (splice (splice u23 u24) (splice u25 u26)) h11_6

theorem h11_4 : Safe (spec 11) d11_4 :=
  finish (splice u21 u22) h11_5

theorem h11_3 : Safe (spec 11) d11_3 :=
  finish (splice u19 u20) h11_4

theorem h11_2 : Safe (spec 11) d11_2 :=
  finish (splice u17 u18) h11_3

theorem h11_1 : Safe (spec 11) d11_1 :=
  finish u16 h11_2

theorem h11_0 : Safe (spec 11) d11_0 :=
  finish u15 h11_1

theorem r11 : Reject (spec 11) [] := from_first h11_0 (by decide) (by decide)

theorem h12_15 : Safe (spec 12) d12_15 :=
  finish u246 (start (spec 12))

theorem h12_14 : Safe (spec 12) d12_14 :=
  finish u245 h12_15

theorem h12_13 : Safe (spec 12) d12_13 :=
  finish u244 h12_14

theorem h12_12 : Safe (spec 12) d12_12 :=
  finish u243 h12_13

theorem h12_11 : Safe (spec 12) d12_11 :=
  finish u242 h12_12

theorem h12_10 : Safe (spec 12) d12_10 :=
  finish u241 h12_11

theorem h12_9 : Safe (spec 12) d12_9 :=
  finish (splice (splice u235 (splice u236 u237)) (splice u238 (splice u239 u240))) h12_10

theorem h12_8 : Safe (spec 12) d12_8 :=
  finish (splice (splice (splice (splice u214 u215) (splice u216 (splice u217 u218))) (splice (splice u219 u220) (splice u221 (splice u222 u223)))) (splice (splice (splice u224 u225) (splice u226 (splice u227 u228))) (splice (splice u229 (splice u230 u231)) (splice u232 (splice u233 u234))))) h12_9

theorem h12_7 : Safe (spec 12) d12_7 :=
  finish (splice (splice (splice (splice (splice u176 u177) (splice u178 u179)) (splice (splice u180 u181) (splice u182 (splice u183 u184)))) (splice (splice (splice u185 u186) (splice u187 (splice u188 u189))) (splice (splice u190 u191) (splice u192 (splice u193 u194))))) (splice (splice (splice (splice u195 u196) (splice u197 u198)) (splice (splice u199 u200) (splice u201 (splice u202 u203)))) (splice (splice (splice u204 u205) (splice u206 (splice u207 u208))) (splice (splice u209 u210) (splice u211 (splice u212 u213)))))) h12_8

theorem h12_6 : Safe (spec 12) d12_6 :=
  finish (splice (splice (splice (splice (splice u133 u134) (splice u135 (splice u136 u137))) (splice (splice u138 u139) (splice u140 (splice u141 u142)))) (splice (splice (splice u143 u144) (splice u145 (splice u146 u147))) (splice (splice u148 (splice u149 u150)) (splice u151 (splice u152 u153))))) (splice (splice (splice (splice u154 u155) (splice u156 (splice u157 u158))) (splice (splice u159 (splice u160 u161)) (splice u162 (splice u163 u164)))) (splice (splice (splice u165 u166) (splice u167 (splice u168 u169))) (splice (splice u170 (splice u171 u172)) (splice u173 (splice u174 u175)))))) h12_7

theorem h12_5 : Safe (spec 12) d12_5 :=
  finish (splice (splice (splice (splice (splice u101 u102) (splice u103 u104)) (splice (splice u105 u106) (splice u107 u108))) (splice (splice (splice u109 u110) (splice u111 u112)) (splice (splice u113 u114) (splice u115 u116)))) (splice (splice (splice (splice u117 u118) (splice u119 u120)) (splice (splice u121 u122) (splice u123 u124))) (splice (splice (splice u125 u126) (splice u127 u128)) (splice (splice u129 u130) (splice u131 u132))))) h12_6

theorem h12_4 : Safe (spec 12) d12_4 :=
  finish (splice (splice (splice (splice u85 u86) (splice u87 u88)) (splice (splice u89 u90) (splice u91 u92))) (splice (splice (splice u93 u94) (splice u95 u96)) (splice (splice u97 u98) (splice u99 u100)))) h12_5

theorem h12_3 : Safe (spec 12) d12_3 :=
  finish (splice (splice (splice u76 u77) (splice u78 u79)) (splice (splice u80 u81) (splice u82 (splice u83 u84)))) h12_4

theorem h12_2 : Safe (spec 12) d12_2 :=
  finish (splice (splice u70 (splice u71 u72)) (splice u73 (splice u74 u75))) h12_3

theorem h12_1 : Safe (spec 12) d12_1 :=
  finish (splice u68 u69) h12_2

theorem h12_0 : Safe (spec 12) d12_0 :=
  finish u67 h12_1

theorem r12 : Reject (spec 12) [] := from_first h12_0 (by decide) (by decide)

#print axioms r12

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
