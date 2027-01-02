import LeapsInBounds.Proofs.ZArcEnd
import LeapsInBounds.Proofs.ZArcProof0
import LeapsInBounds.Proofs.ZArcProof1
import LeapsInBounds.Proofs.ZArcProof2
import LeapsInBounds.Proofs.ZArcProof3
import LeapsInBounds.Proofs.ZArcProof4
import LeapsInBounds.Proofs.ZArcProof5
import LeapsInBounds.Proofs.ZArcProof6
import LeapsInBounds.Proofs.ZArcProof7
import LeapsInBounds.Proofs.ZArcProof8
import LeapsInBounds.Proofs.ZArcProof9
import LeapsInBounds.Proofs.ZArcProof10
import LeapsInBounds.Proofs.ZArcProof11
import LeapsInBounds.Proofs.ZArcProof12
import LeapsInBounds.Proofs.ZArcProof13
import LeapsInBounds.Proofs.ZArcProof14
import LeapsInBounds.Proofs.ZArcProof15
import LeapsInBounds.Proofs.ZArcProof16
import LeapsInBounds.Proofs.ZArcProof17
import LeapsInBounds.Proofs.ZArcProof18
import LeapsInBounds.Proofs.ZArcProof19
import LeapsInBounds.Proofs.ZArcProof20
import LeapsInBounds.Proofs.ZArcProof21
import LeapsInBounds.Proofs.ZArcProof22
import LeapsInBounds.Proofs.ZArcProof23
import LeapsInBounds.Proofs.ZArcProof24
import LeapsInBounds.Proofs.ZArcProof25
import LeapsInBounds.Proofs.ZArcProof26
import LeapsInBounds.Proofs.ZArcProof27
import LeapsInBounds.Proofs.ZArcProof28
import LeapsInBounds.Proofs.ZArcProof29
import LeapsInBounds.Proofs.ZArcProof30
import LeapsInBounds.Proofs.ZArcProof31
import LeapsInBounds.Proofs.ZArcProof32
import LeapsInBounds.Proofs.ZArcProof33
import LeapsInBounds.Proofs.ZArcProof34
import LeapsInBounds.Proofs.ZArcProof35
import LeapsInBounds.Proofs.ZArcProof36
import LeapsInBounds.Proofs.ZArcProof37
import LeapsInBounds.Proofs.ZArcProof38
import LeapsInBounds.Proofs.ZArcProof39
import LeapsInBounds.Proofs.ZArcProof40
import LeapsInBounds.Proofs.ZArcProof41

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem h15 : Safe proto d15 :=
  finish t236 (start proto)

theorem h14 : Safe proto d14 :=
  finish (splice t234 t235) h15

theorem h13 : Safe proto d13 :=
  finish (splice (splice t229 t230) (splice t231 (splice t232 t233))) h14

theorem h12 : Safe proto d12 :=
  finish (splice (splice t223 (splice t224 t225)) (splice t226 (splice t227 t228))) h13

theorem h11 : Safe proto d11 :=
  finish (splice (splice t219 t220) (splice t221 t222)) h12

theorem h10 : Safe proto d10 :=
  finish (splice t216 (splice t217 t218)) h11

theorem h9 : Safe proto d9 :=
  finish (splice (splice (splice t206 t207) (splice t208 (splice t209 t210))) (splice (splice t211 t212) (splice t213 (splice t214 t215)))) h10

theorem h8 : Safe proto d8 :=
  finish (splice (splice (splice (splice t177 (splice t178 t179)) (splice (splice t180 t181) (splice t182 t183))) (splice (splice t184 (splice t185 t186)) (splice (splice t187 t188) (splice t189 t190)))) (splice (splice (splice t191 (splice t192 t193)) (splice (splice t194 t195) (splice t196 t197))) (splice (splice (splice t198 t199) (splice t200 t201)) (splice (splice t202 t203) (splice t204 t205))))) h9

theorem h7 : Safe proto d7 :=
  finish (splice (splice (splice (splice (splice t131 t132) (splice t133 (splice t134 t135))) (splice (splice t136 (splice t137 t138)) (splice t139 (splice t140 t141)))) (splice (splice (splice t142 (splice t143 t144)) (splice t145 (splice t146 t147))) (splice (splice t148 (splice t149 t150)) (splice t151 (splice t152 t153))))) (splice (splice (splice (splice t154 t155) (splice t156 (splice t157 t158))) (splice (splice t159 (splice t160 t161)) (splice t162 (splice t163 t164)))) (splice (splice (splice t165 (splice t166 t167)) (splice t168 (splice t169 t170))) (splice (splice t171 (splice t172 t173)) (splice t174 (splice t175 t176)))))) h8

theorem h6 : Safe proto d6 :=
  finish (splice (splice (splice (splice (splice t79 (splice t80 t81)) (splice t82 (splice t83 t84))) (splice (splice t85 (splice t86 t87)) (splice (splice t88 t89) (splice t90 t91)))) (splice (splice (splice t92 (splice t93 t94)) (splice t95 (splice t96 t97))) (splice (splice t98 (splice t99 t100)) (splice (splice t101 t102) (splice t103 t104))))) (splice (splice (splice (splice t105 (splice t106 t107)) (splice t108 (splice t109 t110))) (splice (splice t111 (splice t112 t113)) (splice (splice t114 t115) (splice t116 t117)))) (splice (splice (splice t118 (splice t119 t120)) (splice t121 (splice t122 t123))) (splice (splice t124 (splice t125 t126)) (splice (splice t127 t128) (splice t129 t130)))))) h7

theorem h5 : Safe proto d5 :=
  finish (splice (splice (splice (splice (splice t41 t42) (splice t43 t44)) (splice (splice t45 t46) (splice t47 (splice t48 t49)))) (splice (splice (splice t50 t51) (splice t52 (splice t53 t54))) (splice (splice t55 t56) (splice t57 (splice t58 t59))))) (splice (splice (splice (splice t60 t61) (splice t62 t63)) (splice (splice t64 t65) (splice t66 (splice t67 t68)))) (splice (splice (splice t69 t70) (splice t71 (splice t72 t73))) (splice (splice t74 t75) (splice t76 (splice t77 t78)))))) h6

theorem h4 : Safe proto d4 :=
  finish (splice (splice (splice (splice t22 t23) (splice t24 t25)) (splice (splice t26 t27) (splice t28 (splice t29 t30)))) (splice (splice (splice t31 t32) (splice t33 (splice t34 t35))) (splice (splice t36 t37) (splice t38 (splice t39 t40))))) h5

theorem h3 : Safe proto d3 :=
  finish (splice (splice (splice t11 t12) (splice t13 (splice t14 t15))) (splice (splice t16 (splice t17 t18)) (splice t19 (splice t20 t21)))) h4

theorem h2 : Safe proto d2 :=
  finish (splice (splice (splice t3 t4) (splice t5 t6)) (splice (splice t7 t8) (splice t9 t10))) h3

theorem h1 : Safe proto d1 :=
  finish (splice t1 t2) h2

theorem h0 : Safe proto d0 :=
  finish t0 h1

theorem rectangular : Reject proto [] := from_first h0 (by decide) (by decide)

theorem upper_18_5 : LeapsInBounds.Zarankiewicz.UpperBound 18 5 234 :=
  upper_with_cap (long_of_tree rectangular)

#print axioms upper_18_5

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
