import LeapsInBounds.Proofs.Zarankiewicz16.SixFacts
import LeapsInBounds.Proofs.Zarankiewicz16.Six100

namespace LeapsInBounds.Proofs.Zarankiewicz16
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r0 : runT 160 A100.front (six go) A100.t0 0 = true := by decide +kernel
theorem s1_1 : upto (fun i => go (fld 160 A100.L1 i)) 1 0 = true := by decide +kernel
theorem s1_2 : upto (fun i => go (fld 160 A100.L1 i)) 4 1 = true := by decide +kernel
theorem r1 : runT 160 A100.front (six (skipG go A100.L1 5 A100.T1 A100.P1)) A100.t1 10 = true := by decide +kernel
theorem r2 : runT 160 A100.front (six go) A100.t2 11 = true := by decide +kernel
theorem r3 : runT 160 A100.front (six go) A100.t3 57 = true := by decide +kernel
theorem s4_1 : upto (fun i => go (fld 160 A100.L4 i)) 1 0 = true := by decide +kernel
theorem s4_2 : upto (fun i => go (fld 160 A100.L4 i)) 3 1 = true := by decide +kernel
theorem s4_3 : upto (fun i => go (fld 160 A100.L4 i)) 8 4 = true := by decide +kernel
theorem s4_4 : upto (fun i => go (fld 160 A100.L4 i)) 5 12 = true := by decide +kernel
theorem s4_5 : upto (fun i => go (fld 160 A100.L4 i)) 1 17 = true := by decide +kernel
theorem s4_6 : upto (fun i => go (fld 160 A100.L4 i)) 1 18 = true := by decide +kernel
theorem r4 : runT 160 A100.front (six (skipG go A100.L4 19 A100.T4 A100.P4)) A100.t4 64 = true := by decide +kernel
theorem r5 : runT 160 A100.front (six go) A100.t5 65 = true := by decide +kernel
theorem r6 : runT 160 A100.front (six go) A100.t6 66 = true := by decide +kernel
theorem r7 : runT 160 A100.front (six go) A100.t7 111 = true := by decide +kernel
theorem r8 : runT 160 A100.front (six go) A100.t8 140 = true := by decide +kernel
theorem r9 : runT 160 A100.front (six go) A100.t9 162 = true := by decide +kernel
theorem r10 : runT 160 A100.front (six go) A100.t10 171 = true := by decide +kernel
theorem r11 : runT 160 A100.front (six go) A100.t11 188 = true := by decide +kernel
theorem s12_1 : upto (fun i => go (fld 160 A100.L12 i)) 1 0 = true := by decide +kernel
theorem s12_2 : upto (fun i => go (fld 160 A100.L12 i)) 6 1 = true := by decide +kernel
theorem r12 : runT 160 A100.front (six (skipG go A100.L12 7 A100.T12 A100.P12)) A100.t12 197 = true := by decide +kernel
theorem r13 : runT 160 A100.front (six go) A100.t13 198 = true := by decide +kernel
theorem r14 : runT 160 A100.front (six go) A100.t14 220 = true := by decide +kernel
theorem r15 : runT 160 A100.front (six go) A100.t15 242 = true := by decide +kernel
theorem r16 : runT 160 A100.front (six go) A100.t16 245 = true := by decide +kernel
theorem r17 : runT 160 A100.front (six go) A100.t17 247 = true := by decide +kernel
theorem s18_1 : upto (fun i => go (fld 160 A100.L18 i)) 1 0 = true := by decide +kernel
theorem s18_2 : upto (fun i => go (fld 160 A100.L18 i)) 1 1 = true := by decide +kernel
theorem s18_3 : upto (fun i => go (fld 160 A100.L18 i)) 1 2 = true := by decide +kernel
theorem r18 : runT 160 A100.front (six (skipG go A100.L18 3 A100.T18 A100.P18)) A100.t18 254 = true := by decide +kernel
theorem r19 : runT 160 A100.front (six go) A100.t19 255 = true := by decide +kernel
theorem r20 : runT 160 A100.front (six go) A100.t20 282 = true := by decide +kernel
theorem r21 : runT 160 A100.front (six go) A100.t21 291 = true := by decide +kernel
theorem r22 : runT 160 A100.front (six go) A100.t22 304 = true := by decide +kernel
theorem r23 : runT 160 A100.front (six go) A100.t23 345 = true := by decide +kernel
theorem up0 : Part 160 A100.front (Fine six go) 0 10 := Part.step Part.nil r0 (by decide +kernel)
theorem up1 : Part 160 A100.front (Fine six go) 0 11 := Part.split up0 ((Goes.nil.step s1_1).step s1_2) r1 (by decide +kernel)
theorem up2 : Part 160 A100.front (Fine six go) 0 57 := Part.step up1 r2 (by decide +kernel)
theorem up3 : Part 160 A100.front (Fine six go) 0 64 := Part.step up2 r3 (by decide +kernel)
theorem up4 : Part 160 A100.front (Fine six go) 0 65 := Part.split up3 ((((((Goes.nil.step s4_1).step s4_2).step s4_3).step s4_4).step s4_5).step s4_6) r4 (by decide +kernel)
theorem up5 : Part 160 A100.front (Fine six go) 0 66 := Part.step up4 r5 (by decide +kernel)
theorem up6 : Part 160 A100.front (Fine six go) 0 111 := Part.step up5 r6 (by decide +kernel)
theorem up7 : Part 160 A100.front (Fine six go) 0 140 := Part.step up6 r7 (by decide +kernel)
theorem up8 : Part 160 A100.front (Fine six go) 0 162 := Part.step up7 r8 (by decide +kernel)
theorem up9 : Part 160 A100.front (Fine six go) 0 171 := Part.step up8 r9 (by decide +kernel)
theorem up10 : Part 160 A100.front (Fine six go) 0 188 := Part.step up9 r10 (by decide +kernel)
theorem up11 : Part 160 A100.front (Fine six go) 0 197 := Part.step up10 r11 (by decide +kernel)
theorem up12 : Part 160 A100.front (Fine six go) 0 198 := Part.split up11 ((Goes.nil.step s12_1).step s12_2) r12 (by decide +kernel)
theorem up13 : Part 160 A100.front (Fine six go) 0 220 := Part.step up12 r13 (by decide +kernel)
theorem up14 : Part 160 A100.front (Fine six go) 0 242 := Part.step up13 r14 (by decide +kernel)
theorem up15 : Part 160 A100.front (Fine six go) 0 245 := Part.step up14 r15 (by decide +kernel)
theorem up16 : Part 160 A100.front (Fine six go) 0 247 := Part.step up15 r16 (by decide +kernel)
theorem up17 : Part 160 A100.front (Fine six go) 0 254 := Part.step up16 r17 (by decide +kernel)
theorem up18 : Part 160 A100.front (Fine six go) 0 255 := Part.split up17 (((Goes.nil.step s18_1).step s18_2).step s18_3) r18 (by decide +kernel)
theorem up19 : Part 160 A100.front (Fine six go) 0 282 := Part.step up18 r19 (by decide +kernel)
theorem up20 : Part 160 A100.front (Fine six go) 0 291 := Part.step up19 r20 (by decide +kernel)
theorem up21 : Part 160 A100.front (Fine six go) 0 304 := Part.step up20 r21 (by decide +kernel)
theorem up22 : Part 160 A100.front (Fine six go) 0 345 := Part.step up21 r22 (by decide +kernel)
theorem up23 : Part 160 A100.front (Fine six go) 0 350 := Part.step up22 r23 (by decide +kernel)
end Karp.K11
end LeapsInBounds.Proofs.Zarankiewicz16
