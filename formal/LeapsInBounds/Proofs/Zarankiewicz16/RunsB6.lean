import LeapsInBounds.Proofs.Zarankiewicz16.RunsB5

namespace LeapsInBounds.Proofs.Zarankiewicz16
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K10
theorem s14_5 : upto (fun i => go (fld 160 B93.L14 i)) 56 177 = true := by decide +kernel
theorem s14_6 : upto (fun i => go (fld 160 B93.L14 i)) 93 233 = true := by decide +kernel
theorem s14_7 : upto (fun i => go (fld 160 B93.L14 i)) 16 326 = true := by decide +kernel
theorem s14_8 : upto (fun i => go (fld 160 B93.L14 i)) 33 342 = true := by decide +kernel
theorem s14_9 : upto (fun i => go (fld 160 B93.L14 i)) 73 375 = true := by decide +kernel
theorem s14_10 : upto (fun i => go (fld 160 B93.L14 i)) 14 448 = true := by decide +kernel
theorem r14 : runT 160 B93.front (six (skipG go B93.L14 462 B93.T14 B93.P14)) B93.t14 51 = true := by decide +kernel
theorem s15_1 : upto (fun i => go (fld 160 B93.L15 i)) 1 0 = true := by decide +kernel
theorem s15_2 : upto (fun i => go (fld 160 B93.L15 i)) 1 1 = true := by decide +kernel
theorem s15_3 : upto (fun i => go (fld 160 B93.L15 i)) 1 2 = true := by decide +kernel
theorem r15 : runT 160 B93.front (six (skipG go B93.L15 3 B93.T15 B93.P15)) B93.t15 52 = true := by decide +kernel
theorem s16_1 : upto (fun i => go (fld 160 B93.L16 i)) 59 0 = true := by decide +kernel
theorem s16_2 : upto (fun i => go (fld 160 B93.L16 i)) 41 59 = true := by decide +kernel
theorem s16_3 : upto (fun i => go (fld 160 B93.L16 i)) 55 100 = true := by decide +kernel
theorem s16_4 : upto (fun i => go (fld 160 B93.L16 i)) 64 155 = true := by decide +kernel
theorem s16_5 : upto (fun i => go (fld 160 B93.L16 i)) 115 219 = true := by decide +kernel
theorem r16 : runT 160 B93.front (six (skipG go B93.L16 334 B93.T16 B93.P16)) B93.t16 53 = true := by decide +kernel
theorem up14 : Part 160 B93.front (Fine six go) 0 52 := Part.split up13 ((((((((((Goes.nil.step s14_1).step s14_2).step s14_3).step s14_4).step s14_5).step s14_6).step s14_7).step s14_8).step s14_9).step s14_10) r14 (by decide +kernel)
theorem up15 : Part 160 B93.front (Fine six go) 0 53 := Part.split up14 (((Goes.nil.step s15_1).step s15_2).step s15_3) r15 (by decide +kernel)
theorem up16 : Part 160 B93.front (Fine six go) 0 54 := Part.split up15 (((((Goes.nil.step s16_1).step s16_2).step s16_3).step s16_4).step s16_5) r16 (by decide +kernel)
end Karp.K10
end LeapsInBounds.Proofs.Zarankiewicz16
