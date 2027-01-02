import LeapsInBounds.Proofs.Zarankiewicz16.RunsB2

namespace LeapsInBounds.Proofs.Zarankiewicz16
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K10
theorem s6_10 : upto (fun i => go (fld 160 B93.L6 i)) 1 49 = true := by decide +kernel
theorem s6_11 : upto (fun i => go (fld 160 B93.L6 i)) 1 50 = true := by decide +kernel
theorem s6_12 : upto (fun i => go (fld 160 B93.L6 i)) 25 51 = true := by decide +kernel
theorem r6 : runT 160 B93.front (six (skipG go B93.L6 76 B93.T6 B93.P6)) B93.t6 38 = true := by decide +kernel
theorem r7 : runT 160 B93.front (six go) B93.t7 39 = true := by decide +kernel
theorem s8_1 : upto (fun i => go (fld 160 B93.L8 i)) 47 0 = true := by decide +kernel
theorem s8_2 : upto (fun i => go (fld 160 B93.L8 i)) 33 47 = true := by decide +kernel
theorem s8_3 : upto (fun i => go (fld 160 B93.L8 i)) 51 80 = true := by decide +kernel
theorem s8_4 : upto (fun i => go (fld 160 B93.L8 i)) 6 131 = true := by decide +kernel
theorem s8_5 : upto (fun i => go (fld 160 B93.L8 i)) 29 137 = true := by decide +kernel
theorem s8_6 : upto (fun i => go (fld 160 B93.L8 i)) 56 166 = true := by decide +kernel
theorem s8_7 : upto (fun i => go (fld 160 B93.L8 i)) 87 222 = true := by decide +kernel
theorem s8_8 : upto (fun i => go (fld 160 B93.L8 i)) 76 309 = true := by decide +kernel
theorem s8_9 : upto (fun i => go (fld 160 B93.L8 i)) 67 385 = true := by decide +kernel
theorem s8_10 : upto (fun i => go (fld 160 B93.L8 i)) 47 452 = true := by decide +kernel
theorem s8_11 : upto (fun i => go (fld 160 B93.L8 i)) 40 499 = true := by decide +kernel
theorem s8_12 : upto (fun i => go (fld 160 B93.L8 i)) 50 539 = true := by decide +kernel
theorem s8_13 : upto (fun i => go (fld 160 B93.L8 i)) 81 589 = true := by decide +kernel
theorem s8_14 : upto (fun i => go (fld 160 B93.L8 i)) 30 670 = true := by decide +kernel
theorem s8_15 : upto (fun i => go (fld 160 B93.L8 i)) 34 700 = true := by decide +kernel
theorem up6 : Part 160 B93.front (Fine six go) 0 39 := Part.split up5 ((((((((((((Goes.nil.step s6_1).step s6_2).step s6_3).step s6_4).step s6_5).step s6_6).step s6_7).step s6_8).step s6_9).step s6_10).step s6_11).step s6_12) r6 (by decide +kernel)
theorem up7 : Part 160 B93.front (Fine six go) 0 41 := Part.step up6 r7 (by decide +kernel)
end Karp.K10
end LeapsInBounds.Proofs.Zarankiewicz16
