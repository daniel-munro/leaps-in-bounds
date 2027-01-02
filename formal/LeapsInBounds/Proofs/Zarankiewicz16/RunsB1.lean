import LeapsInBounds.Proofs.Zarankiewicz16.RunsB0

namespace LeapsInBounds.Proofs.Zarankiewicz16
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K10
theorem s4_14 : upto (fun i => go (fld 160 B93.L4 i)) 72 278 = true := by decide +kernel
theorem s4_15 : upto (fun i => go (fld 160 B93.L4 i)) 88 350 = true := by decide +kernel
theorem s4_16 : upto (fun i => go (fld 160 B93.L4 i)) 44 438 = true := by decide +kernel
theorem s4_17 : upto (fun i => go (fld 160 B93.L4 i)) 47 482 = true := by decide +kernel
theorem s4_18 : upto (fun i => go (fld 160 B93.L4 i)) 20 529 = true := by decide +kernel
theorem s4_19 : upto (fun i => go (fld 160 B93.L4 i)) 56 549 = true := by decide +kernel
theorem s4_20 : upto (fun i => go (fld 160 B93.L4 i)) 67 605 = true := by decide +kernel
theorem s4_21 : upto (fun i => go (fld 160 B93.L4 i)) 26 672 = true := by decide +kernel
theorem r4 : runT 160 B93.front (six (skipG go B93.L4 698 B93.T4 B93.P4)) B93.t4 36 = true := by decide +kernel
theorem s5_1 : upto (fun i => go (fld 160 B93.L5 i)) 1 0 = true := by decide +kernel
theorem s5_2 : upto (fun i => go (fld 160 B93.L5 i)) 1 1 = true := by decide +kernel
theorem s5_3 : upto (fun i => go (fld 160 B93.L5 i)) 6 2 = true := by decide +kernel
theorem s5_4 : upto (fun i => go (fld 160 B93.L5 i)) 1 8 = true := by decide +kernel
theorem s5_5 : upto (fun i => go (fld 160 B93.L5 i)) 8 9 = true := by decide +kernel
theorem s5_6 : upto (fun i => go (fld 160 B93.L5 i)) 1 17 = true := by decide +kernel
theorem s5_7 : upto (fun i => go (fld 160 B93.L5 i)) 19 18 = true := by decide +kernel
theorem s5_8 : upto (fun i => go (fld 160 B93.L5 i)) 1 37 = true := by decide +kernel
theorem s5_9 : upto (fun i => go (fld 160 B93.L5 i)) 3 38 = true := by decide +kernel
theorem s5_10 : upto (fun i => go (fld 160 B93.L5 i)) 2 41 = true := by decide +kernel
theorem s5_11 : upto (fun i => go (fld 160 B93.L5 i)) 1 43 = true := by decide +kernel
theorem up4 : Part 160 B93.front (Fine six go) 0 37 := Part.split up3 (((((((((((((((((((((Goes.nil.step s4_1).step s4_2).step s4_3).step s4_4).step s4_5).step s4_6).step s4_7).step s4_8).step s4_9).step s4_10).step s4_11).step s4_12).step s4_13).step s4_14).step s4_15).step s4_16).step s4_17).step s4_18).step s4_19).step s4_20).step s4_21) r4 (by decide +kernel)
end Karp.K10
end LeapsInBounds.Proofs.Zarankiewicz16
