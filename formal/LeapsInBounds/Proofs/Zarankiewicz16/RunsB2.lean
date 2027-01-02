import LeapsInBounds.Proofs.Zarankiewicz16.RunsB1

namespace LeapsInBounds.Proofs.Zarankiewicz16
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K10
theorem s5_12 : upto (fun i => go (fld 160 B93.L5 i)) 1 44 = true := by decide +kernel
theorem s5_13 : upto (fun i => go (fld 160 B93.L5 i)) 1 45 = true := by decide +kernel
theorem s5_14 : upto (fun i => go (fld 160 B93.L5 i)) 9 46 = true := by decide +kernel
theorem s5_15 : upto (fun i => go (fld 160 B93.L5 i)) 1 55 = true := by decide +kernel
theorem s5_16 : upto (fun i => go (fld 160 B93.L5 i)) 7 56 = true := by decide +kernel
theorem s5_17 : upto (fun i => go (fld 160 B93.L5 i)) 15 63 = true := by decide +kernel
theorem s5_18 : upto (fun i => go (fld 160 B93.L5 i)) 6 78 = true := by decide +kernel
theorem s5_19 : upto (fun i => go (fld 160 B93.L5 i)) 1 84 = true := by decide +kernel
theorem s5_20 : upto (fun i => go (fld 160 B93.L5 i)) 28 85 = true := by decide +kernel
theorem s5_21 : upto (fun i => go (fld 160 B93.L5 i)) 5 113 = true := by decide +kernel
theorem r5 : runT 160 B93.front (six (skipG go B93.L5 118 B93.T5 B93.P5)) B93.t5 37 = true := by decide +kernel
theorem s6_1 : upto (fun i => go (fld 160 B93.L6 i)) 1 0 = true := by decide +kernel
theorem s6_2 : upto (fun i => go (fld 160 B93.L6 i)) 12 1 = true := by decide +kernel
theorem s6_3 : upto (fun i => go (fld 160 B93.L6 i)) 1 13 = true := by decide +kernel
theorem s6_4 : upto (fun i => go (fld 160 B93.L6 i)) 1 14 = true := by decide +kernel
theorem s6_5 : upto (fun i => go (fld 160 B93.L6 i)) 10 15 = true := by decide +kernel
theorem s6_6 : upto (fun i => go (fld 160 B93.L6 i)) 1 25 = true := by decide +kernel
theorem s6_7 : upto (fun i => go (fld 160 B93.L6 i)) 12 26 = true := by decide +kernel
theorem s6_8 : upto (fun i => go (fld 160 B93.L6 i)) 10 38 = true := by decide +kernel
theorem s6_9 : upto (fun i => go (fld 160 B93.L6 i)) 1 48 = true := by decide +kernel
theorem up5 : Part 160 B93.front (Fine six go) 0 38 := Part.split up4 (((((((((((((((((((((Goes.nil.step s5_1).step s5_2).step s5_3).step s5_4).step s5_5).step s5_6).step s5_7).step s5_8).step s5_9).step s5_10).step s5_11).step s5_12).step s5_13).step s5_14).step s5_15).step s5_16).step s5_17).step s5_18).step s5_19).step s5_20).step s5_21) r5 (by decide +kernel)
end Karp.K10
end LeapsInBounds.Proofs.Zarankiewicz16
