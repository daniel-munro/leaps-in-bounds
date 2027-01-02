import LeapsInBounds.Proofs.Zarankiewicz16.RunsB3

namespace LeapsInBounds.Proofs.Zarankiewicz16
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K10
theorem s8_16 : upto (fun i => go (fld 160 B93.L8 i)) 32 734 = true := by decide +kernel
theorem s8_17 : upto (fun i => go (fld 160 B93.L8 i)) 67 766 = true := by decide +kernel
theorem s8_18 : upto (fun i => go (fld 160 B93.L8 i)) 81 833 = true := by decide +kernel
theorem s8_19 : upto (fun i => go (fld 160 B93.L8 i)) 19 914 = true := by decide +kernel
theorem s8_20 : upto (fun i => go (fld 160 B93.L8 i)) 29 933 = true := by decide +kernel
theorem s8_21 : upto (fun i => go (fld 160 B93.L8 i)) 17 962 = true := by decide +kernel
theorem s8_22 : upto (fun i => go (fld 160 B93.L8 i)) 47 979 = true := by decide +kernel
theorem s8_23 : upto (fun i => go (fld 160 B93.L8 i)) 49 1026 = true := by decide +kernel
theorem s8_24 : upto (fun i => go (fld 160 B93.L8 i)) 68 1075 = true := by decide +kernel
theorem s8_25 : upto (fun i => go (fld 160 B93.L8 i)) 16 1143 = true := by decide +kernel
theorem s8_26 : upto (fun i => go (fld 160 B93.L8 i)) 80 1159 = true := by decide +kernel
theorem s8_27 : upto (fun i => go (fld 160 B93.L8 i)) 50 1239 = true := by decide +kernel
theorem s8_28 : upto (fun i => go (fld 160 B93.L8 i)) 39 1289 = true := by decide +kernel
theorem s8_29 : upto (fun i => go (fld 160 B93.L8 i)) 86 1328 = true := by decide +kernel
theorem s8_30 : upto (fun i => go (fld 160 B93.L8 i)) 102 1414 = true := by decide +kernel
theorem s8_31 : upto (fun i => go (fld 160 B93.L8 i)) 87 1516 = true := by decide +kernel
theorem r8 : runT 160 B93.front (six (skipG go B93.L8 1603 B93.T8 B93.P8)) B93.t8 41 = true := by decide +kernel
theorem s9_1 : upto (fun i => go (fld 160 B93.L9 i)) 2 0 = true := by decide +kernel
theorem s9_2 : upto (fun i => go (fld 160 B93.L9 i)) 1 2 = true := by decide +kernel
theorem s9_3 : upto (fun i => go (fld 160 B93.L9 i)) 32 3 = true := by decide +kernel
theorem up8 : Part 160 B93.front (Fine six go) 0 42 := Part.split up7 (((((((((((((((((((((((((((((((Goes.nil.step s8_1).step s8_2).step s8_3).step s8_4).step s8_5).step s8_6).step s8_7).step s8_8).step s8_9).step s8_10).step s8_11).step s8_12).step s8_13).step s8_14).step s8_15).step s8_16).step s8_17).step s8_18).step s8_19).step s8_20).step s8_21).step s8_22).step s8_23).step s8_24).step s8_25).step s8_26).step s8_27).step s8_28).step s8_29).step s8_30).step s8_31) r8 (by decide +kernel)
end Karp.K10
end LeapsInBounds.Proofs.Zarankiewicz16
