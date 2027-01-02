import LeapsInBounds.Proofs.Zarankiewicz16.RunsB4

namespace LeapsInBounds.Proofs.Zarankiewicz16
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K10
theorem s9_4 : upto (fun i => go (fld 160 B93.L9 i)) 5 35 = true := by decide +kernel
theorem r9 : runT 160 B93.front (six (skipG go B93.L9 40 B93.T9 B93.P9)) B93.t9 42 = true := by decide +kernel
theorem r10 : runT 160 B93.front (six go) B93.t10 43 = true := by decide +kernel
theorem r11 : runT 160 B93.front (six go) B93.t11 44 = true := by decide +kernel
theorem s12_1 : upto (fun i => go (fld 160 B93.L12 i)) 1 0 = true := by decide +kernel
theorem s12_2 : upto (fun i => go (fld 160 B93.L12 i)) 28 1 = true := by decide +kernel
theorem s12_3 : upto (fun i => go (fld 160 B93.L12 i)) 2 29 = true := by decide +kernel
theorem s12_4 : upto (fun i => go (fld 160 B93.L12 i)) 3 31 = true := by decide +kernel
theorem s12_5 : upto (fun i => go (fld 160 B93.L12 i)) 1 34 = true := by decide +kernel
theorem s12_6 : upto (fun i => go (fld 160 B93.L12 i)) 16 35 = true := by decide +kernel
theorem s12_7 : upto (fun i => go (fld 160 B93.L12 i)) 1 51 = true := by decide +kernel
theorem s12_8 : upto (fun i => go (fld 160 B93.L12 i)) 1 52 = true := by decide +kernel
theorem s12_9 : upto (fun i => go (fld 160 B93.L12 i)) 1 53 = true := by decide +kernel
theorem s12_10 : upto (fun i => go (fld 160 B93.L12 i)) 6 54 = true := by decide +kernel
theorem r12 : runT 160 B93.front (six (skipG go B93.L12 60 B93.T12 B93.P12)) B93.t12 47 = true := by decide +kernel
theorem r13 : runT 160 B93.front (six go) B93.t13 48 = true := by decide +kernel
theorem s14_1 : upto (fun i => go (fld 160 B93.L14 i)) 20 0 = true := by decide +kernel
theorem s14_2 : upto (fun i => go (fld 160 B93.L14 i)) 36 20 = true := by decide +kernel
theorem s14_3 : upto (fun i => go (fld 160 B93.L14 i)) 36 56 = true := by decide +kernel
theorem s14_4 : upto (fun i => go (fld 160 B93.L14 i)) 85 92 = true := by decide +kernel
theorem up9 : Part 160 B93.front (Fine six go) 0 43 := Part.split up8 ((((Goes.nil.step s9_1).step s9_2).step s9_3).step s9_4) r9 (by decide +kernel)
theorem up10 : Part 160 B93.front (Fine six go) 0 44 := Part.step up9 r10 (by decide +kernel)
theorem up11 : Part 160 B93.front (Fine six go) 0 47 := Part.step up10 r11 (by decide +kernel)
theorem up12 : Part 160 B93.front (Fine six go) 0 48 := Part.split up11 ((((((((((Goes.nil.step s12_1).step s12_2).step s12_3).step s12_4).step s12_5).step s12_6).step s12_7).step s12_8).step s12_9).step s12_10) r12 (by decide +kernel)
theorem up13 : Part 160 B93.front (Fine six go) 0 51 := Part.step up12 r13 (by decide +kernel)
end Karp.K10
end LeapsInBounds.Proofs.Zarankiewicz16
