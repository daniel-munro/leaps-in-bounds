import LeapsInBounds.Proofs.Zarankiewicz16.RunsA0
import LeapsInBounds.Proofs.Zarankiewicz16.SixFacts
import LeapsInBounds.Proofs.Zarankiewicz16.Six93

namespace LeapsInBounds.Proofs.Zarankiewicz16
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K10
theorem r0 : runT 160 B93.front (six go) B93.t0 0 = true := by decide +kernel
theorem r1 : runT 160 B93.front (six go) B93.t1 11 = true := by decide +kernel
theorem s2_1 : upto (fun i => go (fld 160 B93.L2 i)) 113 0 = true := by decide +kernel
theorem s2_2 : upto (fun i => go (fld 160 B93.L2 i)) 138 113 = true := by decide +kernel
theorem s2_3 : upto (fun i => go (fld 160 B93.L2 i)) 1 251 = true := by decide +kernel
theorem r2 : runT 160 B93.front (six (skipG go B93.L2 252 B93.T2 B93.P2)) B93.t2 25 = true := by decide +kernel
theorem r3 : runT 160 B93.front (six go) B93.t3 26 = true := by decide +kernel
theorem s4_1 : upto (fun i => go (fld 160 B93.L4 i)) 2 0 = true := by decide +kernel
theorem s4_2 : upto (fun i => go (fld 160 B93.L4 i)) 16 2 = true := by decide +kernel
theorem s4_3 : upto (fun i => go (fld 160 B93.L4 i)) 16 18 = true := by decide +kernel
theorem s4_4 : upto (fun i => go (fld 160 B93.L4 i)) 5 34 = true := by decide +kernel
theorem s4_5 : upto (fun i => go (fld 160 B93.L4 i)) 25 39 = true := by decide +kernel
theorem s4_6 : upto (fun i => go (fld 160 B93.L4 i)) 31 64 = true := by decide +kernel
theorem s4_7 : upto (fun i => go (fld 160 B93.L4 i)) 23 95 = true := by decide +kernel
theorem s4_8 : upto (fun i => go (fld 160 B93.L4 i)) 37 118 = true := by decide +kernel
theorem s4_9 : upto (fun i => go (fld 160 B93.L4 i)) 33 155 = true := by decide +kernel
theorem s4_10 : upto (fun i => go (fld 160 B93.L4 i)) 14 188 = true := by decide +kernel
theorem s4_11 : upto (fun i => go (fld 160 B93.L4 i)) 25 202 = true := by decide +kernel
theorem s4_12 : upto (fun i => go (fld 160 B93.L4 i)) 36 227 = true := by decide +kernel
theorem s4_13 : upto (fun i => go (fld 160 B93.L4 i)) 15 263 = true := by decide +kernel
theorem up0 : Part 160 B93.front (Fine six go) 0 11 := Part.step Part.nil r0 (by decide +kernel)
theorem up1 : Part 160 B93.front (Fine six go) 0 25 := Part.step up0 r1 (by decide +kernel)
theorem up2 : Part 160 B93.front (Fine six go) 0 26 := Part.split up1 (((Goes.nil.step s2_1).step s2_2).step s2_3) r2 (by decide +kernel)
theorem up3 : Part 160 B93.front (Fine six go) 0 36 := Part.step up2 r3 (by decide +kernel)
end Karp.K10
end LeapsInBounds.Proofs.Zarankiewicz16
