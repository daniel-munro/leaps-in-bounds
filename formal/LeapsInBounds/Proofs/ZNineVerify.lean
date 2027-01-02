import LeapsInBounds.Proofs.ZNineCheck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Nine
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 150000000
set_option maxRecDepth 100000

theorem check0 : test (1,0,3,4,2) = true := by decide +kernel
theorem check1 : test (1,0,4,2,3) = true := by decide +kernel
theorem check2 : test (1,2,0,4,3) = true := by decide +kernel
theorem check3 : test (1,2,3,4,0) = true := by decide +kernel
theorem check4 : test (1,2,4,0,3) = true := by decide +kernel
theorem check5 : test (1,3,0,4,2) = true := by decide +kernel
theorem check6 : test (1,3,4,0,2) = true := by decide +kernel
theorem check7 : test (1,3,4,2,0) = true := by decide +kernel
theorem check8 : test (1,4,0,2,3) = true := by decide +kernel
theorem check9 : test (1,4,3,0,2) = true := by decide +kernel
theorem check10 : test (1,4,3,2,0) = true := by decide +kernel

theorem all_checks : (optionsAt 1).all test := by
  change [(1,0,3,4,2),(1,0,4,2,3),(1,2,0,4,3),(1,2,3,4,0),(1,2,4,0,3),(1,3,0,4,2),(1,3,4,0,2),(1,3,4,2,0),(1,4,0,2,3),(1,4,3,0,2),(1,4,3,2,0)].all test = true
  simp only [List.all_cons,List.all_nil,check0,check1,check2,check3,check4,check5,check6,check7,check8,check9,check10,Bool.and_self]

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Nine
