import LeapsInBounds.Proofs.Geo.OneData

namespace C1584.StarTable.ClassOne
set_option maxHeartbeats 1000000000
set_option maxRecDepth 65536
set_option Elab.async false

theorem test0 : includesTies (data 0) 1968 e0 = true := by decide +kernel
theorem test2 : includesTies (data 2) 1968 e2 = true := by decide +kernel
theorem test4 : includesTies (data 4) 1680 e4 = true := by decide +kernel
theorem test6 : test (data 6) 912 (cap 6) = true := by decide +kernel

end C1584.StarTable.ClassOne
