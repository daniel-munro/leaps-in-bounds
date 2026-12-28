import LeapsInBounds.Proofs.Geo.OneDemand

namespace C1584.StarTable.ClassOne
set_option maxHeartbeats 1000000000
set_option maxRecDepth 65536
set_option Elab.async false

theorem test10 : includesTies (data 10) 1584 e10 = true := by decide +kernel
theorem test11 : test (data 11) 2352 (cap 11) = true := by decide +kernel
theorem test12 : test (data 12) 1584 (cap 12) = true := by decide +kernel

end C1584.StarTable.ClassOne
