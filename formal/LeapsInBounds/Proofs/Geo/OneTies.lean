import LeapsInBounds.Proofs.Geo.OneStrict

namespace C1584.StarTable.ClassOne
set_option maxHeartbeats 1000000000
set_option maxRecDepth 65536
set_option Elab.async false

theorem cover0 : rejectsTies (data 0) 1968 e0 [(10,5),(9,10),(3,9),(4,9),(4,10),(3,10)] = true := by decide +kernel
theorem cover2 : rejectsTies (data 2) 1968 e2 [(10,5),(10,8),(9,3),(2,4)] = true := by decide +kernel
theorem cover4 : rejectsTies (data 4) 1680 e4 [(7,4),(6,5),(9,6),(0,7),(1,7),(10,6)] = true := by decide +kernel
theorem cover10 : rejectsTies (data 10) 1584 e10 [(0,1),(1,10),(4,1),(5,1),(4,0),(5,0)] = true := by decide +kernel

end C1584.StarTable.ClassOne
