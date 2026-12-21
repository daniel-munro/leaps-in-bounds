module

public import LeapsInBounds.Proofs.B315.Faces
public import LeapsInBounds.Proofs.B315.RateData

@[expose] public section

namespace LeapsInBounds.Proofs.B315
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 30000

namespace Sample

theorem checked0 : checkFace rates 0 = true := by decide +kernel
theorem checked1 : checkFace rates 1 = true := by decide +kernel
theorem checked2 : checkFace rates 2 = true := by decide +kernel
theorem checked3 : checkFace rates 3 = true := by decide +kernel
theorem checked4 : checkFace rates 4 = true := by decide +kernel
theorem checked5 : checkFace rates 5 = true := by decide +kernel
theorem checked6 : checkFace rates 6 = true := by decide +kernel
theorem checked7 : checkFace rates 7 = true := by decide +kernel
theorem checked8 : checkFace rates 8 = true := by decide +kernel
theorem checked9 : checkFace rates 9 = true := by decide +kernel
theorem face_checked : FacePass rates := by
  apply facePass
  intro i hi
  interval_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9

end Sample

namespace Sample

theorem pair_checked : PairPass rates := pairPass (by decide +kernel)

end Sample

end LeapsInBounds.Proofs.B315
