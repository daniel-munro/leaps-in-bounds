module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block011 : List ℕ :=
  [7157387965600, 8256631157920, 5787595384480, 6960121455520, 7165977895840, 8265221088160, 6006588384160, 6079065957280,
   7178309149600, 4988158944160]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block011_count : totals block011 = 196 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
