module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour

def block001 : List ℕ :=
  [4888807296, 26077312896, 34667247216, 22571853696, 23106627456, 27670029696,
   5425670016, 13998823296, 26614175616, 35204109936, 22353680256, 18091218816,
   18625992576, 18107995776]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block001_count : totals block001 = 109 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFour
