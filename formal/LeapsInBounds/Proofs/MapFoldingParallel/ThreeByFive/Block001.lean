module

public import LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive

def block001 : List ℕ :=
  [78189582480, 142614091920, 211065133200, 279767832720, 99378088080, 167829129360,
   236531828880, 107968022400, 176419063680, 245121763200, 95872628880]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block001_count : totals block001 = 288 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.ThreeByFive
