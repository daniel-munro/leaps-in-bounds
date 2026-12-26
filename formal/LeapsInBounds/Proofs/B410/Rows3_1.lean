import LeapsInBounds.Proofs.B410.Rows3_0

namespace LeapsInBounds.Proofs.B410.Trace

open Balance

theorem deny3 : Denied 5 0x8677888a6788 := by
  refine profileDenied (r:=order3) trim3
    (joinRows ?_ (joinRows win3_0 (joinRows ?_ (joinRows (joinRows (joinRows ?_ (joinRows ?_ ?_)) ?_) ?_))))
  all_goals decide +kernel
