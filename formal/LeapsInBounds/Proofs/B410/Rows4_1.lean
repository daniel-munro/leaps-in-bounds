import LeapsInBounds.Proofs.B410.Rows4_0

namespace LeapsInBounds.Proofs.B410.Trace

open Balance

theorem deny4 : Denied 5 0x8677888a7788 := by
  refine profileDenied (r:=order4) trim4
    (joinRows win4_0 (joinRows (joinRows (joinRows ?_ (joinRows ?_ (joinRows ?_ (joinRows ?_ ?_)))) ?_) ?_))
  all_goals decide +kernel
