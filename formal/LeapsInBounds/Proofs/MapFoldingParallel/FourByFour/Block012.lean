module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block012 : List ℕ :=
  [9317199717280, 2862150136960, 3961661760640, 10489725789040, 1251319630240, 8874600249760, 11073623505040, 9419774764960,
   1324334066080, 2423845689760, 8947614685600, 11146637940880, 8255838624160]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block012_count : totals block012 = 168 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
