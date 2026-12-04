module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block027 : List ℕ :=
  [8068503573040, 7114970501680, 6981591634480, 7187448074800, 8286691267120, 1488330498880, 2587842122560, 4786865377840,
   8016662958640, 9115906150960, 11310634373680, 7324886897200, 8424130089520]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block027_count : totals block027 = 164 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
