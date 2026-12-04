module

public import LeapsInBounds.Proofs.MapFoldingParallel.FourByFour.Tables

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.FourByFour

def block077 : List ℕ :=
  [5714581538320, 6951532114960, 7157388555280, 8256631747600, 5787595974160, 6960122045200, 7165978485520, 8265221677840,
   6006588973840, 6079066546960, 7178309739280]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block077_count : totals block077 = 197 := by rfl

end LeapsInBounds.Proofs.MapFoldingParallel.FourByFour
