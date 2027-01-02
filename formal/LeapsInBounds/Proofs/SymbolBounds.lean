module

public import LeapsInBounds.Proofs.SymbolPairs
public import LeapsInBounds.Proofs.Symbol8
public import LeapsInBounds.Proofs.Symbol9

namespace LeapsInBounds.Proofs.PairColumns
open LeapsInBounds.CoveringCode

/-- A quaternary code of length eight and covering radius four needs fourteen words. -/
public theorem lower_4_8_4 : LowerBound 4 8 4 14 :=
  lower (p := 3) (M := 13) rfl (by decide) (by decide) (by decide)
    first8_valid double8_valid first8_ready double8_ready

/-- A quaternary code of length nine and covering radius five needs eleven words. -/
public theorem lower_4_9_5 : LowerBound 4 9 5 11 :=
  lower (p := 2) (M := 10) rfl (by decide) (by decide) (by decide)
    first9_valid double9_valid first9_ready double9_ready

end LeapsInBounds.Proofs.PairColumns
