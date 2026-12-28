module
public import LeapsInBounds.Proofs.BandMasks18
@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSix
open Folding MapFoldingEnumeration Strip18Packed Strip18Intervals BandMasks18
def tab := (schedule (rules 6 3) 1 17).map (·.map packRule)
def front := tab.take 8
def back := tab.drop 8
def totals (xs : List ℕ) := (xs.map fun x => maskedCount back 9 x 198359290368).sum

end LeapsInBounds.Proofs.BandThreeSix
