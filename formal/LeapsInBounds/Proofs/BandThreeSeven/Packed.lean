module
public import LeapsInBounds.Proofs.BandMasks64
@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
open Folding MapFoldingEnumeration Strip64Packed Strip64Intervals BandMasks64
def tab := (schedule (rules 7 3) 1 20).map (·.map packRule)
def front := tab.take 8
def back := tab.drop 8
def totals (xs : List ℕ) := (xs.map fun x => maskedCount back 9 x 18014398509481984).sum

end LeapsInBounds.Proofs.BandThreeSeven
