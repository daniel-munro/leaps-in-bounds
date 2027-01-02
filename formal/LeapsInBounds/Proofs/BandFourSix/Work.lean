module
public import LeapsInBounds.Proofs.BandFourSix.Core

@[expose] public section
namespace LeapsInBounds.Proofs.BandFourSix
open LeapsInBounds.Folding MapFoldingEnumeration Strip64Packed Strip64Intervals BandMasks64
open LeapsInBounds.Proofs.BandThreeSeven
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

/-- The first twelve squares form the top three rows of the 6 by 4 grid. -/
def tail := schedule (rules 6 4) 12 12
def packed := tail.map (·.map packRule)
def value (x : ℕ) := core packed 12 x 4722366482869645213696

/-- A job encodes one rank list at depth thirteen in its high bits.
The low bit records whether the orbit has a second representative. -/
def work (j : ℕ) := (j%2+1) * core (packed.drop 1) 13 (j/2) 302231454903657293676544
def tasks (j : ℕ) :=
  (frontier (packed.take 1) 12 (j/2) 4722366482869645213696).map fun x => 2*x+j%2
def weight (j : ℕ) := (j%2+1)*value (j/2)
def block (L : List ℕ) := (L.map work).sum
end LeapsInBounds.Proofs.BandFourSix
