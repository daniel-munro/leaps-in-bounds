module
public import LeapsInBounds.Proofs.TripleSix.StarLemma
public meta import LeapsInBounds.Proofs.TripleSix.MakeGrids

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000


/-- Overlap counts for a pair of marked points. -/
def matrix (x : ℕ) := gridData% 0 x
def width (x : ℕ) := gridData% 1 x
def sizeBases (x : ℕ) := gridData% 2 x
def pattern (k x : ℕ) := baseData% k x
def tag (x : ℕ) := gridData% 4 x
def fingerprint (x : ℕ) := gridData% 5 x
def colors (x : ℕ) := gridData% 6 x
def sameColor (x : ℕ) := gridData% 7 x
def meetMask (x : ℕ) := gridData% 8 x

end LeapsInBounds.Proofs.TripleSix
