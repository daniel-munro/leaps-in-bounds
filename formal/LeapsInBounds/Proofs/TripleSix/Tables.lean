module
public meta import LeapsInBounds.Proofs.TripleSix.MakeMask
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
set_option maxHeartbeats 0
set_option maxRecDepth 120000

/-- Each bit names one of the 512 possible supports of a column. -/
def allWords : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def wt (x : ℕ) : ℕ := maskTable% 0 x
def cap (x : ℕ) : ℕ := maskTable% 1 x
def touch (x : ℕ) : ℕ := maskTable% 2 x
def twice (x : ℕ) : ℕ := maskTable% 3 x
def required (x : ℕ) : ℕ := maskTable% 4 x
def symOK (x : ℕ) : ℕ := maskTable% 5 x
def later (x : ℕ) : ℕ := maskTable% 6 x

end LeapsInBounds.Proofs.TripleSix
