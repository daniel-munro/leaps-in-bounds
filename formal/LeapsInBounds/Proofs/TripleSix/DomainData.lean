module
public import LeapsInBounds.Proofs.TripleSix.Marks
public meta import LeapsInBounds.Proofs.TripleSix.MakeDomains

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
set_option maxHeartbeats 0
set_option maxRecDepth 120000


/-- The entry for a block records which possible local extensions use it. -/
def atom (x : ℕ) : ℕ := indices% x
def domainSize (x : ℕ) : ℕ := numChoices% x
def supportTable (k x : ℕ) : ℕ := incidences% k x

def incidence (k t : ℕ) :=
  let idx := atom t
  if idx == 0 then 0 else supportTable k (idx-1)

def allChoices (k : ℕ) := (1 <<< domainSize k) - 1

end LeapsInBounds.Proofs.TripleSix
