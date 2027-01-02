module
public import LeapsInBounds.Proofs.QuinarySeven.Packing
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.QuinarySeven
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

/-!
A surjection from six rows to five symbols has one repeated pair.
If the earlier row is i and the later one is j, we store 6*j+i.
The canonical column deletes j, then assigns it the symbol of i.
-/
def labels : List ℕ := [6,12,13,18,19,20,24,25,26,27,30,31,32,33,34]

def valAt (q r : ℕ) : ℕ :=
  if r = q/6 then q%6 else if r < q/6 then r else r-1

def atRow (p q s t r : ℕ) :=
  valAt p r + 5*valAt q r + 25*valAt s r + 125*valAt t r

def array (p q s t : ℕ) := [atRow p q s t 0, atRow p q s t 1, atRow p q s t 2,
                            atRow p q s t 3, atRow p q s t 4, atRow p q s t 5]

def checkedFirst (p : ℕ) : Bool :=
  labels.all fun q => labels.all fun s => labels.all fun t =>
    !packed 6 (uncovered (array p q s t))

theorem baseCheck : checkedFirst 6 = true := by decide +kernel

end LeapsInBounds.Proofs.QuinarySeven
