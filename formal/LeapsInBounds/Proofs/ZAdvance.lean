import LeapsInBounds.Proofs.ZForbidden
import LeapsInBounds.Proofs.ZRename

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

open Missing
namespace Thirteen
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}
variable {p : I → F} {R : F}
variable {φ : ℕ → I} {L J : List ℕ}
variable {models : List (List ℕ)} {k : ℕ}

def stepOK (L : List ℕ) (k : ℕ) (models : List (List ℕ)) (U V : List ℕ) : Bool :=
  let f := collectBits (excludesPoint L) U
  let good := collectBits (offers L models) V
  let needed := 32768 * level 13 k
  narrow L && ((f ||| good) &&& needed == needed)

def MoveTo (L : List ℕ) (k : ℕ) (models : List (List ℕ)) : Prop :=
  ∀ {p : I → F} {D P C : F} {φ : ℕ → I} {x : I},
   Panel p D P → C ⊆ D → Matches P φ → Tracks p C φ L →
   x ∈ D → x ∉ C → (p x).card = k → Realized p (insert x C) P models

theorem advance (U V : List ℕ) (t : stepOK L k models U V = true) :
    MoveTo L k models := by
  intro p D P C φ x g d h r hx out len
  obtain ⟨sz,eq⟩ := Bool.and_eq_true_iff.mp t
  have full : (collectBits (excludesPoint L) U ||| collectBits (offers L models) V) &&&
      (32768 * level 13 k) = (32768 * level 13 k) := eq_of_beq eq
  obtain ⟨z,hz,e⟩ := h.find (g.sub x hx)
  have hit := (board_size h g.width z).symm.trans ((congrArg Finset.card e).trans len)
  have q := congrArg (fun v : ℕ => v.testBit (16*z+15)) full
  rw [Nat.testBit_and,level_bit hz hit,Bool.and_true,Nat.testBit_or,Bool.or_eq_true] at q
  rcases q with bad|good
  · obtain ⟨a,f⟩ := one_bit bad
    exact (excludes_false g d h r sz hx out hz e.symm a f).elim
  · obtain ⟨code,f⟩ := one_bit good
    exact offers_ok h (r.add out e.symm) f

/- Fixed-length words in low-digit-first base 64. The elaborator only
    supplies candidates. Each is checked for its actual action on sets. -/
open Lean in
elab "orbit% " width:num count:num s:str : term => do
  let digit (c : Char) : Option Nat :=
    if c.isUpper then some (c.toNat - 65) else if c.isLower then some (c.toNat - 71)
    else if c.isDigit then some (c.toNat + 4) else if c = '-' then some 62
    else if c = '_' then some 63 else none
  let data := s.getString.foldr (fun c n => (digit c).elim n (n * 64 + ·)) 0
  let k := width.getNat
  return toExpr ((List.range count.getNat).map fun i => (data >>> (k * i)) % 2^k)

end Thirteen

end LeapsInBounds.Proofs.EdgeNeighborhood
