module
public import LeapsInBounds.Proofs.Strip64Packed

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
open LeapsInBounds.Folding MapFoldingEnumeration Strip64Packed
set_option maxHeartbeats 2000000


/- Each rank occupies six bits. The high bit of each digit is clear.
   Inserting at gap r increases precisely those ranks that are at least r.
   Add 32-r to every digit, extract all the high bits and add the selected
   units to the original encoding. The fallback covers arbitrary inputs. -/

def ones : ℕ → ℕ
  | 0 => 0
  | d+1 => 1+64*ones d

def flags (d x : ℕ) : ℕ := (x/32) &&& ones d

private theorem flag_step (d x : ℕ) :
    flags (d+1) x = x%64/32 + 64*flags d (x/64) := by
  have split (a b : ℕ) :
      (a &&& b) = ((a%64) &&& (b%64)) + 64*((a/64) &&& (b/64)) := by
    have e := Nat.mod_add_div (a &&& b) (2^6)
    rw [Nat.and_mod_two_pow,Nat.and_div_two_pow] at e
    exact e.symm
  unfold flags
  rw [ones,split]
  have a : (1+64*ones d)%64=1 := by omega
  have b : (1+64*ones d)/64=ones d := by omega
  have c : x/32/64 = x/64/32 := by omega
  rw [a,b,c,Nat.and_one_is_mod, show (x/32%64)%2=x%64/32 by omega]

theorem parallel_spec (d enc r : ℕ) (hr : r ≤ 32) (he : enc < 64^d)
    (hx : flags d enc = 0) :
    enc + flags d (enc+(32-r)*ones d) = raisePacked d enc r := by
  induction d generalizing enc with
  | zero =>
    have := show enc=0 by simp at he;omega
    simp [this, flags, ones, raisePacked]
  | succ d ih =>
    rw [flag_step] at hx
    have a : enc%64 < 32 := by omega
    have b := ih (enc/64) (by
      rw [pow_succ] at he
      omega) (by omega)
    have eq : enc+(32-r)*ones (d+1) = enc%64 + (32-r) +
        64*(enc/64+(32-r)*ones d) := by
      rw [ones,Nat.mul_add,Nat.mul_one,Nat.mul_add 64,Nat.mul_left_comm (32-r) 64]
      omega
    have w : enc%64+(32-r) < 64 := by omega
    rw [eq,flag_step,raisePacked]
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt w,Nat.add_mul_div_left _ _ (by decide : 0 < 64),
      Nat.div_eq_of_lt w,zero_add]
    unfold raiseRank
    split <;> omega

def parallel (d enc r : ℕ) : ℕ :=
  if r ≤ 32 ∧ enc < 64^d ∧ flags d enc = 0 then
    enc + flags d (enc+(32-r)*ones d)
  else raisePacked d enc r

theorem parallel_eq (d enc r : ℕ) : parallel d enc r = raisePacked d enc r := by
  unfold parallel
  split
  · exact parallel_spec _ _ _ (by tauto) (by tauto) (by tauto)
  · rfl


end LeapsInBounds.Proofs.BandThreeSeven
