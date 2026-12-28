import LeapsInBounds.Proofs.Geo.Catalog
import LeapsInBounds.Proofs.Geo.Sound

/-! A 64-bit block per template. Byte j lists the private rows containing
the j-th template row. All eight bytes must be nonempty in the same block. -/
namespace C1584.StarTable
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

def pack64 (f : List Nat → Nat) : List (List Nat) → Nat
  | [] => 0
  | t :: ts => f t % 2^64 + 2^64 * pack64 f ts

theorem read64 {f : List Nat → Nat} {ts : List (List Nat)} {k j : Nat}
    {t : List Nat} (ht : ts[k]? = some t) (hj : j < 64) :
    (pack64 f ts).testBit (64*k+j) = (f t).testBit j := by
  induction ts generalizing k with
  | nil => simp at ht
  | cons a ts ih =>
    rw [pack64]
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at ht
      subst a
      have h := Nat.testBit_mod_two_pow (f t % 2^64 + 2^64 * pack64 f ts) 64 j
      rw [Nat.add_mul_mod_self_left,Nat.mod_mod,Nat.testBit_mod_two_pow,decide_eq_true hj,
        Bool.true_and,Bool.true_and] at h
      simpa using h.symm
    | succ k =>
      rw [show 64*(k+1)+j = (64*k+j) + 64 by omega,Nat.testBit_add,
        Nat.add_mul_div_left _ _ (by decide : 0 < 2^64),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)),Nat.zero_add]
      exact ih ht

def columnFree (q : Nat) (t : List Nat) : Nat :=
  (List.range 8).foldr (fun j m => if (t[j]?.getD 0).testBit q then m else
    m ||| (255 <<< (8*j))) 0

def anyByte (x : Nat) := unionBits (List.range 8) fun i => x >>> i

lemma andBit {α : Type} (L : List α) (m : Nat) (f : α → Nat) (n : Nat) :
    (L.foldr (fun j v => v &&& f j) m).testBit n = true ↔
      m.testBit n = true ∧ ∀ j ∈ L, (f j).testBit n = true := by
  induction L with
  | nil => simp
  | cons j js ih =>
    simp only [List.foldr_cons,Nat.testBit_and,Bool.and_eq_true,ih,List.forall_mem_cons]
    tauto

lemma index64 {n : Nat} {ts : List (List Nat)}
    (h : (pack64 (fun _ => 1) ts).testBit n = true) :
    ∃ k, k < ts.length ∧ n = 64*k := by
  induction ts generalizing n with
  | nil => simp [pack64] at h
  | cons t ts ih =>
    rw [pack64] at h
    by_cases hi : n < 64
    · have g := read64 (f := fun _ => 1) (ts := t::ts) (k := 0) (t := t) rfl hi
      rw [pack64,Nat.mul_zero,Nat.zero_add,h] at g
      exact ⟨0,by simp,by rw [show (1:Nat) = 2^0 from rfl,Nat.testBit_two_pow] at g; simpa [eq_comm] using g.symm⟩
    · rw [show n = (n-64) + 64 by omega,Nat.testBit_add,
        Nat.add_mul_div_left _ _ (by decide : 0 < 2^64),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)),Nat.zero_add] at h
      obtain ⟨k,hk,e⟩ := ih h
      exact ⟨k+1,by simpa using hk,by omega⟩

lemma free {q i j : Nat} {t : List Nat} (hi : i < 8) (_hj : j < 8)
    (h : (columnFree q t).testBit (8*j+i) = true) :
    (t[j]?.getD 0).testBit q ≠ true := by
  intro yes
  unfold columnFree at h
  generalize List.range 8 = l at h
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.foldr_cons] at h
    split at h
    · exact ih h
    next no =>
      have e := (Bool.or_eq_true_iff.mp ((Nat.testBit_or ..).symm.trans h)).resolve_left ih
      rw [show (255:Nat) = 2^8-1 from rfl,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
        Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at e
      exact no ((show a = j by omega).symm ▸ yes)

end C1584.StarTable
