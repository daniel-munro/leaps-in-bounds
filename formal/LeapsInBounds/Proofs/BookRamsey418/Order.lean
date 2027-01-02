module

public import LeapsInBounds.Proofs.BookRamsey418.Words

@[expose] public section

/-!
# Canonical labelling under swaps of the two branches
-/

namespace LeapsInBounds.Proofs.BookRamsey418

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 43
variable {A : V → V → ℤ}


/-- The first 128 maps permute the branches and their children.
    The last exchanges the two vertices outside the tree. -/
def perm (k : ℕ) (i : I) : I :=
  let a := i.val
  let h := (k/64)%2
  let child := if a < 4 then k%8 else (k/8)%8
  let leaf := if a < 10 then k%8 else (k/8)%8
  let c := if (a-6)%4 < 2 then leaf%2 else (leaf/2)%2
  if k=128 then (if i=14 then 15 else if i=15 then 14 else i)
  else if a < 2 then Fin.ofNat 16 (a ^^^ h)
  else if a < 6 then Fin.ofNat 16 (2+((a-2) ^^^ (2*h+child/4)))
  else if a < 14 then Fin.ofNat 16 (6+((a-6) ^^^ (4*h+2*(leaf/4)+c)))
  else i

def turn (G : Pattern) (k : ℕ) : Pattern := fun i j => G (perm k i) (perm k j)

set_option maxHeartbeats 1000000 in
theorem perm_ok : ∀ k : Fin 129,
    (∀ i j, perm k i = perm k j → i = j) ∧
    (∀ i : I, 0 < i.val → i.val < 14 → fixed (perm k (parent i)) (perm k i)) := by
  decide +kernel

def ranked (G : Pattern) := cross G * 2^17 + extra G

def First (G : Pattern) : Prop :=
  (∀ k : Fin 128, cross (turn G k) ≤ cross G) ∧ extra (turn G 128) ≤ extra G

theorem cross_turn (G : Pattern) : cross (turn G 128) = cross G := by
  have p : ∀ i : Fin 16, perm 128 (left i) = left i ∧ perm 128 (right i) = right i := by
    decide +kernel
  suffices ∀ n ≤ 16, word (fun i => turn G 128 (left i) (right i)) n =
      word (fun i => G (left i) (right i)) n from this 16 le_rfl
  intro n
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro hn
    have e := p ⟨n,by omega⟩
    change perm 128 (left n) = _ ∧ perm 128 (right n) = _ at e
    rw [word,word,ih (by omega)]
    simp only [turn,e.1,e.2]

theorem first_exists {o : V} (h : Avoiding 3 17 A) (hk : deg A o = 16) (cl : clear A o) :
    ∃ G, Fits A o G ∧ First G := by
  classical
  let S := (range (2^33)).filter (fun n => ∃ H, Fits A o H ∧ ranked H = n)
  have mem (H : Pattern) (e : Fits A o H) : ranked H ∈ S := by
    have a : extra H < 2^17 := word_lt _ _
    have b : cross H < 2^16 := word_lt _ _
    refine mem_filter.mpr ⟨mem_range.mpr ?_,H,e,rfl⟩
    unfold ranked; omega
  obtain ⟨H,fit⟩ := frame_exists h hk cl
  obtain ⟨r,u,top⟩ := exists_max_image S id ⟨ranked H,mem H fit⟩
  obtain ⟨G,⟨tr,f,L⟩,rfl⟩ := (mem_filter.mp u).2
  have s := sparse h hk cl L
  have b (k : ℕ) (hk' : k < 129) : ranked (turn G k) ≤ ranked G := by
    obtain ⟨one,tree⟩ := perm_ok ⟨k,hk'⟩
    refine top _ (mem _ ⟨?_,f ∘ perm k,L.map (fun _ _ => one _ _)⟩)
    exact fun i pi hi => tree_edge s tr (tree i pi hi)
  refine ⟨G,⟨tr,f,L⟩,?_,?_⟩
  · intro k
    have e := b k (by omega)
    have lo : extra G < 2^17 := word_lt _ _
    unfold ranked at e
    omega
  · have e := b 128 (by omega)
    unfold ranked at e
    rw [cross_turn] at e
    omega

end LeapsInBounds.Proofs.BookRamsey418
