import LeapsInBounds.Proofs.ZCutFace

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

open Missing
namespace Cut
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}

variable {p : I → F} {R : F}


theorem lift_bound {n t k : ℕ} (s : n ≤ 18)
    (h : ∀ (N : Large) (A B : F), A.card=n → B.card=n →
      ClearRect N t t A B → mass N A B ≤ k) : UpperBound n t k := by
  intro M free
  let f : Fin n ↪ I := ⟨fun i => i.castLE s,fun i j e => Fin.ext (congrArg (fun a : I => a.val) e)⟩
  let N : Large := fun i j => if u : i.val<n then
    if v : j.val<n then M ⟨i.val,u⟩ ⟨j.val,v⟩ else false else false
  have matchN (i j : Fin n) : N (f i) (f j) = M i j := by
    unfold N
    rw [dite_eq_left (show (f i).val<n from i.isLt),dite_eq_left (show (f j).val<n from j.isLt)]
    rfl
  let A := univ.map f
  have a : A.card=n := by simp [A]
  have inv (X : F) (hx : X ⊆ A) : ∃ R : Finset (Fin n), R.map f = X := by
    refine ⟨X.preimage f (f.injective.injOn),?_⟩
    ext i
    constructor
    · intro hi
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
      exact mem_preimage.mp hx
    · intro hi
      obtain ⟨x,_,rfl⟩ := mem_map.mp (hx hi)
      exact mem_map.mpr ⟨x,mem_preimage.mpr hi,rfl⟩
  have z : ClearRect N t t A A := by
    intro X hx Y hy cx cy ok
    obtain ⟨R,rfl⟩ := inv X hx
    obtain ⟨T,rfl⟩ := inv Y hy
    rw [card_map] at cx cy
    apply free
    refine ⟨R,T,cx,cy,?_⟩
    intro i hi j hj
    rw [← matchN]
    exact ok _ (mem_map.mpr ⟨i,hi,rfl⟩) _ (mem_map.mpr ⟨j,hj,rfl⟩)
  have q := h N A A a a z
  have r : mass N A A = (ones M:ℤ) := by
    rw [count_mass]
    unfold A mass
    simp only [sum_map,matchN]
  rw [r] at q
  omega

end Cut

end LeapsInBounds.Proofs.EdgeNeighborhood
