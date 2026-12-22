module
public import LeapsInBounds.Proofs.C1794.Normalize
public import LeapsInBounds.Proofs.C1794.TerminalSpec

@[expose] public section
namespace C1794
open Finset Terminal
structure Layout (A B : Traces) : Prop where
  frame : Frame A
  weight : ∀ i, (B i).card = 4
  freq : ∀ r, (fibre B r).card = 8
  across : ∀ i j, A i ≠ A j → 2 ≤ (B i ∩ B j).card ∧ (B i ∩ B j).card ≤ 3
  within : ∀ i j, i ≠ j → A i = A j →
    (B i ∩ B j).card = 1 ∨ (B i = tail4 ∧ B j = tail4 ∧
      ∀ k, A k ≠ A i → (B k ∩ tail4).card = 2)
  cover : ∀ i j k, A i ≠ A j → A i ≠ A k → A j ≠ A k →
    (A i ∩ A j ∩ A k).Nonempty ∨ (B i ∩ B j ∩ B k).Nonempty

theorem split_twins {S : Matrix} (h : Link S) (many : 11 ≤ (singles S).card)
    {x y : Point} (xy : x ≠ y) (tw : S x = S y)
    (nf : ∀ i j, multL S i j ≠ 5) : ∃ A B, Layout A B := by
  obtain ⟨e,he⟩ := indexSet (univ \ {x,y}) (show (univ \ ({x,y} : Finset Point)).card = 14 by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair xy])
  obtain ⟨a,ha⟩ := indexSet (S x) (h.weight x)
  obtain ⟨b,hb,norm⟩ := normalized h many xy tw he
  let A := part S e a
  let B := part S e b
  have F : Frame A := h.frame xy tw he ha
  have eq (i j : Ordinary) : multL S (e i) (e j) = (A i ∩ A j).card + (B i ∩ B j).card :=
    parts_count ha hb i j
  have one (i j : Ordinary) (ne : A i ≠ A j) : (A i ∩ A j).card = 1 := by
    rw [F.meet_formula,ite_eq_right (Ne.symm ne)]
  have diff (i j : Ordinary) (ne : A i ≠ A j) : S (e i) ≠ S (e j) := by
    intro u
    apply ne
    simp only [A,part,u]
  refine ⟨A,B,F,h.back_weight xy tw he hb,h.back_freq xy tw he hb,?_,?_,?_⟩
  · intro i j ne
    have small := h.cap (diff i j ne)
    have low := h.pair_eq (e i) (e j)
    have no := nf (e i) (e j)
    have m := eq i j
    rw [one i j ne] at m
    omega
  · intro i j ij same
    by_cases t : S (e i) = S (e j)
    · refine Or.inr ⟨norm i j ij t,norm j i ij.symm t.symm,?_⟩
      intro k ne
      have m := eq i k
      rw [one i k (Ne.symm ne),show B i = tail4 from norm i j ij t,inter_comm tail4] at m
      have ik : i ≠ k := fun u => ne (congrArg A u.symm)
      have jk : j ≠ k := fun u => ne ((congrArg A u.symm).trans same.symm)
      have := h.twin_meets (e.injective.ne ij) t (e.injective.ne ik) (e.injective.ne jk)
      omega
    left
    have m := eq i j
    rw [same,inter_self,F.wt] at m
    have n := card_union_add_card_inter (B i) (B j)
    have w : ∀ k, (B k).card = 4 := h.back_weight xy tw he hb
    rw [w,w] at n
    have le : (B i ∪ B j).card ≤ 7 := card_le_univ _
    have := h.cap t
    have := nf (e i) (e j)
    omega
  · intro i j k ij ik jk
    obtain ⟨r,ri,rj,rk⟩ := h.triple (e i) (e j) (e k) (e.injective.ne (mt (congrArg A) ij))
      (e.injective.ne (mt (congrArg A) ik)) (e.injective.ne (mt (congrArg A) jk))
    by_cases m : r ∈ S x
    · rw [← ha] at m
      obtain ⟨r,_,rfl⟩ := mem_map.mp m
      exact .inl ⟨r,by simp [A,part,ri,rj,rk]⟩
    have n : r ∈ univ.map b := by rw [hb]; simp [m]
    obtain ⟨r,_,rfl⟩ := mem_map.mp n
    exact .inr ⟨r,by simp [B,part,ri,rj,rk]⟩

end C1794
