import LeapsInBounds.Proofs.ZRecCheck

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz Missing Thirteen
namespace Record
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}

variable {p : I → F} {R : F} {φ : ℕ → I} {L J : List ℕ}

variable {u : Rules}
open Cut

theorem labels (a : A.card=u.width) (k : u.width ≤ 13) :
    ∃ (P : F) (φ : ℕ → I), P.card=13 ∧ Matches P φ ∧ board φ u.full = A := by
  obtain ⟨B,e,b⟩ := exists_subset_card_eq
    (show 13-u.width ≤ ((univ : F) \ A).card by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,a]
      omega)
  let f := A.equivFinOfCardEq a
  let g := B.equivFinOfCardEq b
  let φ : ℕ → I := fun i => if h : i < u.width then (f.symm ⟨i,h⟩).val
    else if t : i-u.width < 13-u.width then (g.symm ⟨i-u.width,t⟩).val else 0
  have d : Disjoint A B := disjoint_left.mpr fun _ i j => (mem_sdiff.mp (e j)).2 i
  have h : (range u.width).image φ = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      simp only [φ,dite_eq_left (mem_range.mp hi)]
      exact (f.symm _).property
    · intro hx
      let j := f ⟨x,hx⟩
      exact mem_image.mpr ⟨j.val,mem_range.mpr j.isLt,by simp [φ,j]⟩
  have q : cells u.full = range u.width := by
    ext i
    simp only [Rules.full,cells,mark_iff,mem_range,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    omega
  refine ⟨A ∪ B,φ,by rw [card_union_of_disjoint d,a,b];omega,?_,by rw [board,q,h]⟩
  unfold Matches
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have l := mem_range.mp hi
    by_cases v : i < u.width
    · apply mem_union_left
      rw [←h]
      exact mem_image_of_mem _ (mem_range.mpr v)
    · apply mem_union_right
      simp only [φ,dite_eq_right v,dite_eq_left (show i-u.width<13-u.width by omega)]
      exact (g.symm _).property
  · intro hx
    rcases mem_union.mp hx with hx|hx
    · rw [← h] at hx
      obtain ⟨i,hi,eq⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨i,mem_range.mpr ((mem_range.mp hi).trans_le k),eq⟩
    · let j := g ⟨x,hx⟩
      have hj := j.isLt
      refine mem_image.mpr ⟨j.val + u.width,mem_range.mpr (by omega),?_⟩
      simp only [φ,dite_eq_right (by omega : ¬ j.val+u.width < u.width)]
      have c : j.val + u.width - u.width < 13-u.width := by omega
      rw [dite_eq_left c]
      have t : (⟨j.val + u.width - u.width,c⟩ : Fin (13-u.width)) = j := Fin.ext (by simp)
      rw [t]
      simp [j]

theorem game_of_small (cl : ClearRect M (u.limit+1) 5 D B) (d : D.card=u.rows)
    (b : B.card=u.width) (v : 8 ≤ u.width) (cap : 0 < u.limit)
    (n : ∀ y, y ≤ u.width-8 →
      u.total < y+(u.rows-u.limit)*(u.width-4-y))
    (bad : (∑ i ∈ D, (vacant M B i).card) ≤ u.total) :
    Game u (vacant M B) D := by
  let p := vacant M B
  refine ⟨d,bad,?_,?_⟩
  · intro A h
    by_contra! z
    obtain ⟨X,sub,x⟩ := exists_subset_card_eq
      (show u.limit+1 ≤ (inside p D A).card by exact z)
    have := no_seed (P:=A) cl (sub.trans (in_sub _ _ _)) x
      (fun _ hi => (mem_filter.mp (sub hi)).2)
    omega
  · intro A h
    by_contra! z
    obtain ⟨X,sub,x⟩ := exists_subset_card_eq
      (show u.limit ≤ (inside p D A).card by unfold p;omega)
    have xd := sub.trans (in_sub _ _ _)
    let Y := X.biUnion p
    have s : Y ⊆ A := biUnion_subset.mpr (fun i hi => (mem_filter.mp (sub hi)).2)
    have size : Y.card ≤ ∑ i ∈ X, (p i).card := card_biUnion_le
    have out (j) (hj : j ∈ D \ X) : u.width - 4 - Y.card ≤ (p j).card := by
      obtain ⟨dj,nj⟩ := mem_sdiff.mp hj
      have u' := no_seed (P:=Y ∪ p j) cl (insert_subset dj xd)
        (by rw [card_insert_of_notMem nj,x]) (by
          intro i hi
          rcases mem_insert.mp hi with rfl|m
          · exact subset_union_right
          · exact Subset.trans (subset_biUnion_of_mem p m) subset_union_left)
      have := card_union_le Y (p j)
      omega
    have r := sum_le_sum out
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset xd,x,d] at r
    have j := n Y.card ((card_le_card s).trans h)
    have e := sum_sdiff xd (f:=fun i => (p i).card)
    change (∑ i ∈ D, (p i).card) ≤ u.total at bad
    omega

theorem play (t : Reject u []) (game : Game u p D) (s : ∀ i ∈ D, p i ⊆ B)
    (b : B.card=u.width) (k : u.width≤13) : False := by
  obtain ⟨P,φ,a,h,e⟩ := labels b k
  apply t (p:=p) (D:=D) (C:=∅) (P:=P) (φ:=φ)
  exact ⟨game,a,h,by intro f;simp,by rw [e];exact s,empty_subset _,fun _ _ _ => Nat.zero_le _⟩

theorem bound_of_tree (t : Reject u []) (cl : ClearRect M (u.limit+1) 5 D B)
    (d : D.card=u.rows) (b : B.card=u.width)
    (v : 8 ≤ u.width) (w : u.width ≤ 13) (cap : 0 < u.limit)
    (n : ∀ y, y ≤ u.width-8 →
      u.total < y+(u.rows-u.limit)*(u.width-4-y)) :
    (u.total:ℤ) + mass M D B < (u.rows:ℤ)*u.width := by
  have e := full_sum M D B
  rw [d,b] at e
  by_contra! l
  have g := game_of_small (u:=u) cl d b v cap n (by omega)
  exact play t g (fun _ _ => vac_sub _ _ _) b w

end Record

end LeapsInBounds.Proofs.EdgeNeighborhood
