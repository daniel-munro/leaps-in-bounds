import LeapsInBounds.Proofs.ZThreePack

/- Adapted from the MIT-licensed Leaps in Bounds projection proofs
by Aze-Sh, including the eleven-point encoding and witness tables.
The new packing bound covers 24 and 25 blocks. -/
namespace LeapsInBounds.Proofs.ZarankiewiczProjection.Z.Tighter
open Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}

/- Each point of the marked five-set occurs in at most eight
   additional blocks of size at least four. -/
theorem eight (h : Pack X I B) {S T : Finset α}
    (hs : S.card=5) (ht : T.card=5) (hd : Disjoint S T)
    {x : α} (xs : x ∈ S) (hit : ∀ i ∈ I, x ∈ B i)
    (size : ∀ i ∈ I, 2 ≤ (B i ∩ T).card ∧
      4 ≤ (B i ∩ S).card + (B i ∩ T).card) : I.card ≤ 8 := by
  by_cases big : ∃ j ∈ I, 3 ≤ (B j ∩ T).card
  · obtain ⟨j,hj,cj⟩ := big
    have c := pairPack h hit T (disjoint_left.mp hd xs)
    rw [ht,← add_sum_erase _ _ hj] at c
    have z := sum_le_sum (s:=I.erase j) (f:=fun _ => 1)
      (g:=fun i => (B i ∩ T).card.choose 2) (by
        intro i hi
        have t := (size i (mem_erase.mp hi).2).1
        exact Nat.choose_pos t)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hj] at z
    have d : 3 ≤ (B j ∩ T).card.choose 2 :=
      Nat.choose_le_choose 2 cj
    norm_num [Nat.choose] at c
    omega
  push Not at big
  have two (y : α) (hy : y ∈ S.erase x) : load I B y ≤ 2 := by
    let J := I.filter (y ∈ B ·)
    have m := (mem_erase.mp hy).2
    have ny := (mem_erase.mp hy).1
    have dis : (J : Set ι).PairwiseDisjoint (fun i => B i ∩ T) := by
      intro i hi j hj ne
      apply disjoint_left.mpr
      intro w wi wj
      obtain ⟨ii,yi⟩ := mem_filter.mp (show i ∈ J from hi)
      obtain ⟨jj,yj⟩ := mem_filter.mp (show j ∈ J from hj)
      have wx : w ≠ x := fun e => disjoint_left.mp hd xs (e ▸ (mem_inter.mp wi).2)
      have wy : w ≠ y := fun e => disjoint_left.mp hd m (e ▸ (mem_inter.mp wi).2)
      have k : ({w,y,x} : Finset α) ⊆ B i ∩ B j := by
        apply insert_subset (mem_inter.mpr ⟨(mem_inter.mp wi).1,(mem_inter.mp wj).1⟩)
        apply insert_subset (mem_inter.mpr ⟨yi,yj⟩)
        exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hit i ii,hit j jj⟩)
      have g := (card_le_card k).trans (h.meet i ii j jj ne)
      simp [wx,wy,ny] at g
    have b := card_le_card (show J.biUnion (fun i => B i ∩ T) ⊆ T from
       biUnion_subset.mpr (fun _ _ => inter_subset_right))
    rw [card_biUnion dis,ht] at b
    have c := (sum_le_sum (s:=J) (fun i hi => (size i (mem_filter.mp hi).1).1)).trans b
    simp only [sum_const,smul_eq_mul] at c
    change J.card ≤ 2
    omega
  have a := sum_le_sum two
  rw [sum_const,smul_eq_mul,card_erase_of_mem xs,hs,sumLoads] at a
  have v := sum_le_sum (s:=I) (f:=fun _ => 1)
    (g:=fun i => (S.erase x ∩ B i).card) (by
      intro i hi
      have := size i hi
      have := big i hi
      have e : S.erase x ∩ B i = (B i ∩ S).erase x := by ext; simp; tauto
      rw [e,card_erase_of_mem (mem_inter.mpr ⟨hit i hi,xs⟩)]
      omega)
  rw [sum_const,smul_eq_mul] at v
  omega

theorem forty (h : Pack X I B) {S T : Finset α}
    (hs : S.card=5) (ht : T.card=5) (hd : Disjoint S T)
    (lim : ∀ i ∈ I, (B i ∩ S).card ≤ 2)
    (split : ∀ i ∈ I, (B i).card = (B i ∩ T).card + (B i ∩ S).card) :
    (∑ i ∈ I, if 4 ≤ (B i).card then (B i ∩ S).card else 0) ≤ 40 := by
  let J := I.filter (fun i => 4 ≤ (B i).card)
  have c (x : α) (hx : x ∈ S) : load J B x ≤ 8 := by
    apply eight (restrictPack h (show J.filter (x ∈ B ·) ⊆ I from
      (filter_subset _ _).trans (filter_subset _ _))) hs ht hd hx
    · exact fun _ hi => (mem_filter.mp hi).2
    intro i hi
    obtain ⟨mi,k⟩ := mem_filter.mp (mem_filter.mp hi).1
    have := lim i mi
    have := split i mi
    omega
  have u := sum_le_sum c
  rw [sum_const,smul_eq_mul,hs,sumLoads] at u
  rw [← sum_filter]
  exact (sum_congr (rfl : J = J) (fun i _ => congrArg Finset.card (inter_comm (B i) S))).le.trans u

end LeapsInBounds.Proofs.ZarankiewiczProjection.Z.Tighter
