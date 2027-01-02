import LeapsInBounds.Proofs.ZThreeStep

/- Adapted from the MIT-licensed Leaps in Bounds projection proofs
by Aze-Sh, including the eleven-point encoding and witness tables.
The new packing bound covers 24 and 25 blocks. -/
namespace LeapsInBounds.Proofs.ZarankiewiczProjection.Z.Tighter
open Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
  {X : Finset α} {I : Finset ι} {B : ι → Finset α}

theorem wideSmall (h : Pack X I B)
    {i : ι} (mem : i ∈ I) (out : X.card - (B i).card ≤ 7) :
    14 * weight I B ≤ 14*(B i).card + (I.card-1)*50 +
      3*((B i).card * (X.card-(B i).card).choose 2) + 2*(X.card-(B i).card).choose 3 := by
  have hh := restrictPack h (erase_subset i I)
  have l := lin hh (h.sub i mem) 14 50 3 2 (fun _ => 0) (by
    intro j hj
    have a := h.meet j (mem_erase.mp hj).2 i mem (mem_erase.mp hj).1
    have b := card_le_card (sdiff_subset_sdiff (h.sub j (mem_erase.mp hj).2) (Subset.refl (B i)))
    rw [card_sdiff_of_subset (h.sub i mem)] at b
    have c := card_sdiff_add_card_inter (B j) (B i)
    rw [← c]
    have f := b.trans out
    generalize (B j ∩ B i).card = v at a ⊢
    generalize (B j \ B i).card = w at f ⊢
    interval_cases v <;> interval_cases w <;> decide)
  simp only [sum_const_zero,card_erase_of_mem mem,weight] at l
  unfold weight
  rw [← add_sum_erase _ _ mem]
  omega
theorem elNarrow (start : Strong []) (h : Pack X I B) (hx : X.card=11)
    (hu : I.card ≤ 25) (sm : ∀ i ∈ I, (B i).card ≤ 5) : weight I B ≤ I.card*3+31 := by
  by_contra! bad
  let P := I.filter fun i => (B i).card = 5
  let Q := I.filter fun i => (B i).card = 4
  have a := sum_le_sum (s:=I) (f:=fun i => (B i).card)
    (g:=fun i => 4 + if (B i).card=5 then 1 else 0)
    (by intro i mi; have := sm i mi; split <;> omega)
  have b := sum_le_sum (s:=I) (f:=fun i => (B i).card)
    (g:=fun i => 3 + 2*(if (B i).card=5 then 1 else 0) + (if (B i).card=4 then 1 else 0))
    (by intro i mi; have := sm i mi; split_ifs <;> omega)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,← card_filter] at a b
  change weight I B ≤ I.card*4+P.card at a
  change weight I B ≤ I.card*3+2*P.card+Q.card at b
  let e : X ≃ V := Fintype.equivFinOfCardEq (by simp [hx])
  let f : α → V := fun x => if m : x ∈ X then e ⟨x,m⟩ else 0
  have inj : Set.InjOn f ↑X := by
    intro x mx y my ee
    simp only [f,dite_eq_left (show x ∈ X from mx),dite_eq_left (show y ∈ X from my)] at ee
    exact congrArg Subtype.val (e.injective ee)
  let H := fun i => (B i).image f
  have size (i) (mi : i ∈ I) : (H i).card = (B i).card :=
    card_image_of_injOn (inj.mono (h.sub i mi))
  have meet (i) (mi : i ∈ I) (j) (mj : j ∈ I) (ne : i ≠ j) : (H i ∩ H j).card ≤ 2 := by
    unfold H
    rw [← image_inter_of_injOn _ _ (inj.mono (Set.union_subset (show (↑(B i) : Set α) ⊆ ↑X from h.sub i mi) (h.sub j mj)))]
    exact card_image_le.trans (h.meet i mi j mj ne)
  have block (k : ℕ) (hk : 3 ≤ k) (J : Finset ι) (he : J=I.filter (fun i => (B i).card=k)) :
      Apart (J.image H) ∧ (∀ u ∈ J.image H, u.card=k) ∧ (J.image H).card=J.card := by
    subst J
    refine ⟨?_,?_,card_image_of_injOn ?_⟩
    · intro u mu v mv ne
      obtain ⟨i,mi,rfl⟩ := mem_image.mp mu
      obtain ⟨j,mj,rfl⟩ := mem_image.mp mv
      exact meet i (mem_filter.mp mi).1 j (mem_filter.mp mj).1 (fun e => ne (congrArg H e))
    · intro u mu
      obtain ⟨i,mi,rfl⟩ := mem_image.mp mu
      exact (size _ (mem_filter.mp mi).1).trans (mem_filter.mp mi).2
    · intro i mi j mj eq
      by_contra ne
      obtain ⟨l,v⟩ := mem_filter.mp mi
      have t := meet i l j (mem_filter.mp mj).1 ne
      rw [← eq,inter_self,size i l,v] at t
      omega
  obtain ⟨ap,sp,cp⟩ := block 5 (by decide) P rfl
  obtain ⟨aq,sq,cq⟩ := block 4 (by decide) Q rfl
  apply start (P.image H) (Q.image H) _ id Function.injective_id (by simp)
  refine ⟨ap,aq,?_,sp,sq,by omega,by omega⟩
  intro u mu v mv
  obtain ⟨i,mi,rfl⟩ := mem_image.mp mu
  obtain ⟨j,mj,rfl⟩ := mem_image.mp mv
  obtain ⟨li,ci⟩ := mem_filter.mp mi
  obtain ⟨lj,cj⟩ := mem_filter.mp mj
  exact meet i li j lj (by rintro rfl; omega)
theorem ten24 (h : Pack X I B) (hx : X.card=10) (hi : I.card=24)
    (small : ∀ i ∈ I, (B i).card ≤ 5) : weight I B ≤ 98 := by
  by_cases has : ∃ i ∈ I, (B i).card = 5
  case neg =>
    push Not at has
    rw [show 98 = I.card*4+2 by omega]
    apply Nat.le_succ_of_le
    apply Nat.le_succ_of_le
    exact sum_le_card_nsmul I _ 4 fun i hi => by simpa using (show (B i).card ≤ 4 by have := small i hi; have := has i hi; omega)
  obtain ⟨r,hr,sr⟩ := has
  let J := I.erase r
  let S := B r
  let T := X \ S
  have ht : T.card=5 := by unfold T S; rw [card_sdiff_of_subset (h.sub r hr),hx,sr]
  have dt : Disjoint S T := disjoint_sdiff_self_right
  let a i := (B i ∩ S).card
  let b i := (B i ∩ T).card
  have de (i) (mi : i ∈ I) : (B i \ S) = B i ∩ T := by
    ext x
    simp only [T,mem_sdiff,mem_inter]
    exact ⟨fun e => ⟨e.1,h.sub i mi e.1,e.2⟩,fun e => ⟨e.1,e.2.2⟩⟩
  have split (i) (mi : i ∈ I) : (B i).card = b i + a i := by
    have := card_sdiff_add_card_inter (B i) S
    rw [de i mi] at this
    exact this.symm
  have lim (i) (mi : i ∈ J) : a i ≤ 2 := h.meet i (mem_erase.mp mi).2 r hr (mem_erase.mp mi).1
  have main := add_sum_erase I (fun i => (B i).card) hr
  change (B r).card + weight J B = weight I B at main
  have jc : J.card = I.card-1 := card_erase_of_mem hr
  by_cases top : ∃ j ∈ J, b j = 5
  · obtain ⟨j,hj,e⟩ := top
    have sub : T ⊆ B j := by
      have v : B j ∩ T = T := eq_of_subset_of_card_le inter_subset_right (by change T.card ≤ b j; omega)
      exact inter_eq_right.mp v
    have two (i) (m : i ∈ J.erase j) : b i ≤ 2 :=
      (card_le_card (inter_subset_inter (Subset.refl _) sub)).trans
        (h.meet i (mem_erase.mp (mem_erase.mp m).2).2 j (mem_erase.mp hj).2 (mem_erase.mp m).1)
    have bound := twoTwo (restrictPack h (show (J.erase j).filter (fun i => (B i).card = 4) ⊆ I from
      (filter_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _)))) S T sr ht dt
      (by
        intro i mi
        obtain ⟨m,c⟩ := mem_filter.mp mi
        have := split i (mem_erase.mp (mem_erase.mp m).2).2
        have := two i m
        have := lim i (mem_erase.mp m).2
        change a i = 2 ∧ 2 ≤ b i
        omega)
    have q := sum_le_sum (s:=J.erase j) (f:=fun i => (B i).card)
      (g:=fun i => 3 + if (B i).card=4 then 1 else 0) (by
        intro i m
        have := split i (mem_erase.mp (mem_erase.mp m).2).2
        have := two i m
        have := lim i (mem_erase.mp m).2
        split <;> omega)
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem hj,← card_filter] at q
    have w := add_sum_erase J (fun i => (B i).card) hj
    have := small j (mem_erase.mp hj).2
    unfold weight at *
    omega
  push Not at top
  have z := twoTwo (restrictPack h ((filter_subset (fun i => a i = 2 ∧ b i ≥ 2) J).trans
    (erase_subset _ _))) S T sr ht dt (fun i mi => (mem_filter.mp mi).2)
  have x : (J.filter (fun i => b i=4)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i mi j mj
    obtain ⟨vi,ci⟩ := mem_filter.mp mi
    obtain ⟨vj,cj⟩ := mem_filter.mp mj
    by_contra ne
    have u := card_le_card (show (B i ∩ T) ∪ (B j ∩ T) ⊆ T from union_subset inter_subset_right inter_subset_right)
    have l := (card_le_card (show (B i ∩ T) ∩ (B j ∩ T) ⊆ B i ∩ B j from
      inter_subset_inter inter_subset_left inter_subset_left)).trans
      (h.meet i (mem_erase.mp vi).2 j (mem_erase.mp vj).2 ne)
    have w := card_union_add_card_inter (B i ∩ T) (B j ∩ T)
    unfold b at *
    omega
  have bud := tripleBudget (restrictPack h (show J ⊆ I from erase_subset _ _)) S 1 2 rfl
  simp only [Nat.choose_one_right,show S.card=5 from sr,show (X \ S).card = 5 from ht] at bud
  have q := sum_le_sum (s:=J) (f:=fun i => 3*(B i).card)
    (g:=fun i => 9 + a i*(B i \ S).card.choose 2 +
      (if a i=2 ∧ b i ≥ 2 then 1 else 0) + 3*(if b i=4 then 1 else 0)) (by
       intro i m
       have mi := (mem_erase.mp m).2
       have la := lim i m
       have lb := top i m
       have ls := small i mi
       rw [split i mi] at ls ⊢
       rw [de i mi]
       change _ ≤ 9 + a i*(b i).choose 2 + _ + _
       have v : b i ≤ 4 := by omega
       generalize a i = l at la ls ⊢
       generalize b i = o at v ls ⊢
       interval_cases l <;> interval_cases o <;> decide)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul, ← card_filter] at q
  change ∑ i ∈ J, a i*(B i \ S).card.choose 2 ≤ 50 at bud
  unfold weight at *
  omega

end LeapsInBounds.Proofs.ZarankiewiczProjection.Z.Tighter
