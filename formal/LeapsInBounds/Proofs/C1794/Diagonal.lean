module
public import LeapsInBounds.Proofs.C1794.Pigeon
/-! Outside either cell a point meets both edges of the corresponding
matching. Outside their union it therefore contains a diagonal. -/
@[expose] public section
namespace C1794.Five
open Finset

theorem at_most_twelve {A B D E U V : Set14}
    (two : ∀ i, (i ∉ U → (i ∈ A ∨ i ∈ B) ∧ (i ∈ D ∨ i ∈ E)) ∧
      (i ∉ V → (i ∈ A ∨ i ∈ D) ∧ (i ∈ B ∨ i ∈ E)))
    (ha : A.card = 6) (hb : B.card = 6) (hd : D.card = 6) (he : E.card = 6) :
    2 ≤ (U ∩ V).card := by
  let bit := fun (T : Set14) (i : Ordinary) => if i ∈ T then 1 else 0
  have point (i : Ordinary) (_ : i ∈ univ) :
      (if i ∈ U ∩ V then 0 else 2) ≤ bit A i + bit B i + bit D i + bit E i := by
    by_cases m : i ∈ U ∩ V
    · simp [m]
    rw [ite_eq_right m]
    have dis : ((i ∈ A ∨ i ∈ B) ∧ (i ∈ D ∨ i ∈ E)) ∨
        ((i ∈ A ∨ i ∈ D) ∧ (i ∈ B ∨ i ∈ E)) := by
      by_cases u : i ∈ U
      · exact .inr ((two i).2 (fun v => m (mem_inter.mpr ⟨u,v⟩)))
      exact .inl ((two i).1 u)
    unfold bit
    split_ifs <;> first | decide | tauto
  have le := sum_le_sum point
  have sum_bit (W : Set14) : ∑ i, bit W i = W.card := by
    unfold bit
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,← card_eq_sum_ones]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_bit,sum_bit,sum_bit,sum_bit,
    ha,hb,hd,he] at le
  have eq (i : Ordinary) :
      (if i ∈ U ∩ V then 0 else 2) = if i ∈ univ \ (U ∩ V) then 2 else 0 := by
    by_cases m : i ∈ U ∩ V <;> simp only [mem_sdiff,mem_univ,true_and,m] <;> simp
  simp_rw [eq] at le
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,Nat.nsmul_eq_mul,
    card_univ_sdiff,Fintype.card_fin] at le
  omega

theorem grid_impossible {C : Common} {X Y : PrivateRows} (h : Pattern C X Y)
    (many : 6 ≤ (thin C X Y).card) : False := by
  obtain ⟨i,ti,j,tj,k,tk,l,tl,ij,kl,u,v,ne⟩ := two_pairs h many
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,ai,aj,ak,al⟩ := square h ti tj tk tl ij kl u v ne
  let U := cell X Y (slot X Y i)
  let V := cell X Y (slot X Y k)
  have two (p : Ordinary) :
      (p ∉ U → (p ∈ C a ∨ p ∈ C b) ∧ (p ∈ C c ∨ p ∈ C d)) ∧
      (p ∉ V → (p ∈ C a ∨ p ∈ C c) ∧ (p ∈ C b ∨ p ∈ C d)) :=
    ⟨fun off => ⟨off_pair h ti rfl ai off,off_pair h tj u.symm aj off⟩,
     fun off => ⟨off_pair h tk rfl ak off,off_pair h tl v.symm al off⟩⟩
  have low := at_most_twelve two (h.size a) (h.size b) (h.size c) (h.size d)
  have bound : (U ∪ V).card ≤ 8 := by
    have := card_union_add_card_inter U V
    have x : U.card ≤ 5 := cell_cap h _
    have y : V.card ≤ 5 := cell_cap h _
    omega
  have sub : univ \ (U ∪ V) ⊆ (C a ∩ C d) ∪ (C b ∩ C c) := by
    intro p m
    obtain ⟨o,q⟩ := not_or.mp (mt mem_union.mpr (mem_sdiff.mp m).2)
    have x := (two p).1 o
    have y := (two p).2 q
    simp only [mem_union,mem_inter]
    tauto
  have out : ∃ p ∈ thin C X Y, p ∉ U ∪ V := by
    by_contra! no
    have incl : thin C X Y ⊆ (thin C X Y ∩ U) ∪ (thin C X Y ∩ V) := by
      intro p hp
      have z := no p hp
      simp only [mem_union,mem_inter] at z ⊢
      tauto
    have val := (card_le_card incl).trans (card_union_le _ _)
    have eu : (thin C X Y ∩ U).card ≤ 2 := thin_cell_size h _
    have ev : (thin C X Y ∩ V).card ≤ 2 := thin_cell_size h _
    omega
  obtain ⟨p,tp,hp⟩ := out
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [card_univ_sdiff,Fintype.card_fin] at le
  have exactPair {r s : R} (rs : r ≠ s) (m : p ∈ C r ∩ C s) : (C r ∩ C s).card ≤ 2 := by
    obtain ⟨mr,ms⟩ := mem_inter.mp m
    have incl : ({r,s} : Finset R) ⊆ support C p := insert_subset_iff.mpr
      ⟨supp_iff.mpr mr,singleton_subset_iff.mpr (supp_iff.mpr ms)⟩
    exact thin_overlap h tp (eq_of_subset_of_card_le incl (by rw [thin_two tp,card_pair rs])).symm
  have ad' := h.overlap a d ad
  have bc' := h.overlap b c bc
  rcases mem_union.mp (sub (mem_sdiff.mpr ⟨mem_univ p,hp⟩)) with m|m
  · have := exactPair ad m
    omega
  · have := exactPair bc m
    omega

theorem must_share_four {C : Common} {X Y : PrivateRows} (h : Pattern C X Y) :
    (shared X).card = 4 ∨ (shared Y).card = 4 := by
  have a : (shared X).card ≤ 4 := h.left.overlap 0 1 (by decide)
  have b : (shared Y).card ≤ 4 := h.right.overlap 0 1 (by decide)
  by_contra! no
  exact grid_impossible h (many_thin h (by omega) (by omega))

end C1794.Five
