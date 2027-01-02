import LeapsInBounds.Proofs.ZSixMask

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Six
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 9000000
set_option maxRecDepth 100000

variable {M : Board 36} {i j k p a b c : I} {S T : Finset I}

theorem high_column (h : Full M) (ui : i ∈ high M) (cj : j ∈ adj M i) :
    j ∈ low (flipBoard M) := by
  apply (low_iff (reverse h)).mpr
  intro r
  have e : j ∈ part M i (high (flipBoard M)) := mem_inter.mpr ⟨cj,r⟩
  exact (not_le.mpr (card_pos.mpr ⟨j,e⟩)) (high_part h ui).le

theorem share (h : Full M) (ui : i ∈ high M) (lk : k ∈ low M) :
    ∃ j ∈ adj M i, M k j = true := by
  by_contra! bad
  let w (x : I) : ℤ := 1 - (if x=k then 1 else 0)
  have u := charge h i w (fun x => by unfold w;split <;> decide)
  have ne : i ≠ k := by rintro rfl;exact (low_iff h).mp lk ui
  have a : w i = 1 := by simp [w,ne]
  have b : ∑ x, w x = 35 := by simp [w,sum_sub_distrib]
  have z : (adj M i).card = 7 := high_deg.mp ui
  rw [high_deg.mp ui,a,b] at u
  have v (j : I) (mj : j ∈ adj M i) : load (flipBoard M) w j = 6 := by
    have n : k ∉ adj (flipBoard M) j := fun e => bad j mj ((mem_adj (M:=flipBoard M)).mp e)
    have t : (adj (flipBoard M) j).card = 6 := low_deg.mp (high_column h ui mj)
    simp [load,w,sum_sub_distrib,n,t]
  rw [load,sum_congr rfl v,sum_const,nsmul_eq_mul,z] at u
  norm_num at u

theorem only_common (h : Full M) (n : i ≠ k)
    (a : M i j = true) (b : M k j = true) (c : M i p = true) (d : M k p = true) :
    j = p := by
  apply card_le_one.mp (common h n)
  · exact mem_filter.mpr ⟨mem_adj.mpr a,b⟩
  · exact mem_filter.mpr ⟨mem_adj.mpr c,d⟩

theorem code_mem {a b : ℕ} (ha : a < 8) (hb : b < 8) (n : a ≠ b) :
    2^a ||| 2^b ∈ labels := by
  have small (x y : ℕ) (p : x < 8) (q : y < 8) (r : x < y) : 2^x ||| 2^y ∈ labels :=
    List.mem_flatMap.mpr ⟨x,List.mem_range.mpr p,List.mem_filterMap.mpr
      ⟨y,List.mem_range.mpr q,by rw [ite_eq_left r]⟩⟩
  rcases lt_or_gt_of_ne n with t|t
  · exact small _ _ ha hb t
  rw [Nat.or_comm]
  exact small _ _ hb ha t

structure Pairs (M : Board 36) where
  val : I → ℕ
  member : ∀ i ∈ low M, val i ∈ labels
  inj : ∀ i ∈ low M, ∀ k ∈ low M, val i = val k → i=k
  disjoint : ∀ i ∈ low M, ∀ k ∈ low M, i ≠ k →
    ∀ j ∈ low (flipBoard M), M i j = true → M k j = true → val i &&& val k = 0

theorem all_labels (h : Full M) (L : Pairs M) {z : ℕ} (m : z ∈ labels) :
    ∃ i ∈ low M, L.val i = z := by
  have e : (low M).image L.val = labels.toFinset := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr (fun x hx =>
      List.mem_toFinset.mpr (L.member x hx))) ?_
    rw [card_image_of_injOn (fun x hx y hy => L.inj x hx y hy),low_count h]
    decide
  have t := List.mem_toFinset.mpr m
  rw [← e] at t
  exact mem_image.mp t

theorem pairs (h : Full M) : Nonempty (Pairs M) := by
  let H := high (flipBoard M)
  let f := Fintype.equivFinOfCardEq (show Fintype.card H = 8 by
    rw [Fintype.card_coe];exact high_count (reverse h))
  have get (i : I) : ∃ z : ℕ, i ∈ low M → z ∈ labels ∧
      ∀ p : ℕ, z.testBit p ↔ ∃ x : H, (f x).val = p ∧ M i x.val = true := by
    by_cases u : i ∈ low M
    · obtain ⟨a,b,ne,e⟩ := card_eq_two.mp (low_part h u)
      have ha : a ∈ part M i H := by rw [e];simp
      have hb : b ∈ part M i H := by rw [e];simp
      let x : H := ⟨a,(mem_inter.mp ha).2⟩
      let y : H := ⟨b,(mem_inter.mp hb).2⟩
      have nn : (f x).val ≠ (f y).val := fun w =>
        ne (congrArg Subtype.val (f.injective (Fin.ext w)))
      refine ⟨2^(f x).val ||| 2^(f y).val,fun _ =>
        ⟨code_mem (f x).isLt (f y).isLt nn,?_⟩⟩
      intro p
      simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
      constructor
      · rintro (e|e)
        · exact ⟨x,e,mem_adj.mp (mem_inter.mp ha).1⟩
        exact ⟨y,e,mem_adj.mp (mem_inter.mp hb).1⟩
      rintro ⟨z,r,t⟩
      have l : z.val ∈ part M i H := mem_inter.mpr ⟨mem_adj.mpr t,z.property⟩
      rw [e,mem_insert,mem_singleton] at l
      rcases l with a|b
      · exact Or.inl ((congrArg (fun z => (f z).val) (show x=z from Subtype.ext a.symm)).trans r)
      exact Or.inr ((congrArg (fun z => (f z).val) (show y=z from Subtype.ext b.symm)).trans r)
    exact ⟨0,fun x => False.elim (u x)⟩
  choose v eq using get
  refine ⟨⟨v,fun i mi => (eq i mi).1,?_,?_⟩⟩
  · intro i mi k mk same
    by_contra ne
    have sub : part M i H ⊆ (adj M i).filter (fun j => M k j = true) := by
      intro j mj
      obtain ⟨t,w⟩ := mem_inter.mp mj
      let z : H := ⟨j,w⟩
      have c := ((eq i mi).2 (f z).val).mpr ⟨z,rfl,mem_adj.mp t⟩
      rw [same] at c
      obtain ⟨y,hy,q⟩ := ((eq k mk).2 _).mp c
      have zy : y=z := f.injective (Fin.ext hy)
      subst y
      exact mem_filter.mpr ⟨t,q⟩
    have l := (card_le_card sub).trans (common h ne)
    rw [low_part h mi] at l
    omega
  intro i mi k mk ne j lj a b
  apply disjoint_bits
  intro z iz kz
  obtain ⟨r,hr,c⟩ := ((eq i mi).2 z).mp iz
  obtain ⟨s,hs,d⟩ := ((eq k mk).2 z).mp kz
  have sr : s=r := f.injective (Fin.ext (hs.trans hr.symm))
  subst s
  have e := only_common h ne a b c d
  exact (low_iff (reverse h)).mp lj (e.symm ▸ r.property)

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Six
