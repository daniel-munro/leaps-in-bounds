import LeapsInBounds.Proofs.TripleBudget
import LeapsInBounds.Proofs.TripleOrders

namespace LeapsInBounds.Proofs.TripleLinks
open Finset LeapsInBounds.CoveringDesign LeapsInBounds.Proofs.CoveringDesignCounts
set_option maxHeartbeats 1600000


variable {B : Family} {x y z a b : Point} {U V W T D E : Block}

theorem together_at (h : Cover B) (tx : tight B x) (ty : tight B y) (yx : y ≠ x) :
    ∃ f g : Label, f 0 = x ∧ f 1 = y ∧ whole B f ∧ whole B (g.trans f) ∧ Compatible g := by
  obtain ⟨z,zx,zy,v,_⟩ := mate h tx yx
  obtain ⟨U,V,t⟩ := twin_of_repeat yx zx zy v.ge
  obtain ⟨W,T,r⟩ := t.tail h tx
  obtain ⟨f,m,p⟩ := normal h tx t r
  obtain ⟨i,n,q⟩ := normal h ty t.swap r.swap
  refine ⟨f,i.trans f.symm,m.zero,m.one,p,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have eq : (i.trans f.symm).trans f = i := by ext; simp
    rwa [eq]
  · simp only [Equiv.trans_apply,n.zero,← m.one,Equiv.symm_apply_apply]
  · simp only [Equiv.trans_apply,n.one,← m.zero,Equiv.symm_apply_apply]
  · simp only [Equiv.trans_apply,n.two,← m.two,Equiv.symm_apply_apply]
  · rw [paint_trans,n.u,← m.u,paint_front]
  · rw [paint_trans,n.v,← m.v,paint_front]
  · rw [paint_trans,n.w,← m.w,paint_front]
  · rw [paint_trans,n.t,← m.t,paint_front]


theorem extract {f : Label} (p : whole B f) (t : tight B (f 0)) (v : U ∈ rows B (f 0)) :
    ∃ S ∈ fullSet, paint f S = U := by
  have sub : fullSet.image (paint f) ⊆ rows B (f 0) := by
    intro A ha
    obtain ⟨D,d,rfl⟩ := mem_image.mp ha
    exact (p D d).real
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ (paint_inj f), show fullSet.card = 12 by decide +kernel]
    exact le_of_eq t)
  exact mem_image.mp (eq.symm ▸ v)

def anchors (B : Family) (f : Label) := rows B (f 0) ∪ rows B (f 1)

theorem anchors_sub (B : Family) (f : Label) : anchors B f ⊆ B := by
  intro A e
  rcases mem_union.mp e with a|a <;> exact (mem_rows.mp a).1

theorem anchors_card (h : Cover B) (f : Label) (t : tight B (f 0)) (u : tight B (f 1)) :
    (anchors B f).card = 20 := by
  have e : rows B (f 0) ∩ rows B (f 1) = both B (f 0) (f 1) := by
    ext U
    simp only [mem_inter,mem_rows,mem_both]
    tauto
  have j := card_union_add_card_inter (rows B (f 0)) (rows B (f 1))
  rw [e,card_both h t (f.injective.ne (by decide)),show (rows B (f 0)).card = 12 from t,
    show (rows B (f 1)).card = 12 from u] at j
  unfold anchors
  omega

theorem leftover (h : Cover B) (f : Label) (v : U ∈ B \ anchors B f) :
    paint f.symm U ∈ baskets := by
  obtain ⟨p,q⟩ := mem_sdiff.mp v
  refine mem_powersetCard.mpr ⟨?_,by rw [paint_card,h.1 _ p]⟩
  intro i hi
  have hi' : f i ∈ U := by simpa using hi
  refine mem_erase.mpr ⟨?_,mem_other.mpr ?_⟩
  · rintro rfl
    exact q (mem_union_right _ (mem_rows.mpr ⟨p,hi'⟩))
  · rintro rfl
    exact q (mem_union_left _ (mem_rows.mpr ⟨p,hi'⟩))

theorem exclude (h : Cover B) (tx : tight B x) (ty : tight B y) (yx : y ≠ x)
    (few : B.card < 34) (prices : ∀ {g : Label}, Compatible g → Certified (encode g)) :
    False := by
  obtain ⟨f,g,rfl,rfl,p,q,c⟩ := together_at h tx ty yx
  obtain ⟨l,n,⟨sort,total,zero,cap⟩,valid⟩ := prices c
  have s := price_floor h f l sort
  have eq : (g.trans f) 0 = f 1 := by rw [Equiv.trans_apply,c.1]
  have van : ∀ U ∈ anchors B f, value (bits (paint f.symm U)) l = 0 := by
    intro U u
    rcases mem_union.mp u with v|v
    · obtain ⟨D,d,rfl⟩ := extract p tx v
      rw [paint_front,zero D d]
    · rw [← eq] at ty v
      obtain ⟨D,d,rfl⟩ := extract q ty v
      rw [paint_trans,paint_front]
      have b := valid D d
      rw [read_encode c] at b
      rw [paint,map_eq_image]
      exact b
  rw [← sum_sdiff (anchors_sub B f),sum_eq_zero van,add_zero] at s
  have r := sum_le_sum (s := B \ anchors B f) (fun U u => cap _ (leftover h f u))
  rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset (anchors_sub B f),anchors_card h f tx ty,
    Nat.mul_comm] at r
  exact (Nat.not_lt_of_ge (s.trans (r.trans (Nat.mul_le_mul_left n (by omega))))) total

theorem strengthen (prices : ∀ {g : Label}, Compatible g → Certified (encode g)) :
    LowerBound 13 5 3 34 := by
  intro B h
  by_contra! bad
  have s := budget h
  have c : (univ : Block).card = 13 := by simp
  obtain ⟨x,hx,y,hy,e⟩ := one_lt_card.mp (show 1 < (univ \ high B).card by
    have := le_card_sdiff (high B) univ
    omega)
  exact exclude h ((not_high h).mp (mem_sdiff.mp hx).2)
    ((not_high h).mp (mem_sdiff.mp hy).2) e.symm bad prices


end LeapsInBounds.Proofs.TripleLinks
