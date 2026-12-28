module
public import LeapsInBounds.Proofs.C1584.Twins

/-! Two possible row labellings for three distinct duplicated columns. -/
@[expose] public section
namespace C1584.Packed
open Finset LeapsInBounds.Proofs.CoveringDesignSeven

def first : Col := {0,1,2}
def second : Col := {0,3,4}
def last (star : Bool) : Col := if star then {0,5,6} else {1,3,5}

def vec (p q r s t u v : I) (i : I) : I :=
  [p,q,r,s,t,u,v][i.val]'(by simp only [List.length_cons,List.length_nil]; exact i.isLt)

private theorem surj (e : I → I) (p q r s t u v : I) (he : e = vec p q r s t u v)
    (all : ∀ i : I, i = p ∨ i = q ∨ i = r ∨ i = s ∨ i = t ∨ i = u ∨ i = v) :
    Function.Bijective e := by
  rw [he,Fintype.bijective_iff_surjective_and_card]
  refine ⟨?_,rfl⟩
  intro i
  rcases all i with w|w|w|w|w|w|w <;> rw [w]
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩
  · exact ⟨6,rfl⟩

private theorem norm2 (a c : Col) (p : I) (hp : p ∈ a) (ca : a.card = 3)
    (cap : (a ∩ c).card = 1) :
    ∃ u v : I, a = {p,u,v} ∧ (p ∉ c → u ∈ c) := by
  have size : (a.erase p).card = 2 := by rw [card_erase_of_mem hp,ca]
  obtain ⟨u,v,_,eq⟩ := card_eq_two.mp size
  have h : a = {p,u,v} := by rw [← eq,insert_erase hp]
  by_cases yes : p ∉ c → u ∈ c
  · exact ⟨u,v,h,yes⟩
  push Not at yes
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (a ∩ c).card by omega)
  obtain ⟨ja,jc⟩ := mem_inter.mp hj
  rw [h,mem_insert,mem_insert,mem_singleton] at ja
  rcases ja with rfl|rfl|rfl
  · exact False.elim (yes.1 jc)
  · exact False.elim (yes.2 jc)
  · exact ⟨j,u,by rw [h,pair_comm u j],fun _ => jc⟩

theorem normalize (a b c : Col) (ca : a.card = 3) (cb : b.card = 3) (cc : c.card = 3)
    (ab : (a ∩ b).card = 1) (ac : (a ∩ c).card = 1) (bc : (b ∩ c).card = 1) :
    ∃ (e : I → I) (star : Bool), Function.Bijective e ∧
      first.image e = a ∧ second.image e = b ∧ (last star).image e = c := by
  obtain ⟨p,pdef⟩ := card_eq_one.mp ab
  have pa : p ∈ a ∧ p ∈ b := mem_inter.mp (pdef.symm ▸ mem_singleton_self p)
  obtain ⟨q,r,qa,qc⟩ := norm2 a c p pa.1 ca ac
  obtain ⟨s,t,sb,sc⟩ := norm2 b c p pa.2 cb bc
  let R := (univ : Col) \ (a ∪ b)
  have size : R.card = 2 := by
    have := card_union_add_card_inter a b
    unfold R
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have comp : ∃ u v : I, R = {u,v} ∧
      ((p ∈ c ∧ c = {p,u,v}) ∨ (p ∉ c ∧ c = {q,s,u})) := by
    by_cases pc : p ∈ c
    · obtain ⟨u,v,_,eq⟩ := card_eq_two.mp size
      have ai := eq_of_subset_of_card_le (singleton_subset_iff.mpr
        (mem_inter.mpr ⟨pa.1,pc⟩)) (by rw [ac,card_singleton])
      have bi := eq_of_subset_of_card_le (singleton_subset_iff.mpr
        (mem_inter.mpr ⟨pa.2,pc⟩)) (by rw [bc,card_singleton])
      have sub : c.erase p ⊆ R := by
        intro j hj
        obtain ⟨ne,jc⟩ := mem_erase.mp hj
        refine mem_sdiff.mpr ⟨mem_univ _,fun bad => ne ?_⟩
        apply mem_singleton.mp
        rcases mem_union.mp bad with e|e
        · rw [ai]; exact mem_inter.mpr ⟨e,jc⟩
        · rw [bi]; exact mem_inter.mpr ⟨e,jc⟩
      have eq' := eq_of_subset_of_card_le sub (by rw [size,card_erase_of_mem pc,cc])
      exact ⟨u,v,eq,.inl ⟨pc,by rw [← eq,← eq',insert_erase pc]⟩⟩
    · have cq := qc pc
      have cs := sc pc
      have hq : q ∈ a := by rw [qa]; simp
      have hs : s ∈ b := by rw [sb]; simp
      have qs : q ≠ s := by
        intro same
        have mem : q ∈ a ∩ b := mem_inter.mpr ⟨hq,same.symm ▸ hs⟩
        rw [pdef,mem_singleton] at mem
        exact pc (mem ▸ cq)
      have ai := eq_of_subset_of_card_le (singleton_subset_iff.mpr
        (mem_inter.mpr ⟨hq,cq⟩)) (by rw [ac,card_singleton])
      have bi := eq_of_subset_of_card_le (singleton_subset_iff.mpr
        (mem_inter.mpr ⟨hs,cs⟩)) (by rw [bc,card_singleton])
      obtain ⟨u,uc,un⟩ := exists_mem_notMem_of_card_lt_card
        (show ({q,s} : Col).card < c.card by rw [card_pair qs,cc]; decide)
      have ur : u ∈ R := by
        refine mem_sdiff.mpr ⟨mem_univ _,fun bad => un ?_⟩
        rcases mem_union.mp bad with e|e
        · have eq : u ∈ a ∩ c := mem_inter.mpr ⟨e,uc⟩
          rw [← ai,mem_singleton] at eq
          simp [eq]
        · have eq : u ∈ b ∩ c := mem_inter.mpr ⟨e,uc⟩
          rw [← bi,mem_singleton] at eq
          simp [eq]
      obtain ⟨v,hv⟩ := card_eq_one.mp (show (R.erase u).card = 1 by
        rw [card_erase_of_mem ur,size])
      refine ⟨u,v,by rw [← hv, insert_erase ur],.inr ⟨pc,?_⟩⟩
      symm
      apply eq_of_subset_of_card_le (by simp [insert_subset_iff,cq,cs,uc])
      have neq := not_or.mp (show ¬(u=q ∨ u=s) by simpa using un)
      rw [cc,card_insert_of_notMem (by simp [qs,Ne.symm neq.1]),card_pair (Ne.symm neq.2)]
  obtain ⟨u,v,eq,caseC⟩ := comp
  let e := vec p q r s t u v
  have onto : Function.Bijective e := by
    apply surj e p q r s t u v rfl
    intro i
    by_cases mem : i ∈ a ∪ b
    · rw [qa,sb] at mem
      simp only [mem_union,mem_insert,mem_singleton] at mem
      tauto
    · have ir : i ∈ R := mem_sdiff.mpr ⟨mem_univ i,mem⟩
      rw [eq,mem_insert,mem_singleton] at ir
      tauto
  have a' : first.image e = a := by
    rw [qa,first,image_insert,image_insert,image_singleton]; rfl
  have b' : second.image e = b := by
    rw [sb,second,image_insert,image_insert,image_singleton]; rfl
  rcases caseC with ⟨_,hc⟩|⟨_,hc⟩
  · refine ⟨e,true,onto,a',b',?_⟩
    change image e ({0,5,6} : Col) = c
    rw [hc,image_insert,image_insert,image_singleton]; rfl
  · refine ⟨e,false,onto,a',b',?_⟩
    change image e ({1,3,5} : Col) = c
    rw [hc,image_insert,image_insert,image_singleton]; rfl

end C1584.Packed
