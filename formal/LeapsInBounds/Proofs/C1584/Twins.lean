module

public import LeapsInBounds.Proofs.C1584.Profiles

/-! Repeated triples in a 7 by 13 pair covering. Apply the earlier
intersecting family classification, now counting the copies themselves. -/
@[expose] public section
namespace C1584.Packed
open Finset LeapsInBounds.Proofs.CoveringDesignSeven
variable {P : Block} {f : Label → Col}

theorem sixCopies (h : LeapsInBounds.Proofs.CoveringDesignSeven.Link P f 6) :
    6 ≤ ∑ x ∈ light P f, copies P f x := by
  have shape : Shape ((light P f).image f) := by
    apply classify
    · intro a ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp hy).2
    · intro a ha b hb
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
      exact h.meet y (mem_filter.mp hy).1 z (mem_filter.mp hz).1
  have cnt := split_count h
  have lim := few h
  let L := light P f
  let H := heavy P f
  have on (i : I) : (L.filter (i ∈ f ·)).card + (H.filter (i ∈ f ·)).card = 6 := by
    have := split_rows h {i}
    simp only [← filter_mem_eq_inter, card_singleton,one_mul] at this
    simpa only [card_filter,sum_singleton] using this
  cases shape with
  | thin i a hh =>
    have cut := on i
    have hi := card_filter_le H (i ∈ f ·)
    have need : 3 ≤ (L.filter (i ∈ f ·)).card := by unfold H at cut hi; omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (L.filter (i ∈ f ·)).card by omega)
    have eq (z) (hz : z ∈ L.filter (i ∈ f ·)) : f z = a :=
      hh _ (mem_image_of_mem _ (mem_filter.mp hz).1) (mem_filter.mp hz).2
    have sub : L.filter (i ∈ f ·) ⊆ P.filter fun y => f x ⊆ f y := by
      intro y hy
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hy).1).1, ((eq x hx).trans (eq y hy).symm).subset⟩
    have := (card_le_card sub).trans (cap h (mem_filter.mp hx).1)
    omega
  | miss i a b near hh =>
    let Q := L.filter (fun z => i ∉ f z)
    have caseQ (z) (hz : z ∈ Q) := hh _ (mem_image_of_mem _ (mem_filter.mp hz).1) (mem_filter.mp hz).2
    have sub : Q.image f ⊆ {a,b} := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      simpa using caseQ z hz
    have sm := (card_le_card sub).trans ((card_insert_le a {b}).trans (by simp : ({b} : Sets).card + 1 ≤ 2))
    have cl (x) (hx : x ∈ Q) (y) (hy : y ∈ Q) : 2 ≤ (f x ∩ f y).card := by
      by_cases same : f x = f y
      · rw [← same,inter_self,(mem_filter.mp (mem_filter.mp hx).1).2]; decide
      rcases caseQ _ hx with u|u <;> rcases caseQ _ hy with v|v <;> rw [u,v] at same ⊢
      · contradiction
      · exact near
      · rwa [inter_comm]
      · contradiction
    have bound := scarce h (filter_subset _ _) sm cl
    have tot := card_filter_add_card_filter_not (s := L) (i ∈ f ·)
    have z := on i
    change Q.card ≤ 3 at bound
    change (L.filter (i ∈ f ·)).card + Q.card = L.card at tot
    change L.card + H.card = _ at cnt
    change H.card ≤ _ at lim
    omega
  | four p sz hh =>
    have tot := split_rows h p
    have lo := sum_le_sum (s := L) fun x hx => hh _ (mem_image_of_mem _ hx)
    have hi := sum_le_sum (s := H) fun x _ =>
      (card_le_card (inter_subset_left (s₁ := p) (s₂ := f x))).trans_eq sz
    rw [sum_const,Nat.nsmul_eq_mul] at lo hi
    rw [sz] at tot
    unfold L at lo
    unfold H at hi
    omega
  | plane U sub ok =>
    have cr := credit (P := P) (f := f) U
    have sel : (L.filter fun x => f x ∈ U) = L :=
      filter_eq_self.mpr fun _ hx => sub (mem_image_of_mem _ hx)
    unfold L at sel
    rw [sel] at cr
    have := ok.1
    omega
  | sparse p U hh ok =>
    have step (x) (hx : x ∈ L) : (p ∩ f x).card ≤ if f x ∈ U then 1 else 0 := by
      obtain ⟨a,b⟩ := hh _ (mem_image_of_mem _ hx)
      split
      · exact a
      · exact Nat.le_zero.mpr (Nat.eq_zero_of_not_pos (mt b (by assumption)))
    have got := sum_le_sum step
    rw [← card_filter] at got
    have tot := split_rows h p
    rw [ok.1] at tot
    have cr := credit (P := P) (f := f) U
    have := ok.2.1
    have ub := sum_le_sum (s := heavy P f) (fun x _ =>
      (card_le_card (inter_subset_left (s₁ := p) (s₂ := f x))).trans_eq ok.1)
    rw [sum_const,Nat.nsmul_eq_mul] at ub
    unfold L at got
    omega

def group (P : Block) (f : Label → Col) (a : Col) := P.filter (fun i => f i = a)

def twin (P : Block) (f : Label → Col) (a : Col) : Prop :=
  a.card = 3 ∧ (group P f a).card = 2

variable (h : LeapsInBounds.Proofs.CoveringDesignSeven.Link P f 6)
include h

theorem groupBound {x : Label} (hx : x ∈ light P f) : (group P f (f x)).card ≤ 2 := by
  refine (card_le_card ?_).trans (cap h hx)
  intro y hy
  obtain ⟨mem,eq⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem,eq.symm.subset⟩

theorem partners : ∃ a b c : Col, twin P f a ∧ twin P f b ∧ twin P f c ∧
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  let L := light P f
  let Q := L.filter fun x => (group P f (f x)).card = 2
  have line (x) (hx : x ∈ L) : copies P f x ≤ if x ∈ Q then 1 else 0 := by
    have mem := (mem_filter.mp hx).1
    have eq : copies P f x = (group P f (f x)).card - 1 := by
      rw [← card_erase_of_mem (show x ∈ group P f (f x) from mem_filter.mpr ⟨mem,rfl⟩)]
      unfold copies group
      rw [filter_erase]
    have lim := groupBound h hx
    by_cases yes : (group P f (f x)).card = 2
    · rw [ite_eq_left (show x ∈ Q from mem_filter.mpr ⟨hx,yes⟩)]; omega
    · omega
  have sum := sum_le_sum line
  have sub : Q ⊆ L := filter_subset _ _
  rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr sub] at sum
  have tall : 6 ≤ Q.card := (sixCopies h).trans sum
  have twinQ : ∀ a ∈ Q.image f, twin P f a := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact ⟨(mem_filter.mp (sub hx)).2,(mem_filter.mp hx).2⟩
  have size : 3 ≤ (Q.image f).card := by
    have le : ∀ a ∈ Q.image f, (Q.filter fun z => f z = a).card ≤ 2 := by
      intro a ha
      rw [← (twinQ a ha).2]
      exact card_le_card (filter_subset_filter _ (sub.trans (filter_subset _ _)))
    have b := sum_le_sum le
    rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr
      (fun x hx => mem_image_of_mem f hx),sum_const,Nat.nsmul_eq_mul] at b
    omega
  let D := Q.image f
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < D.card by change 3 ≤ D.card at size; omega)
  have ca := card_erase_of_mem ha
  change 3 ≤ D.card at size
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (D.erase a).card by omega)
  have cb := card_erase_of_mem hb
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < ((D.erase a).erase b).card by omega)
  obtain ⟨cb',hc'⟩ := mem_erase.mp hc
  obtain ⟨ca',hc''⟩ := mem_erase.mp hc'
  obtain ⟨ba,hb'⟩ := mem_erase.mp hb
  exact ⟨a,b,c,twinQ a ha,twinQ b hb',twinQ c hc'',ba.symm,ca'.symm,cb'.symm⟩

theorem meetOne {a b : Col} (ha : twin P f a) (hb : twin P f b) (ne : a ≠ b) :
    (a ∩ b).card = 1 := by
  have ca := ha.2
  have cb := hb.2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (group P f a).card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (group P f b).card by omega)
  obtain ⟨mx,ex⟩ := mem_filter.mp hx
  obtain ⟨my,ey⟩ := mem_filter.mp hy
  have pos := card_pos.mpr (h.meet _ mx _ my)
  rw [ex,ey] at pos
  by_contra bad
  have hi : 2 ≤ (a ∩ b).card := by omega
  let Q := group P f a ∪ group P f b
  have dis : Disjoint (group P f a) (group P f b) := by
    exact disjoint_left.mpr fun _ u v => ne ((mem_filter.mp u).2.symm.trans (mem_filter.mp v).2)
  have nq : Q.card = 4 := by rw [show Q = _ ∪ _ from rfl,card_union_of_disjoint dis,ca,cb]
  have casesQ (i) (hi : i ∈ Q) : i ∈ P ∧ (f i = a ∨ f i = b) := by
    rcases mem_union.mp hi with e|e
    · exact ⟨(mem_filter.mp e).1,.inl (mem_filter.mp e).2⟩
    · exact ⟨(mem_filter.mp e).1,.inr (mem_filter.mp e).2⟩
  have cut : Q.card ≤ 3 := by
    apply scarce h
    · intro i hi
      obtain ⟨mem,u|u⟩ := casesQ i hi
      · exact mem_filter.mpr ⟨mem,u.symm ▸ ha.1⟩
      · exact mem_filter.mpr ⟨mem,u.symm ▸ hb.1⟩
    · have sub : Q.image f ⊆ {a,b} := by
        intro v hv
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
        simpa using (casesQ _ hi).2
      exact (card_le_card sub).trans_eq (card_pair ne)
    · intro i u j v
      rcases (casesQ _ u).2 with e|e <;> rcases (casesQ _ v).2 with g|g <;> rw [e,g]
      · rw [inter_self,ha.1]; decide
      · exact hi
      · rwa [inter_comm]
      · rw [inter_self,hb.1]; decide
  omega

end C1584.Packed
