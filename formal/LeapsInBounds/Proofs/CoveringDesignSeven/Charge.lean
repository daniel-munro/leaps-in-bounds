module
public import LeapsInBounds.Proofs.CoveringDesignSeven.Shapes

/-!
# Comparing repetitions and proper containments in a seven-row link

A light column occupies three rows. It has room for at most one other
column containing its entire support. Give a point one credit for each
other copy of its light column, and one debit for each larger column
containing it. The two viable shapes both have a strictly positive balance.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.CoveringDesignSeven
open Finset
variable {α : Type} [DecidableEq α] {P : Finset α} {f : α → Col} {s : ℕ}

structure Link (P : Finset α) (f : α → Col) (s : ℕ) : Prop where
  range : s = 5 ∨ s = 6
  count : P.card = 2*s+1
  low : ∀ x ∈ P, 3 ≤ (f x).card
  meet : ∀ x ∈ P, ∀ y ∈ P, (f x ∩ f y).Nonempty
  load : ∀ i : I, (P.filter (i ∈ f ·)).card = s

def light (P : Finset α) (f : α → Col) := P.filter fun x => (f x).card = 3
def heavy (P : Finset α) (f : α → Col) := P.filter fun x => (f x).card ≠ 3
def copies (P : Finset α) (f : α → Col) (x : α) :=
  ((P.erase x).filter fun y => f y = f x).card
def above (P : Finset α) (f : α → Col) (x : α) :=
  ((heavy P f).filter fun y => f x ⊆ f y).card

variable (h : Link P f s)
include h
omit [DecidableEq α] in
theorem rowsum (a : Col) : ∑ x ∈ P, (a ∩ f x).card = a.card*s := by
  simp only [← filter_mem_eq_inter,card_filter]
  rw [sum_comm]
  simp only [← card_filter]
  exact sum_const_nat fun i _ => h.load i

omit [DecidableEq α] in
theorem split_count : (light P f).card + (heavy P f).card = 2*s+1 :=
  (card_filter_add_card_filter_not _).trans h.count

omit [DecidableEq α] in
theorem extra : ∑ x ∈ heavy P f, ((f x).card - 3) = s-3 := by
  have tot := rowsum h univ
  simp only [univ_inter,card_univ,Fintype.card_fin] at tot
  have eq (x) (hx : x ∈ P) :
      (f x).card = 3 + (if (f x).card ≠ 3 then (f x).card - 3 else 0) := by
    have := h.low x hx
    split <;> omega
  rw [sum_congr rfl eq,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,← sum_filter,h.count] at tot
  unfold heavy
  omega

omit [DecidableEq α] in
theorem large {x} (hx : x ∈ heavy P f) : 4 ≤ (f x).card := by
  have := h.low x (mem_filter.mp hx).1
  have := (mem_filter.mp hx).2
  omega

omit [DecidableEq α] in
theorem few : (heavy P f).card ≤ s-3 := by
  have a := sum_le_sum (s := heavy P f) (f := fun _ => 1)
    (g := fun x => (f x).card-3) fun x hx => by have := large h hx; omega
  rwa [extra h,sum_const,Nat.nsmul_eq_mul,mul_one] at a

omit [DecidableEq α] in
/-- A column of weight three contributes two units of excess to itself.
Any further column containing it uses another two units. -/
theorem cap {x} (hx : x ∈ light P f) :
    ((P.filter fun y => f x ⊆ f y)).card ≤ 2 := by
  obtain ⟨hx,sz⟩ := mem_filter.mp hx
  have step (y) (hy : y ∈ P) :
      1 + (if f x ⊆ f y then 2 else 0) ≤ (f x ∩ f y).card := by
    split
    · rename_i hs; rw [inter_eq_left.mpr hs,sz]
    · exact card_pos.mpr (h.meet _ hx _ hy)
  have hh := sum_le_sum step
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,Nat.nsmul_eq_mul,
    Nat.nsmul_eq_mul,rowsum h,h.count,sz] at hh
  have := h.range
  omega

theorem unique_under {x y z} (hx : x ∈ light P f) (hy : y ∈ light P f)
    (hz : z ∈ heavy P f) (same : f x = f y) (inside : f x ⊆ f z) : x = y := by
  by_contra ne
  have xz : x ≠ z := by rintro rfl; exact (mem_filter.mp hz).2 (mem_filter.mp hx).2
  have yz : y ≠ z := by rintro rfl; exact (mem_filter.mp hz).2 (mem_filter.mp hy).2
  have hs : ({x,y,z} : Finset α) ⊆ P.filter (fun u => f x ⊆ f u) := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact mem_filter.mpr ⟨(mem_filter.mp hx).1,Subset.rfl⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hy).1,same.subset⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hz).1,inside⟩
  have := (card_le_card hs).trans (cap h hx)
  rw [card_insert_of_notMem (by simp [ne,xz]),card_pair_eq_two_iff.mpr yz] at this
  omega

theorem above_one {x} (hx : x ∈ light P f) : above P f x ≤ 1 := by
  let A := (heavy P f).filter fun y => f x ⊆ f y
  have ne : x ∉ A := fun hx' => (mem_filter.mp (mem_filter.mp hx').1).2 (mem_filter.mp hx).2
  have sub : insert x A ⊆ P.filter (fun y => f x ⊆ f y) := by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact mem_filter.mpr ⟨(mem_filter.mp hx).1,Subset.rfl⟩
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩
  have := (card_le_card sub).trans (cap h hx)
  rw [card_insert_of_notMem ne] at this
  exact Nat.le_of_succ_le_succ this

omit h in
theorem credit (U : Sets) :
    2 * ((light P f).filter fun x => f x ∈ U).card ≤
    2 * U.card + ∑ x ∈ light P f, copies P f x := by
  let L := light P f
  have line (a) (_ : a ∈ U) :
      2*(L.filter fun x => f x = a).card ≤
      2 + ∑ x ∈ L with f x = a, copies P f x := by
    let A := L.filter fun x => f x = a
    by_cases small : A.card ≤ 1
    · change 2*A.card ≤ _
      omega
    have tight (x) (hx : x ∈ A) : A.card - 1 ≤ copies P f x := by
      rw [← card_erase_of_mem hx]
      apply card_le_card
      intro y hy
      obtain ⟨ne,hy⟩ := mem_erase.mp hy
      obtain ⟨hy,eq⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,(mem_filter.mp hy).1⟩,
        eq.trans (mem_filter.mp hx).2.symm⟩
    have hsum := sum_le_sum tight
    rw [sum_const,Nat.nsmul_eq_mul] at hsum
    change 2*A.card ≤ 2 + ∑ x ∈ A, copies P f x
    by_cases hs : A.card = 2
    · rw [hs] at hsum ⊢; omega
    have := Nat.mul_le_mul_left A.card (show 2 ≤ A.card-1 by omega)
    omega
  have tot := sum_le_sum line
  rw [← mul_sum,sum_card_fiberwise_eq_card_filter,sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at tot
  let S := L.filter fun x => f x ∈ U
  have sub : S ⊆ L := filter_subset _ _
  have eq := sum_fiberwise_of_maps_to (g := f) (s := S) (t := U)
    (fun _ hx => (mem_filter.mp hx).2) (copies P f)
  have le : (∑ a ∈ U, ∑ x ∈ L with f x = a, copies P f x) ≤ ∑ x ∈ L, copies P f x := by
    apply le_trans _ (sum_le_sum_of_subset sub)
    rw [← eq]
    apply sum_le_sum
    intro a ha
    apply sum_le_sum_of_subset
    intro x hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.symm ▸ ha⟩,
      (mem_filter.mp hx).2⟩
  rw [Nat.mul_comm _ 2] at tot
  exact tot.trans (Nat.add_le_add_left le _)

theorem debit (U : Sets) :
    (∑ x ∈ light P f, above P f x) + ((light P f).filter fun x => f x ∈ U).card ≤
    (light P f).card + ∑ y ∈ heavy P f, cost U (f y) := by
  let L := light P f
  let S := L.filter fun x => f x ∈ U
  have inside : (∑ x ∈ S, above P f x) ≤ ∑ y ∈ heavy P f, cost U (f y) := by
    simp only [above,card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro y hy
    rw [← card_filter]
    apply card_le_card_of_injOn f
    · intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩
    · intro x hx z hz eq
      exact unique_under h (mem_filter.mp (mem_filter.mp hx).1).1
        (mem_filter.mp (mem_filter.mp hz).1).1 hy eq (mem_filter.mp hx).2
  have sub : S ⊆ L := filter_subset _ _
  have outside := sum_le_sum (s := L \ S) fun x hx => above_one h (mem_sdiff.mp hx).1
  rw [sum_const,Nat.nsmul_eq_mul,mul_one] at outside
  have := sum_sdiff (f := above P f) sub
  have := card_sdiff_add_card_eq_card sub
  change (∑ x ∈ L, above P f x) + S.card ≤ L.card + _
  omega

omit [DecidableEq α] in
theorem split_rows (p : Col) :
    (∑ x ∈ light P f, (p ∩ f x).card) + (∑ x ∈ heavy P f, (p ∩ f x).card) = p.card*s :=
  (sum_filter_add_sum_filter_not P (fun x => (f x).card = 3) (fun x => (p ∩ f x).card)).trans
    (rowsum h p)

theorem scarce {Q : Finset α} (sub : Q ⊆ light P f) (sm : (Q.image f).card ≤ 2)
    (close : ∀ x ∈ Q, ∀ y ∈ Q, 2 ≤ (f x ∩ f y).card) : Q.card ≤ 3 := by
  by_contra! big
  have dup : ¬ Set.InjOn f Q := fun hi => (by rw [card_image_of_injOn hi] at sm; omega)
  unfold Set.InjOn at dup
  push Not at dup
  obtain ⟨x,hx,y,hy,eq,ne⟩ := dup
  have lx := mem_filter.mp (sub hx)
  have step (z) (hz : z ∈ P) : 1 + (if z ∈ Q then 1 else 0) +
      (if z ∈ ({x,y} : Finset α) then 1 else 0) ≤ (f x ∩ f z).card := by
    by_cases hh : z ∈ ({x,y} : Finset α)
    · simp only [mem_insert,mem_singleton] at hh
      rcases hh with rfl|rfl
      · simp [lx.2]; split <;> omega
      · simp [← eq,lx.2]; split <;> omega
    rw [ite_eq_right hh,add_zero]
    split
    · exact close _ hx _ (by assumption)
    · exact card_pos.mpr (h.meet x lx.1 z hz)
  have qp : Q ⊆ P := sub.trans (filter_subset _ _)
  have ss : ({x,y} : Finset α) ⊆ P := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact qp hx
    · exact qp hy
  have hh := sum_le_sum step
  rw [sum_add_distrib,sum_add_distrib,← card_filter,← card_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,inter_eq_right.mpr qp,inter_eq_right.mpr ss,
    card_pair_eq_two_iff.mpr ne,rowsum h,lx.2,sum_const,Nat.nsmul_eq_mul,h.count] at hh
  have := h.range
  omega

theorem gain (shape : Shape ((light P f).image f)) :
    (∑ x ∈ light P f, above P f x) < ∑ x ∈ light P f, copies P f x := by
  have rg := h.range
  have cnt := split_count h
  have lim := few h
  let L := light P f
  let H := heavy P f
  have on (i : I) : (L.filter (i ∈ f ·)).card + (H.filter (i ∈ f ·)).card = s := by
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
    have bill := sum_le_sum (s := H) fun x hx =>
      ok.2 (f x) (mem_powerset.mpr (subset_univ _)) (large h hx)
    unfold H at bill
    rw [sum_add_distrib,← mul_sum,← mul_sum,extra h,sum_const,Nat.nsmul_eq_mul] at bill
    have cr := credit (P := P) (f := f) U
    have db := debit h U
    have sel : (L.filter fun x => f x ∈ U) = L :=
      filter_eq_self.mpr fun _ hx => sub (mem_image_of_mem _ hx)
    unfold L at sel
    rw [sel] at cr db
    have := ok.1
    omega
  | sparse p U hh ok =>
    have bill := sum_le_sum (s := H) fun x hx =>
      ok.2.2 (f x) (mem_powerset.mpr (subset_univ _)) (large h hx)
    unfold H at bill
    rw [sum_add_distrib,← mul_sum,sum_add_distrib,← mul_sum,extra h,sum_const,Nat.nsmul_eq_mul] at bill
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
    have db := debit h U
    have := ok.2.1
    unfold L at got
    omega

end LeapsInBounds.Proofs.CoveringDesignSeven
