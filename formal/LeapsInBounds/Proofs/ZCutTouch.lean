import LeapsInBounds.Proofs.ZBlankLimit

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

open Missing
namespace Cut
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}

variable {p : I → F} {R : F}


def three (p : I → F) (D : F) (k : ℕ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    k ≤ (p x ∪ p y ∪ p z).card

def four (p : I → F) (D : F) (k : ℕ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, ∀ i ∈ D, x ≠ y → x ≠ z → x ≠ i →
    y ≠ z → y ≠ i → z ≠ i → k ≤ (p x ∪ p y ∪ p z ∪ p i).card

theorem restrict_three {k : ℕ} (g : three p D k) (sub : A ⊆ D) : three p A k :=
  fun _ hx _ hy _ hz => g _ (sub hx) _ (sub hy) _ (sub hz)

theorem pick_two (s : 2 ≤ A.card) : ∃ x ∈ A, ∃ y ∈ A, x ≠ y := by
  obtain ⟨x,hx,y,hy,e⟩ := one_lt_card.mp s
  exact ⟨x,hx,y,hy,e⟩

theorem pick_three (s : 3 ≤ A.card) :
    ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨x,hx,y,hy,xy⟩ := pick_two (A:=A.erase z) (by rw [card_erase_of_mem hz]; omega)
  exact ⟨x,(mem_erase.mp hx).2,y,(mem_erase.mp hy).2,z,hz,xy,(mem_erase.mp hx).1,(mem_erase.mp hy).1⟩

theorem disjoint_card {A B : F} (h : A.card + B.card ≤ (A ∪ B).card) :
    Disjoint A B := by
  have u := card_union_add_card_inter A B
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))

theorem incid (p : I → F) (g : ∀ x ∈ D, p x ⊆ P) :
    ∑ x ∈ D, (p x).card = ∑ j ∈ P, (pen p D j).card := by
  rw [← incidence]
  exact sum_congr rfl fun i hi => by rw [inter_eq_left.mpr (g i hi)]

/-- Each neighbor of a triple uses two new points, disjoint across neighbors. -/
theorem touches (g : three p D 7) (tri : ∀ x ∈ D, (p x).card = 3)
    (sub : ∀ x ∈ D, p x ⊆ P)
    (lin : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → 5 ≤ (p x ∪ p y).card)
    (hx : x ∈ D) :
    2 * (∑ j ∈ p x, (pen p D j).card) ≤ P.card + 3 := by
  let N := (D.erase x).filter fun y => (p y ∩ p x).Nonempty
  have hit (y) (hy : y ∈ N) :
      y ≠ x ∧ y ∈ D ∧ (p y ∩ p x).card = 1 ∧ (p y \ p x).card = 2 := by
    obtain ⟨e,h⟩ := mem_filter.mp hy
    obtain ⟨ne,hd⟩ := mem_erase.mp e
    have u := lin y hd x hx ne
    have v := card_union_add_card_inter (p y) (p x)
    have i := card_pos.mpr h
    have q := card_sdiff_add_card_inter (p y) (p x)
    have := tri y hd
    have := tri x hx
    exact ⟨ne,hd,by omega,by omega⟩
  have cap : ∑ y ∈ N, (p y ∩ (P \ p x)).card ≤ (P \ p x).card := by
    apply thin
    intro y hy z hz ne j hj jy jz
    obtain ⟨ny,dy,_,ry⟩ := hit y hy
    obtain ⟨nz,dz,_,rz⟩ := hit z hz
    have u := g x hx y dy z dz ny.symm nz.symm ne
    rw [card_un,card_un,tri x hx,ry] at u
    have hh : p z \ (p x ∪ p y) ⊂ p z \ p x := by
      constructor
      · exact sdiff_subset_sdiff (Subset.refl _) subset_union_left
      · intro bad
        exact (mem_sdiff.mp (bad (mem_sdiff.mpr ⟨jz,(mem_sdiff.mp hj).2⟩))).2
          (mem_union_right _ jy)
    have := card_lt_card hh
    omega
  have dn : ∑ y ∈ N, (p y ∩ (P \ p x)).card = N.card * 2 := by
    apply sum_const_nat
    intro y hy
    rw [inside_out (sub _ (hit y hy).2.1)]
    exact (hit y hy).2.2.2
  rw [dn, card_sdiff_of_subset (sub x hx),tri x hx] at cap
  rw [← incidence,← add_sum_erase D _ hx,inter_self,tri _ hx]
  have cnt : ∑ y ∈ D.erase x, (p y ∩ p x).card = N.card := by
    have h : ∀ y ∈ D.erase x, (p y ∩ p x).card = if (p y ∩ p x).Nonempty then 1 else 0 := by
      intro y hy
      split
      · next ht => exact (hit _ (mem_filter.mpr ⟨hy,ht⟩)).2.2.1
      · next hn => exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)
    rw [sum_congr rfl h, sum_boole]
    rfl
  have := card_le_card (sub x hx)
  rw [tri x hx] at this
  omega

theorem no_triples (g : three p D 7) (tri : ∀ x ∈ D, (p x).card = 3)
    (sub : ∀ x ∈ D, p x ⊆ P)
    (lin : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → 5 ≤ (p x ∪ p y).card)
    (size : (D.card=7 ∧ P.card≤10) ∨ (D.card=5 ∧ P.card≤8)) : False := by
  let m := fun j => (pen p D j).card
  have hsum : ∑ j ∈ P, m j = D.card * 3 := (incid p sub).symm.trans (sum_const_nat tri)
  let c := if D.card=7 then 6 else 5
  have upper : ∑ x ∈ D, ∑ j ∈ p x, m j ≤ D.card * c := by
    have h : ∀ x ∈ D, (∑ j ∈ p x, m j) ≤ c := by
      intro x hx
      have e := touches g tri sub lin hx
      change 2 * (∑ j ∈ p x, m j) ≤ P.card + 3 at e
      unfold c
      split <;> omega
    simpa using sum_le_sum h
  have e : ∑ x ∈ D, ∑ j ∈ p x, m j = ∑ j ∈ P, m j * m j := by
    have h : ∀ x ∈ D, (∑ j ∈ p x, m j) = ∑ j ∈ P, if j ∈ p x then m j else 0 := by
      intro x hx
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub _ hx)]
    rw [sum_congr rfl h,sum_comm]
    refine sum_congr rfl ?_
    intro j _
    rw [← sum_filter,sum_const,smul_eq_mul]
    rfl
  have w (j : I) (_ : j ∈ P) : 3 * m j ≤ m j * m j + 2 := by
    by_cases h : m j ≤ 1
    · interval_cases m j <;> decide
    · have e : (m j - 1) * 2 ≤ (m j - 1) * m j :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.sub_mul,Nat.sub_mul] at e
      simp only [one_mul] at e
      omega
  have a := sum_le_sum w
  rw [← mul_sum,hsum,sum_add_distrib,sum_const,smul_eq_mul,← e] at a
  rcases size with ⟨d,h⟩ | ⟨d,h⟩ <;> simp [c,d] at a upper <;> omega

end Cut

end LeapsInBounds.Proofs.EdgeNeighborhood
