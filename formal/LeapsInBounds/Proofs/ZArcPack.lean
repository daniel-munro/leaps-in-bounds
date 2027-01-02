import LeapsInBounds.Proofs.ZArcGrow

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz Missing Thirteen
namespace Record
namespace Apex
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}

variable {p : I → F} {R : F} {φ : ℕ → I} {L J : List ℕ}

open Cut

def SevenApart (p : I → F) (D : F) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x ≠ y → 7 ≤ (p x ∪ p y).card

theorem four_load (sub : ∀ x ∈ D, p x ⊆ P) (g : SevenApart p D)
    (f : ∀ x ∈ D, (p x).card = 4) (hj : j ∈ P) :
    (pen p D j).card * 3 ≤ P.card - 1 := by
  have u : ∑ x ∈ pen p D j, (p x ∩ (P \ {j})).card ≤ (P \ {j}).card := by
    apply thin
    intro x hx y hy xy i hi ix iy
    obtain ⟨dx,jx⟩ := mem_pen.mp hx
    obtain ⟨dy,jy⟩ := mem_pen.mp hy
    have a := g x dx y dy xy
    have b := card_union_add_card_inter (p x) (p y)
    rw [f x dx,f y dy] at b
    have e := card_le_one.mp (by omega : (p x ∩ p y).card ≤ 1)
      i (mem_inter.mpr ⟨ix,iy⟩) j (mem_inter.mpr ⟨jx,jy⟩)
    exact (mem_sdiff.mp hi).2 (mem_singleton.mpr e)
  have m : ∑ x ∈ pen p D j, (p x ∩ (P \ {j})).card = (pen p D j).card * 3 := by
    apply sum_const_nat
    intro x hx
    obtain ⟨dx,jx⟩ := mem_pen.mp hx
    rw [inside_out (sub x dx),sdiff_singleton_eq_erase,card_erase_of_mem jx,f x dx]
  rw [m,sdiff_singleton_eq_erase,card_erase_of_mem hj] at u
  exact u

theorem pack_four (sub : ∀ x ∈ D, p x ⊆ P) (g : SevenApart p D)
    (f : ∀ x ∈ D, (p x).card=4) {k : ℕ} (v : P.card ≤ k*3+3) :
    D.card*4 ≤ P.card*k := by
  have u := sum_le_sum (s:=P) (f:=fun j => (pen p D j).card) (g:=fun _ => k)
    (fun j hj => by have := four_load sub g f hj; omega)
  rw [←incid p sub,sum_const,smul_eq_mul,sum_const_nat f] at u
  exact u

theorem many_four (s : ∀ x ∈ D, 4 ≤ (p x).card) :
    D.card * 5 ≤ (D.filter fun x => (p x).card=4).card + ∑ x ∈ D, (p x).card := by
  have e (x) (hx : x ∈ D) : 5 ≤ (if (p x).card=4 then 1 else 0)+(p x).card := by
    have := s x hx
    split <;> omega
  have a := sum_le_sum e
  rw [sum_const,smul_eq_mul,sum_add_distrib,←card_filter] at a
  exact a

/-- Every seventeen traces on fourteen points with pairwise unions of size
at least seven use more than seventy incidences. -/
theorem pack14 (sub : ∀ x ∈ D, p x ⊆ P) (g : SevenApart p D)
    (d : D.card=17) (b : P.card=14) (cost : ∑ x ∈ D, (p x).card ≤ 70) : False := by
  by_cases small : ∃ x ∈ D, (p x).card ≤ 3
  · obtain ⟨x,hx,v⟩ := small
    have r := card_erase_of_mem hx
    rw [← sum_erase_add _ _ hx] at cost
    have s (y) (hy : y ∈ D.erase x) :
        7 ≤ (p y).card + (p x).card := by
      obtain ⟨ne,dy⟩ := mem_erase.mp hy
      exact (g y dy x hx ne).trans (card_union_le _ _)
    have u := sum_le_sum s
    rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul,r,d] at u
    norm_num at u
    have t : (p x).card=3 := by omega
    let E := (D.erase x).filter fun y => (p y).card=4
    have h := many_four (p:=p) (D:=D.erase x) (fun y hy => by have := s y hy;omega)
    have size : 13 ≤ E.card := by unfold E;omega
    have inside (y) (hy : y ∈ E) : p y ⊆ P \ p x := by
      obtain ⟨e,f⟩ := mem_filter.mp hy
      obtain ⟨ne,dy⟩ := mem_erase.mp e
      have q := g y dy x hx ne
      have z := disjoint_card (A:=p y) (B:=p x) (by omega)
      exact fun i hi => mem_sdiff.mpr ⟨sub y dy hi,disjoint_left.mp z hi⟩
    have inD : E ⊆ D := (filter_subset _ _).trans (erase_subset _ _)
    have k : (P \ p x).card=11 := by rw [card_sdiff_of_subset (sub x hx),t,b]
    have a := pack_four inside
      (fun i hi j hj => g i (inD hi) j (inD hj))
      (fun _ h => (mem_filter.mp h).2) (k:=3) (by omega)
    omega
  · push Not at small
    let E := D.filter fun x => (p x).card=4
    have h := many_four (p:=p) (D:=D) (fun y hy => small y hy)
    have size : 15 ≤ E.card := by unfold E;omega
    have inD : E ⊆ D := filter_subset _ _
    have a := pack_four (D:=E) (fun i hi => sub i (inD hi))
      (fun i hi j hj => g i (inD hi) j (inD hj))
      (fun _ h => (mem_filter.mp h).2) (k:=4) (by omega)
    omega

end Apex
end Record

end LeapsInBounds.Proofs.EdgeNeighborhood
