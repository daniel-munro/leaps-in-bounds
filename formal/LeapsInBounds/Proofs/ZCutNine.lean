import LeapsInBounds.Proofs.ZCutPrior
import LeapsInBounds.Proofs.ZCutSeven
import LeapsInBounds.Proofs.ZCutPairs
import LeapsInBounds.Proofs.ZCutFace

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

open Missing
namespace Cut
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}

variable {p : I → F} {R : F}


theorem base54 (cl : ClearRect M 3 4 A B) (a : A.card=8) (b : B.card=10) :
    mass M A B ≤ 54 := by
  apply grow_face M A B (n:=7) (u:=48) a _ (by decide)
  intro x hx
  have c : (A.erase x).card=7 := by rw [card_erase_of_mem hx,a]
  have g : three (vacant M B) (A.erase x) 7 :=
    triples (sub_mass cl (erase_subset _ _) (Subset.refl _)) (by omega)
  have w := seven g c (le_of_eq b) (fun _ _ => vac_sub _ _ _)
  have q := full_sum M (A.erase x) B
  rw [c,b] at q
  omega

theorem base72min (cl : ClearRect M 4 4 A B) (a : A.card=11) (b : B.card=9)
    (h : 73 ≤ mass M A B) (x) (hx : x ∈ A) : 2 ≤ (vacant M B x).card := by
  have r := pick (m:=3) cl hx
  have c : (A.erase x).card=10 := by rw [card_erase_of_mem hx,a]
  have e := line M B x
  have d := erase_mass M A B hx
  by_contra! bad
  by_cases l : (vacant M B x).card=0
  · have w := match_rect base61 M _ _ c (show (marked M B x).card=9 by omega) r
    rw [eq_of_subset_of_card_le (mk_sub M B x) (by omega)] at w
    omega
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (vacant M B x).card by omega)
  have jB := vac_sub M B x hj
  have k : B.erase j = marked M B x := by
    have v : marked M B x ⊆ B.erase j := by
      intro i hi
      obtain ⟨ib,ik⟩ := in_mk.mp hi
      exact mem_erase.mpr ⟨fun a => (in_vac.mp hj).2 (a ▸ ik),ib⟩
    exact (eq_of_subset_of_card_le v (by rw [card_erase_of_mem jB]; omega)).symm
  have q := match_rect base55 M _ _ c (show (marked M B x).card=8 by omega) r
  rw [← k,← mass_flip M (A.erase x),erase_mass _ _ _ jB,mass_flip] at q
  have u := card_le_card (mk_sub (flipBoard M) (A.erase x) j)
  have t : marked (flipBoard M) (A.erase x) j = A.erase x :=
    eq_of_subset_of_card_le (mk_sub _ _ _) (by omega)
  have y := pick (m:=3) (turn (sub_mass cl (erase_subset x A) (Subset.refl _))) jB
  rw [t] at y
  have s := base54 y (by rw [card_erase_of_mem jB,b]) c
  have u' := erase_mass (flipBoard M) B (A.erase x) jB
  rw [mass_flip M (A.erase x) B] at u'
  omega

theorem base72 (cl : ClearRect M 4 4 A B) (a : A.card=11) (b : B.card=9) :
    mass M A B ≤ 72 := by
  by_contra! bad
  have m := base72min cl a b (by omega)
  have w := full_sum M A B
  rw [a,b] at w
  have d := avg _ A m
  rw [a] at d
  obtain ⟨T,t,size⟩ := exists_subset_card_eq
    (show 7 ≤ (A.filter fun x => (vacant M B x).card=2).card by omega)
  have s : T ⊆ A := Subset.trans t (filter_subset _ _)
  have g : four (vacant M B) T 6 := quads (sub_mass cl s (Subset.refl _)) (by omega)
  exact pairs_nine g (fun _ _ => vac_sub _ _ _) (fun _ h => (mem_filter.mp (t h)).2) size b

theorem base79 (cl : ClearRect M 4 4 A B) (a : A.card=11) (b : B.card=10) :
    mass M A B ≤ 79 := by
  by_contra! bad
  have h (x) (hx : x ∈ B) : 8 ≤ (marked (flipBoard M) A x).card := by
    have u := base72 (sub_mass cl (Subset.refl _) (erase_subset x B)) a
      (by rw [card_erase_of_mem hx,b])
    rw [← mass_flip M A (B.erase x),erase_mass _ _ _ hx,mass_flip] at u
    omega
  obtain ⟨i,hi,heavy⟩ : ∃ i ∈ A, 8 ≤ (marked M B i).card := by
    by_contra! e
    have d (i) (hi : i ∈ A) : ((marked M B i).card:ℤ) ≤ 7 := by have := e i hi;omega
    have w := sum_le_sum d
    rw [← as_sum,sum_const,nsmul_eq_mul,a] at w
    omega
  obtain ⟨P,p,c⟩ := exists_subset_card_eq heavy
  have g := sub_mass (pick (m:=3) cl hi) (Subset.refl _) p
  have m := match_rect base55 M _ _ (by rw [card_erase_of_mem hi,a]) c g
  have t : 64 ≤ mass M A P := by
    have f (x) (hx : x ∈ P) : (8:ℤ) ≤ (marked (flipBoard M) A x).card :=
      by exact_mod_cast h _ (mk_sub M B i (p hx))
    have w := sum_le_sum f
    rw [← as_sum,mass_flip,sum_const,nsmul_eq_mul,c] at w
    exact w
  rw [erase_mass _ _ _ hi] at m
  have := card_le_card (mk_sub M P i)
  omega

end Cut

end LeapsInBounds.Proofs.EdgeNeighborhood
