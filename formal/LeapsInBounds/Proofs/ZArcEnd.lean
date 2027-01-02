import LeapsInBounds.Proofs.ZArcStats
import LeapsInBounds.Proofs.ZArcPack

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz Missing Thirteen
namespace Record
namespace Apex
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}

variable {p : I → F} {R : F} {φ : ℕ → I} {L J : List ℕ}

open Cut

theorem projected_seven (h : Dense M)
    (pos : ∀ i, 0 ≤ off (flipBoard M) i)
    (a : A.card=14) (incl : A ⊆ marked M univ i) :
    SevenApart (vacant M A) (univ.erase i) := by
  intro x hx y hy xy
  have xi := (mem_erase.mp hx).1
  have yi := (mem_erase.mp hy).1
  by_contra! bad
  obtain ⟨P,e,b⟩ := exists_subset_card_eq
    (show 8 ≤ (A \ (vacant M A x ∪ vacant M A y)).card by
      have := card_sdiff_add_card_inter A (vacant M A x ∪ vacant M A y)
      have := card_le_card (inter_subset_right (s₁:=A)
        (s₂:=vacant M A x ∪ vacant M A y))
      omega)
  have u := triple_net h xy xi yi b (by
    intro j hj
    obtain ⟨ja,ne⟩ := mem_sdiff.mp (e hj)
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro l
    rcases mem_union.mp l with l|l
    · apply ne
      rcases mem_union.mp l with g|g
      · exact mem_union_left _ (in_vac.mpr ⟨ja,in_gapAt.mp g⟩)
      · exact mem_union_right _ (in_vac.mpr ⟨ja,in_gapAt.mp g⟩)
    · exact (in_gapAt.mp l) (in_mk.mp (incl ja)).2)
  have c : 0 ≤ net (flipBoard M) P := sum_nonneg fun j _ => pos j
  omega

theorem low_opposite (h : Dense M) : ∃ j, off (flipBoard M) j = -1 := by
  by_contra! bad
  have pos (i : I) : 0 ≤ off (flipBoard M) i := by
    have := bad i
    have := off_min (swap_dense h) i
    omega
  obtain ⟨i,hi⟩ := some_rich h
  obtain ⟨A,e,a⟩ := exists_subset_card_eq (show 14 ≤ (marked M univ i).card by
    have u := in_rich.mp hi
    unfold off at u
    omega)
  have p : 0 ≤ net (flipBoard M) A := sum_nonneg (fun j _ => pos j)
  rw [net_mass,mass_flip,a] at p
  have r : marked M A i = A := by
    ext j
    exact ⟨fun t => mk_sub _ _ _ t,fun t => in_mk.mpr ⟨t,(in_mk.mp (e t)).2⟩⟩
  have d : (univ.erase i).card=17 := by rw [card_erase_of_mem (mem_univ _)];decide
  have k := full_sum M (univ.erase i) A
  rw [erase_mass _ _ _ (mem_univ i),r,d,a] at k
  exact pack14 (fun _ _ => vac_sub _ _ _) (projected_seven h pos a e) d a (by omega)


/-- If a degree-12 row meets a column of degree at least 13, omit the
row before applying the rectangular bound to that column. -/
theorem fan_drop (h : Dense M) (l : off M i = -1)
    (t : i ∈ marked (flipBoard M) univ j)
    (v : 13 ≤ (marked (flipBoard M) univ j).card) :
    net M (marked (flipBoard M) univ j) ≤ 0 := by
  let B := marked (flipBoard M) univ j
  have q : (B.erase i).card = B.card-1 := card_erase_of_mem t
  have w : 12 ≤ (B.erase i).card := by rw [q];exact Nat.le_sub_one_of_lt v
  obtain ⟨c,m⟩ := restrict_full (swap_dense h) (A:=B.erase i) (D:={j}) (n:=4)
    (by
      intro u hu x hx
      rw [mem_singleton.mp hu]
      exact (in_mk.mp (mem_erase.mp hx).2).2)
    (by rw [card_singleton])
  have a := long_grow h.cap c
    (by rw [card_sdiff_of_subset (subset_univ _),card_singleton];decide) w
  rw [m,card_singleton] at a
  have b : net M (B.erase i) ≤ 1 := by
    change net M (B.erase i) + (13-((1:ℕ):ℤ))*(B.erase i).card ≤ _ at a
    omega
  change net M B ≤ 0
  change i ∈ B at t
  unfold net at b ⊢
  rw [←sum_erase_add _ _ t,l]
  omega

theorem impossible_dense (h : Dense M) : False := by
  obtain ⟨i,l⟩ := low_opposite (swap_dense h)
  change off M i = -1 at l
  have degree : (marked M univ i).card = 12 := by unfold off at l;omega
  have a (j : I) (_ : j ∈ (univ : F)) :
      net M (marked (flipBoard M) univ j) + (if j ∈ marked M univ i then (1:ℤ) else 0) ≤
      1 + off (flipBoard M) j * off (flipBoard M) j := by
    have := fan_one h j
    have u := mul_self_nonneg (off (flipBoard M) j)
    split
    next m =>
      by_cases e : off (flipBoard M) j = -1
      · rw [e];omega
      · have d := off_min (swap_dense h) j
        have v : 13 ≤ (marked (flipBoard M) univ j).card := by unfold off at e d;omega
        have := fan_drop h l (j:=j) (in_mk.mpr ⟨mem_univ _,(in_mk.mp m).2⟩) v
        omega
    next => omega
  have r := sum_le_sum a
  rw [sum_add_distrib,fanNet,(stats h).1,sum_boole,filter_mem_eq_inter,univ_inter,degree,
    sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,←energy] at r
  have : 0 ≤ energy M := sum_nonneg (fun _ _ => mul_self_nonneg _)
  have := (stats (swap_dense h)).2
  omega

theorem upper_with_cap (cap : LongCap) : UpperBound 18 5 234 := by
  intro M a
  by_contra! b
  apply impossible_dense (M:=M)
  refine ⟨cap,is_rect (free_clear a),?_⟩
  rw [←count_mass]
  omega

end Apex
end Record

end LeapsInBounds.Proofs.EdgeNeighborhood
