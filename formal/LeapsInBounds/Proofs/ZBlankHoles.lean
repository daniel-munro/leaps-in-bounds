import LeapsInBounds.Proofs.ZBlankSplit

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

namespace Missing
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}


def holes (M : Large) (i x : I) : F := adj M i \ adj M x

def heavy (M : Large) (i : I) : F := (rest i).filter fun x => common M i x = 9

@[simp] theorem mem_heavy : x ∈ heavy M i ↔ x ∈ rest i ∧ common M i x = 9 := mem_filter

theorem common_card (M : Large) (i x : I) :
    common M i x = ((adj M i ∩ adj M x).card:ℤ) := by
  rw [common,Finset.sum_boole]
  congr 2
  ext j
  simp [mem_adj]

theorem hole_count (M : Large) (i x : I) :
    ((holes M i x).card:ℤ) + common M i x = deg M i := by
  rw [common_card,← Nat.cast_add,holes,card_sdiff_add_card_inter]
  rfl

theorem inside_hole (M : Large) (i x : I) : holes M i x ⊆ adj M i := sdiff_subset

theorem holes_cover (cl : clear M 5 univ univ) (hi : deg M i = 12)
    (hx : x ∈ rest i) (hy : y ∈ rest i) (hz : z ∈ rest i) (hw : w ∈ rest i)
    (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w) :
    8 ≤ (holes M i x ∪ holes M i y ∪ holes M i z ∪ holes M i w).card := by
  by_contra! bad
  let A := holes M i x ∪ holes M i y ∪ holes M i z ∪ holes M i w
  have sub : A ⊆ adj M i :=
    union_subset (union_subset (union_subset sdiff_subset sdiff_subset) sdiff_subset) sdiff_subset
  obtain ⟨Y,a,b⟩ := exists_subset_card_eq
    (show 5 ≤ (adj M i \ A).card by
      rw [card_sdiff_of_subset sub]
      change (adj M i).card = 12 at hi
      rw [hi]
      unfold A
      omega)
  have h : ({i,x,y,z,w} : F).card = 5 := by
    have ix := Ne.symm (mem_erase.mp hx).1
    have iy := Ne.symm (mem_erase.mp hy).1
    have iz := Ne.symm (mem_erase.mp hz).1
    have iw := Ne.symm (mem_erase.mp hw).1
    simp [ix,iy,iz,iw,xy,xz,xw,yz,yw,zw]
  apply cl {i,x,y,z,w} (subset_univ _) Y (subset_univ _) h b
  intro v hv j hj
  obtain ⟨ji,jm⟩ := mem_sdiff.mp (a hj)
  simp only [A,holes,mem_union,mem_sdiff,ji,true_and,not_or,not_not] at jm
  simp only [mem_insert,mem_singleton] at hv
  apply mem_adj.mp
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ji
  · exact jm.1.1.1
  · exact jm.1.1.2
  · exact jm.1.2
  · exact jm.2

theorem common_total (hi : deg M i = 12) (h : ∀ j, 12 ≤ deg (flipBoard M) j) :
    ∑ x ∈ rest i, common M i x = 144 + S M i := by
  rw [common_sum M i h]
  have g : ∀ j, ((deg (flipBoard M) j:ℤ)-1) = 12+a (deg (flipBoard M) j) := by
    intro j
    unfold a
    omega
  simp only [g,sum_add_distrib,sum_const,nsmul_eq_mul,S,← show deg M i = (adj M i).card from rfl,hi]
  norm_num

theorem lower8 (k : ℤ) : 16*k-72 ≤ k*(k-1) := by
  by_cases h : k ≤ 8
  · nlinarith [mul_nonneg (show 0 ≤ 8-k by omega) (show 0 ≤ 9-k by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ k-8 by omega) (show 0 ≤ k-9 by omega)]

theorem exact8 (k : ℤ) (h : 16*k-72 = k*(k-1)) : k = 8 ∨ k = 9 := by
  have e : (k-8)*(k-9) = 0 := by nlinarith
  rcases mul_eq_zero.mp e with e|e <;> omega

theorem common_tight (hi : deg M i = 12) (h : ∀ j, 12 ≤ deg (flipBoard M) j)
    (e : S M i = 4) (tight : ∑ j ∈ adj M i, corners M i j = 1144)
    (hx : x ∈ rest i) : common M i x = 8 ∨ common M i x = 9 := by
  apply exact8
  apply (sum_eq_sum_iff_of_le (s:=rest i) (fun z _ => lower8 (common M i z))).mp _ x hx
  rw [← sum_corners,tight,sum_sub_distrib,←mul_sum,common_total hi h,e,sum_const,rest_card,
    nsmul_eq_mul]
  norm_num

end Missing

end LeapsInBounds.Proofs.EdgeNeighborhood
