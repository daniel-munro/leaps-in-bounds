module

public import LeapsInBounds.Proofs.ZEdgeProjection

@[expose] public section
namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

/-!
# A counting proof that 101 ones force a four by four rectangle

At 101 ones, every line has degree at least eight. The load of a row
is the sum of the excess column degrees above eight along its support.
Two lines of degree at least ten on opposite sides would force mutually
inconsistent totals. Orient so all columns have degree eight or nine.
Any seven columns common to two rows have load at most one. A row of
degree nine with load four would contain seven such columns of load at
least two, by averaging its intersections with the other eleven rows.
-/

private theorem sum_point (M : Mid) :
    (∑ i, point M i) = ∑ j, (deg (flipBoard M) j:ℤ) * ((deg (flipBoard M) j:ℤ)-8) := by
  unfold point load
  simp only [adj,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro j _
  rw [← sum_filter, sum_const,nsmul_eq_mul]
  rfl

def over (d : ℕ) : ℤ := ((d:ℤ)-8)*((d:ℤ)-9)
private theorem over_nonneg (d : ℕ) : 0 ≤ over d := by
  unfold over
  by_cases h : d ≤ 8
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

private theorem balance12 (M : Mid) :
    (∑ i, point M i) = 9*((ones M:ℤ)-96) + ∑ j, over (deg (flipBoard M) j) := by
  have r (d : ℕ) : (d:ℤ)*((d:ℤ)-8) = 9*((d:ℤ)-8)+over d := by
    unfold over
    ring
  rw [sum_point]
  simp only [r, sum_add_distrib,← mul_sum,sum_sub_distrib,degrees,count_flip]
  simp

private theorem lower12 (M : Mid) (hi : 101 ≤ ones M) : 45 ≤ ∑ i, point M i := by
  have g : 0 ≤ ∑ j, over (deg (flipBoard M) j) := sum_nonneg fun _ _ => over_nonneg _
  rw [balance12]
  omega

private theorem orient {M : Mid} (cl : clear M 4 univ univ) (hi : 101 ≤ ones M)
    (i : J) (hi' : 10 ≤ deg M i) : ∀ j, deg (flipBoard M) j ≤ 9 := by
  intro j
  by_contra! h
  have h2 : 2 ≤ over (deg (flipBoard M) j) :=
    show (2:ℤ) ≤ ((deg (flipBoard M) j:ℤ)-8)*((deg (flipBoard M) j:ℤ)-9) by
      nlinarith [mul_nonneg (show 0 ≤ (deg (flipBoard M) j:ℤ)-10 by omega)
        (show 0 ≤ (deg (flipBoard M) j:ℤ)-7 by omega)]
  have low := h2.trans (single_le_sum (s:=univ) (f:=fun j => over (deg (flipBoard M) j))
    (fun _ _ => over_nonneg _) (mem_univ j))
  have row := point_coarse cl hi
  have up := single_le_sum (s:=univ) (f:=fun i => 4-point M i)
    (fun k _ => by have := (row k).1;omega) (mem_univ i)
  rw [sum_sub_distrib, balance12, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at up
  have ex := (row i).2 hi'
  omega

private theorem diff_load {M : Mid} (h : ∀ j, deg (flipBoard M) j ≤ 9)
    {B C : Part} (sub : C ⊆ B) :
    load M B ≤ load M C + ((B.card:ℤ)-C.card) := by
  have t := sum_le_sum (s:=B \ C) (fun j _ => show ((deg (flipBoard M) j:ℤ)-8) ≤ 1 by
    have := h j
    omega)
  rw [sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset sub,
    Nat.cast_sub (card_le_card sub)] at t
  have w := sum_sdiff (f:=fun j => ((deg (flipBoard M) j:ℤ)-8)) sub
  unfold load
  rw [← w,add_comm]
  exact add_le_add_right t _

private theorem seven {M : Mid} (cl : clear M 4 univ univ)
    (i x : J) (hx : x ≠ i) (B : Part) (size : B.card = 7)
    (bi : B ⊆ adj M i) (bx : B ⊆ adj M x) : load M B ≤ 1 := by
  have cp : ({x,i}:Part).card = 2 := by simp [hx]
  have ok : ∀ y ∈ ({x,i}:Part), ∀ j ∈ B, M y j = true := by
    intro y hy j hj
    rcases mem_insert.mp hy with rfl|h
    · exact mem_adj.mp (bx hj)
    · rw [mem_singleton.mp h]
      exact mem_adj.mp (bi hj)
  have t := match_rect small_pair M (univ \ {x,i}) B
    (by rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,cp])
    size (projected cl (by omega) ok)
  rw [projected_mass ok,cp,size] at t
  unfold load
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,size]
  apply sub_le_iff_le_add.mpr
  apply (sub_le_iff_le_add.mp t).trans
  decide

theorem fine {M : Mid} (cl : clear M 4 univ univ) (hi : 101 ≤ ones M)
    (co : ∀ j, deg (flipBoard M) j ≤ 9) (i : J) :
    point M i ≤ 12-(deg M i:ℤ) := by
  have lo := degree12 cl hi i
  have hh := point_coarse cl hi i
  have a : deg M i ≤ 9 := by
    by_contra! high
    have h := hh.2 high
    have diff := diff_load co (subset_univ (adj M i))
    have all : load M univ = (ones M:ℤ)-96 := by
      unfold load
      rw [sum_sub_distrib,degrees,count_flip]
      simp
    rw [all,card_univ,Fintype.card_fin] at diff
    change _ ≤ point M i + ((12:ℕ) - (deg M i:ℤ)) at diff
    omega
  by_cases d : deg M i = 8
  · omega
  have dd : deg M i = 9 := by omega
  by_contra! bad
  have weak : ∀ x ∈ (univ \ ({i}:Part)),
      (∑ j ∈ adj M i, if M x j = true then (1:ℤ) else 0) ≤ 6 := by
    intro x hx
    rw [Finset.sum_boole]
    by_contra! hg
    have high : 7 ≤ ((adj M i).filter fun j => M x j = true).card := by omega
    obtain ⟨B,sub,size⟩ := exists_subset_card_eq high
    have bi := sub.trans (filter_subset _ _)
    have bx : B ⊆ adj M x := fun j hj => mem_adj.mpr (mem_filter.mp (sub hj)).2
    have ne : x ≠ i := by simpa using hx
    have t := seven cl i x ne B size bi bx
    have w := diff_load co bi
    change point M i ≤ load M B + ((deg M i:ℤ)-B.card) at w
    omega
  have total := sum_le_sum weak
  have sz : (univ \ ({i}:Part)).card = 11 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_singleton]
  rw [sum_const,nsmul_eq_mul,sz] at total
  change mass M (univ \ {i}) (adj M i) ≤ _ at total
  rw [project_weight] at total
  omega

private theorem side12 {M : Mid} (cl : clear M 4 univ univ) (hi : 101 ≤ ones M)
    (co : ∀ j, deg (flipBoard M) j ≤ 9) : False := by
  have q := sum_le_sum (s:=univ) (fun i _ => fine cl hi co i)
  rw [sum_sub_distrib, degrees,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at q
  have l := lower12 M hi
  omega

theorem twelve : UpperBound 12 4 100 := by
  intro M h
  by_contra! bad
  have big : 101 ≤ ones M := by omega
  have cl := free_clear h
  by_cases q : ∀ i, deg M i ≤ 9
  · exact side12 (clear_flip cl) (by rwa [count_flip]) q
  push Not at q
  obtain ⟨i,hi⟩ := q
  exact side12 cl big (orient cl big i hi)

#print axioms twelve

end LeapsInBounds.Proofs.EdgeNeighborhood
