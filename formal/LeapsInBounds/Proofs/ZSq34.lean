import LeapsInBounds.Proofs.ZFocus34

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Square34
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

abbrev I := Fin 34
abbrev Dense34 (M : Board 34) := Dense 206 M
variable {M : Board 34} {i j k : I}

def big (M : Board 34) := univ.filter fun i => deg M i = 7
def deficit (M : Board 34) (i : I) : ℤ := ↑(6-deg M i : ℕ)
def five (M : Board 34) (i : I) : ℤ := if deg M i = 5 then 1 else 0

@[simp] theorem mem_big : i ∈ big M ↔ deg M i = 7 := by simp [big]

theorem nonneg (M : Board 34) (i : I) : 0 ≤ deficit M i := Int.natCast_nonneg _

theorem stats (h : Dense34 M) :
    (big M).card ≤ 5 ∧ 2 + ∑ i, deficit M i ≤ ((big M).card:ℤ) ∧ ∑ i, five M i ≤ 1 := by
  have p := Focus34.rule19 h
  have q := Focus34.rule21 h
  have a (i : I) : ((table [0,0,0,0,0,0,0,1] (deg M i)):ℤ) =
      if deg M i = 7 then 1 else 0 := by
    have := seven h (by decide) (by decide) i
    generalize deg M i = x at *
    interval_cases x <;> decide
  have b (i : I) : ((table [0,0,0,0,0,1] (deg M i)):ℤ) = five M i := by
    have := seven h (by decide) (by decide) i
    unfold five
    generalize deg M i = x at *
    interval_cases x <;> decide
  have c (i : I) : (deg M i:ℤ) + deficit M i =
      6 + if deg M i = 7 then 1 else 0 := by
    have := seven h (by decide) (by decide) i
    unfold deficit
    split <;> omega
  have r := sum_congr (rfl : (univ : Finset I) = univ) (fun i _ => c i)
  unfold total at p q
  simp_rw [a] at p
  simp_rw [b] at q
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at p
  rw [sum_add_distrib,sum_add_distrib,degrees,← sum_filter] at r
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] at r
  have := h.large
  refine ⟨?_,?_,q⟩
  · exact_mod_cast p
  change _ + _ = _ + ((big M).card:ℤ) at r
  omega

theorem large_exists (h : Dense34 M) : (big M).Nonempty := by
  have p := (stats h).2.1
  have a := sum_nonneg (s:=univ) (fun i _ => nonneg M i)
  exact card_pos.mp (by omega)

theorem touches (h : Dense34 M) (hi : i ∈ big M) :
    ∃ j ∈ adj M i, deg (flipBoard M) j ≤ 4 := by
  by_contra! u
  have s := sum_le_sum (s:=adj M i) (f:=fun _ => (5:ℤ))
    (g:=fun j => ((deg (flipBoard M) j:ℤ)-1)+five (flipBoard M) j) (by
      intro j m
      have := u j m
      unfold five
      split <;> omega)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at s
  have a := codegree h i
  have q := (sum_le_sum_of_subset_of_nonneg (subset_univ (adj M i))
    (fun j _ _ => show 0 ≤ five (flipBoard M) j by unfold five;split <;> decide)).trans
      (stats (reverse h)).2.2
  have v : (adj M i).card = 7 := mem_big.mp hi
  omega

theorem point_exists (h : Dense34 M) : ∃ i, deg M i ≤ 4 := by
  obtain ⟨j,hj⟩ := large_exists (reverse h)
  obtain ⟨k,_,v⟩ := touches (reverse h) hj
  exact ⟨k,v⟩

theorem unique_point (h : Dense34 M) (hi : deg M i ≤ 4) (hk : deg M k ≤ 4) : i=k := by
  by_contra ne
  have s := stats h
  have a := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,k} : Finset I))
    (fun j _ _ => nonneg M j)
  rw [sum_pair ne] at a
  have pi : 2 ≤ deficit M i := by unfold deficit;omega
  have pk : 2 ≤ deficit M k := by unfold deficit;omega
  omega

theorem at_least (h : Dense34 M) : 4 ≤ (big M).card := by
  obtain ⟨i,c⟩ := point_exists h
  have u := (stats h).2.1
  have a := single_le_sum (s:=univ) (fun j _ => nonneg M j) (mem_univ i)
  have k : 2 ≤ deficit M i := by unfold deficit;omega
  omega

theorem all_seven (h : Dense34 M) (p : deg M i ≤ 4) :
    big (flipBoard M) = adj M i := by
  refine eq_of_subset_of_card_le ?_ (le_trans p (at_least (reverse h)))
  intro j mj
  obtain ⟨k,b,c⟩ := touches (reverse h) mj
  have e : k = i := unique_point h c p
  subst k
  exact mem_adj.mpr ((mem_adj (M:=flipBoard M)).mp b)

theorem small_deficit (h : Dense34 M) : ∑ i, deficit M i ≤ 2 := by
  obtain ⟨j,hj⟩ := point_exists (reverse h)
  have c : (big M).card ≤ 4 := by
    change (big (flipBoard (flipBoard M))).card ≤ 4
    rw [all_seven (reverse h) hj]
    exact hj
  have := (stats h).2.1
  omega

theorem impossible (h : Dense34 M) : False := by
  obtain ⟨i,hi⟩ := large_exists h
  obtain ⟨k,hk⟩ := point_exists h
  have sz : (adj M i).card = 7 := mem_big.mp hi
  have wi : deg M i = 7 := sz
  let w (x : I) : ℤ := 1 - (if x=k then 1 else 0)
  have pw (x : I) : 0 ≤ w x := by unfold w;split <;> decide
  have u := charge h i w pw
  have a : w i = 1 := by simp [w,show i≠k by rintro rfl;omega]
  have b : ∑ x, w x = 33 := by simp [w,sum_sub_distrib]
  rw [wi,a,b] at u
  have v (j : I) : 6 ≤ load (flipBoard M) w j + deficit (flipBoard M) j := by
    have r : load (flipBoard M) w j =
        (deg (flipBoard M) j:ℤ) - (if j ∈ adj M k then 1 else 0) := by
      simp [load,w,sum_sub_distrib,deg,mem_adj,flipBoard]
    rw [r,← all_seven h hk]
    unfold deficit
    split
    · rename_i t
      rw [mem_big.mp t]
      decide
    · omega
  have l := sum_le_sum (s:=adj M i) (fun j _ => v j)
  rw [sum_const,nsmul_eq_mul,sz,sum_add_distrib] at l
  have t := (sum_le_sum_of_subset_of_nonneg (subset_univ (adj M i))
    (fun j _ _ => nonneg (flipBoard M) j)).trans (small_deficit (reverse h))
  unfold load at u l
  omega

theorem upper : UpperBound 34 2 205 := by
  intro M h
  by_contra! bad
  exact impossible (M:=M) ⟨h,by omega⟩

#print axioms upper
end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Square34
