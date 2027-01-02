module

public import LeapsInBounds.Proofs.BookRamsey719.Size

@[expose] public section

/-!
# The contacts of a good vertex outside the good set
-/

namespace LeapsInBounds.Proofs.BookRamsey719

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o i j : V}

def slots (A : Graph) (o i : V) := nb A (fringe A o) i

theorem mem_slots : j ∈ slots A o i ↔ j ∈ pages A o i ∧ j ∉ good A o := by
  simp only [slots,mem_nb,fringe,mem_sdiff,mem_redNeighbors,pages,mem_redCommon]; tauto

theorem slots_sub (A : Graph) (o i : V) : slots A o i ⊆ fringe A o := nb_sub _ _ _

theorem split_pages (A : Graph) (o i : V) (f : V → ℤ) :
    (∑ j ∈ slots A o i, f j) + ∑ j ∈ nb A (good A o) i, f j = ∑ j ∈ pages A o i, f j := by
  rw [slots,nb_split]
  refine sum_sdiff ?_
  rw [← nb_pages]
  exact nb_mono (good_sub A o) _ _

variable (h : Avoiding 6 18 A) (mx : ∀ i, deg A i ≤ 23) (ho : deg A o = 23)
include h mx ho

theorem page_contacts (hi : i ∈ good A o) :
    ∑ x ∈ redNeighbors A o, contacts A (pages A o i) x = 36 := by
  obtain ⟨oi,di,qi⟩ := mem_good.mp hi
  rw [exchange h]
  have p (x) (hx : x ∈ pages A o i) : contacts A (redNeighbors A o) x = 6 :=
    (contacts_nei h o x).trans (saturated h mx oi ho di qi hx).1
  have sc : ((pages A o i).card:ℤ) = 6 := (card_redCommon h o i).trans qi
  rw [sum_congr rfl p,sum_const,nsmul_eq_mul,sc]
  rfl

omit mx ho in
theorem side_charge (hj : j ∈ redNeighbors A o) (ne : j ≠ i) (ij : A i j = 0) (u : ℤ) :
    chargeAt A o i 1 u j = phi 1 (contacts A (pages A o i) j) := by
  have jo : j ≠ o := (red_ne h (mem_redNeighbors.mp hj)).symm
  simp [chargeAt,jo,ne,pages,ij,mem_redNeighbors.mp hj]

theorem fringe_contacts (hi : i ∈ good A o) :
    (∑ j ∈ fringe A o, contacts A (pages A o i) j) ≤
      36 - 2*(good A o).card + 2*count A o i := by
  obtain ⟨oi,di,qi⟩ := mem_good.mp hi
  have per (j : V) (hj : j ∈ fringe A o) :
      2*contacts A (pages A o i) j + 4*A i j ≤ 4 + chargeAt A o i 1 5 j := by
    obtain ⟨uj,nj⟩ := mem_sdiff.mp hj
    rcases h.binary i j with e|e
    · rw [side_charge h uj (show j ≠ i from fun z => nj (z.symm ▸ hi)) e 5,e]
      have g := phi_nn 2 (contacts A (pages A o i) j)
      unfold phi at *
      linarith only [g]
    have pj := mem_redCommon.mpr ⟨mem_redNeighbors.mp uj,e⟩
    have z : contacts A (pages A o i) j = 0 :=
      sum_eq_zero fun _ hx => independent h mx oi ho di qi pj hx
    rw [e,z]
    linarith only [charge_nn A o i 1 5 j]
  have z := sum_le_sum per
  have ct : (∑ j ∈ fringe A o, A i j) = 6-count A o i :=
    (nb_card h _ i).symm.trans (fringe_degree h hi)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,ct,sum_const,nsmul_eq_mul,
      fringe_card h ho] at z
  have c : ∑ j ∈ fringe A o, chargeAt A o i 1 5 j ≤ fine A o i 1 5 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => charge_nn A o i 1 5 j
  have := (fine_bounds h mx oi ho di qi).2.2
  linarith! only [z, c, this]

theorem local_max (hi : i ∈ good A o) : count A o i ≤ 4 := by
  have lo := fringe_contacts h mx ho hi
  have eq := split_set A o (contacts A (pages A o i))
  rw [page_contacts h mx ho hi,exchange h (good A o)] at eq
  have z := split_pages A o i (count A o)
  rw [nb_sum h] at z
  have th := dist_budget h mx ho hi
  have c : ∑ j ∈ slots A o i, count A o j ≤ (6-count A o i)*6 := by
    have r := sum_le_sum (s:=slots A o i) fun j hj =>
      local_degree h (sdiff_subset (slots_sub A o i hj))
    have sc : ((slots A o i).card:ℤ) = 6-count A o i := fringe_degree h hi
    rwa [sum_const,nsmul_eq_mul,sc] at r
  have w := weak_degree h mx ho hi
  change _ + ∑ j ∈ pages A o i, count A o j = 36 at eq
  by_contra! larger
  have : 5 ≤ count A o i := by omega
  linarith! only [lo,eq,z,th,c,w,this]

theorem three_fine (hi : i ∈ good A o) (di : count A o i = 3) : fine A o i 1 4 = 0 := by
  obtain ⟨oi,ti,qi⟩ := mem_good.mp hi
  have a := (fine_bounds h mx oi ho ti qi).2.1
  have z := (count_range h mx ho hi).2.2
  have := fine_nn A o i 1 4
  omega

theorem three_side (hi : i ∈ good A o) (di : count A o i = 3)
    (hj : j ∈ redNeighbors A o) (ne : j ≠ i) (ij : A i j = 0) :
    1 ≤ contacts A (pages A o i) j ∧ contacts A (pages A o i) j ≤ 2 := by
  have u : chargeAt A o i 1 4 j ≤ fine A o i 1 4 :=
    single_le_sum (f:=chargeAt A o i 1 4) (fun x _ => charge_nn A o i 1 4 x) (mem_univ j)
  rw [side_charge h hj ne ij 4, three_fine h mx ho hi di] at u
  unfold phi at u
  constructor <;> by_contra! p <;> nlinarith
end LeapsInBounds.Proofs.BookRamsey719
