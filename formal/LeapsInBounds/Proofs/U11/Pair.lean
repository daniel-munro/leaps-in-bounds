module

public import LeapsInBounds.Proofs.U11.Common

@[expose] public section
namespace LeapsInBounds.Proofs.U11
open Finset LeapsInBounds.UnitDistance LeapsInBounds.Proofs.U10

/-- Weighting the incidences by the number of neighbours on the other side
counts ordered pairs with a common neighbour, including the diagonal. -/
private theorem square_count (H L : Finset Plane) :
    (∑ x ∈ H, ∑ y ∈ H, (near y (near x L)).card) =
      ∑ z ∈ L, (near z H).card * (near z H).card := by
  classical
  calc
    _ = ∑ x ∈ H, ∑ z ∈ near x L, (near z H).card := by
      exact sum_congr rfl fun x _ => cross_sum H (near x L)
    _ = ∑ z ∈ L, ∑ x ∈ H, if dist x z = 1 then (near z H).card else 0 := by
      simp only [near, sum_filter]
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro z _
      simp only [dist_comm _ z, ← sum_filter, sum_const, smul_eq_mul, near]

private theorem four_high {s : Finset Plane} (hs : s.card = 11)
    (he : 24 ≤ unitPairs s) (hl : LocalBound s) :
    ∃ H ⊆ s, H.card = 4 ∧ ∀ x ∈ H, (near x s).card = 5 := by
  classical
  let T := s.filter (fun x => 5 ≤ (near x s).card)
  have size := degree_sum s
  have bound : (∑ x ∈ s, (near x s).card) ≤
      ∑ x ∈ s, (4 + if 5 ≤ (near x s).card then 1 else 0) := by
    apply sum_le_sum
    intro x hx
    split_ifs with h
    · exact (hl x hx h).1.le
    · omega
  have count : (∑ x ∈ s, if 5 ≤ (near x s).card then 1 else 0) = T.card := by
    simp only [T, card_filter]
  rw [sum_add_distrib, count] at bound
  simp only [sum_const, nsmul_eq_mul, hs] at bound
  obtain ⟨H, sub, hH⟩ := exists_subset_card_eq (show 4 ≤ T.card by omega)
  exact ⟨H, sub.trans (filter_subset _ _), hH, fun x hx =>
    (hl x (mem_filter.mp (sub hx)).1 (mem_filter.mp (sub hx)).2).1⟩

private theorem one_partner {s H : Finset Plane} (sub : H ⊆ s)
    (high : ∀ x ∈ H, (near x s).card = 5) (hm : ∀ x ∈ s, 4 ≤ (near x s).card)
    (hl : LocalBound s) {x : Plane} (hx : x ∈ H) : (near x H).card ≤ 1 := by
  classical
  have localBound := (hl x (sub hx) (high x hx).ge).2.2.1
  have lower : (∑ y ∈ near x s, (4 + if y ∈ H then 1 else 0)) ≤
      ∑ y ∈ near x s, (near y s).card := by
    apply sum_le_sum
    intro y hy
    split_ifs with h
    · exact (high y h).ge
    · simpa using hm y (near_subset x s hy)
  have filter_eq : (near x s).filter (· ∈ H) = near x H := by
    ext y
    simp only [mem_filter, mem_near]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨sub h.1,h.2⟩,h.1⟩⟩
  have count : (∑ y ∈ near x s, if y ∈ H then 1 else 0) = (near x H).card := by
    rw [← filter_eq, card_filter]
  rw [sum_add_distrib, count] at lower
  simp only [sum_const, nsmul_eq_mul, high x hx] at lower
  omega

private theorem row_bound {s H L : Finset Plane} (size : H.card = 4) (sub : L ⊆ s)
    {x : Plane} (hx : x ∈ H)
    (missing : ∀ y ∈ H, dist x y = 1 → (near y (near x s)).card ≠ 2) :
    (∑ y ∈ H, (near y (near x L)).card) + (near x H).card ≤ (near x L).card + 6 := by
  classical
  let f := fun y => (near y (near x L)).card
  let e := fun y => if dist x y = 1 then 1 else 0
  have off : ∀ y ∈ H.erase x, f y + e y ≤ 2 := by
    intro y hy
    obtain ⟨ne, mem⟩ := mem_erase.mp hy
    have cap := common_bound (o := x) (x := y) (n := near x s) ne
      (fun z hz => (dist_comm _ _).trans (mem_near.mp hz).2)
    have incl : near y (near x L) ⊆ near y (near x s) := by
      intro z h
      obtain ⟨zx,zy⟩ := mem_near.mp h
      exact mem_near.mpr ⟨mem_near.mpr ⟨sub (mem_near.mp zx).1, (mem_near.mp zx).2⟩,zy⟩
    have le : f y ≤ (near y (near x s)).card := card_le_card incl
    by_cases h : dist x y = 1
    · have lt := missing y mem h
      simp only [e, ite_eq_left h]
      omega
    · simpa [e,h] using le.trans cap
  have sumOff := sum_le_sum off
  rw [sum_add_distrib] at sumOff
  simp only [sum_const, nsmul_eq_mul, card_erase_of_mem hx, size] at sumOff
  have cntE : ∑ y ∈ H, e y = (near x H).card := by simp only [e, near, card_filter]
  have ex : e x = 0 := by simp [e]
  have sumE := sum_erase_add H e hx
  rw [cntE, ex, add_zero] at sumE
  have diag : near x (near x L) = near x L := by ext z; simp
  have fx : f x = (near x L).card := congrArg card diag
  have sumF := sum_erase_add H f hx
  rw [fx] at sumF
  change (∑ y ∈ H, f y) + (near x H).card ≤ (near x L).card + 6
  omega

/-- Some adjacent pair of high vertices has both of its possible common neighbours. -/
theorem find_pair {s : Finset Plane} (hs : s.card = 11) (he : 24 ≤ unitPairs s)
    (hm : ∀ x ∈ s, 4 ≤ (near x s).card) (hl : LocalBound s) :
    ∃ a ∈ s, ∃ b ∈ s, 5 ≤ (near a s).card ∧ 5 ≤ (near b s).card ∧
      dist a b = 1 ∧ (near b (near a s)).card = 2 := by
  classical
  by_contra no
  obtain ⟨H,sub,hH,high⟩ := four_high hs he hl
  let L := s \ H
  have subL : L ⊆ s := sdiff_subset
  have part : H ∪ L = s := by
    ext z
    by_cases hz : z ∈ H
    · simp [hz,sub hz]
    · simp [L,hz]
  have hd : Disjoint H L := disjoint_left.mpr fun _ h hl' => (mem_sdiff.mp hl').2 h
  have hL : L.card = 7 := by
    change (s \ H).card = 7
    rw [card_sdiff_of_subset sub, hs, hH]
  have total : (∑ x ∈ H, (near x H).card) + (∑ x ∈ H, (near x L).card) = 20 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ H, 5 := sum_congr rfl fun x hx => by
        rw [← near_union x hd, part, high x hx]
      _ = 20 := by simp [hH]
  have partners : (∑ x ∈ H, (near x H).card) ≤ ∑ _ ∈ H, 1 :=
    sum_le_sum fun _ hx => one_partner sub high hm hl hx
  simp only [sum_const, nsmul_eq_mul, hH] at partners
  have upper : (∑ x ∈ H, ((∑ y ∈ H, (near y (near x L)).card) + (near x H).card)) ≤
      ∑ x ∈ H, ((near x L).card + 6) := by
    apply sum_le_sum
    intro x hx
    apply row_bound hH subL hx
    intro y hy edge eq
    exact no ⟨x,sub hx,y,sub hy,(high x hx).ge,(high y hy).ge,edge,eq⟩
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hH, square_count H L] at upper
  have lower : (∑ z ∈ L, 5 * (near z H).card) ≤
      ∑ z ∈ L, ((near z H).card * (near z H).card + 6) := by
    apply sum_le_sum
    intro z _
    have bound := card_le_card (near_subset z H)
    rw [hH] at bound
    have cases : (near z H).card = 0 ∨ (near z H).card = 1 ∨ (near z H).card = 2 ∨
        (near z H).card = 3 ∨ (near z H).card = 4 := by omega
    rcases cases with h | h | h | h | h <;> rw [h] <;> decide
  rw [← mul_sum, ← cross_sum H L, sum_add_distrib] at lower
  simp only [sum_const, nsmul_eq_mul, hL] at lower
  omega

end LeapsInBounds.Proofs.U11
