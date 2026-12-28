import LeapsInBounds.Proofs.Geo.LocalDemand

/-! A shortcut for the equality rule. Removing the triples covered by
the forced seven-set can lower demand by at most six if one of its
vertices still has a closed neighborhood of size at least eight. -/
namespace C1584.LocalDemand
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {U : Finset (Finset V)}

theorem shortTie {v w : V} (lo : 21 ≤ demand U) (seven : (hood U v).card = 7)
    (mem : w ∈ hood U v) (large : 8 ≤ (hood (remaining U v) w).card) :
    rejects U 3 := by
  rcases lo.eq_or_lt with eq|lt
  · refine Or.inr ⟨eq.symm,v,seven,?_⟩
    let F := (hood U v).erase w
    let R := remaining U v
    have bound (y : V) : cost U y ≤ cost R y + if y ∈ F then 1 else 0 := by
      by_cases hy : y = w
      · subst y
        change 8 ≤ (hood R w).card at large
        unfold cost
        split_ifs <;> omega
      by_cases hy' : y ∈ hood U v
      · rw [ite_eq_left (show y ∈ F from mem_erase.mpr ⟨hy,hy'⟩)]
        by_cases zero : (hood R y).card = 0
        · have sub : hood U y ⊆ hood U v := by
            intro u hu
            by_contra outside
            obtain ⟨t,ht,hut⟩ := mem_biUnion.mp hu
            obtain ⟨ht,yt⟩ := mem_filter.mp ht
            have htR : t ∈ R := mem_filter.mpr ⟨ht,fun h => outside (h hut)⟩
            have hit : u ∈ hood R y := mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨htR,yt⟩,hut⟩
            rw [card_eq_zero.mp zero] at hit
            exact notMem_empty _ hit
          have := card_le_card sub
          unfold cost
          split_ifs <;> omega
        unfold cost
        split_ifs <;> omega
      have same : R.filter (fun t => y ∈ t) = U.filter (fun t => y ∈ t) := by
        ext t
        simp only [R,remaining,mem_filter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun s => hy' (s h.2)⟩,h.2⟩⟩
      simp only [cost,hood,same]
      exact Nat.le_add_right _ _
    have sum := sum_le_sum (s := univ) fun y _ => bound y
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
      sum_const] at sum
    simp at sum
    have small : F.card = 6 := by unfold F; rw [card_erase_of_mem mem,seven]
    change demand U ≤ demand (remaining U v) + F.card at sum
    omega
  exact Or.inl lt

end C1584.LocalDemand
