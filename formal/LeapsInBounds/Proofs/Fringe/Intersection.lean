import LeapsInBounds.Proofs.Fringe.Profiles

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Fringe38
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000


variable {M : Grid} {i j k : Ix}

theorem meet_two (e : j ∈ misses M i) : 2 ≤ (near M i ∩ near M j).card := by
  have a := near_of_miss e
  have b := near_comm.mp a
  have d := (miss_iff.mp e).1
  have h : ({j,i} : IdxSet) ⊆ near M i ∩ near M j := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl <;> simp [*]
  simpa [d] using card_le_card h

theorem meet_three (e : j ∈ misses M i) (u : k ∈ near M i) (v : k ∈ near M j)
    (ki : k ≠ i) (kj : k ≠ j) : 3 ≤ (near M i ∩ near M j).card := by
  have a := near_of_miss e
  have b := near_comm.mp a
  have d := (miss_iff.mp e).1
  have h : ({k,j,i} : IdxSet) ⊆ near M i ∩ near M j := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> simp [*]
  simpa [ki,kj,d] using card_le_card h

theorem small_same (G : Good M) (a : wt M i = 6) (b : wt M j = 6)
    (e : j ∈ misses M i) (minj : ∀ t ∈ near M j, 3 ≤ hit M t)
    (s : (near M i).card = 4) (t : (near M j).card = 4) : near M i = near M j := by
  have h := meet_two e
  have v := card_sdiff_add_card_inter (near M i) (near M j)
  exact same_parts G a b minj (by omega) (s.trans t.symm)

theorem triangle_same (G : Good M) (a : wt M i = 6) (b : wt M j = 6)
    (e : j ∈ misses M i) (minj : ∀ t ∈ near M j, 3 ≤ hit M t)
    (s : (near M i).card = 5) (t : (near M j).card = 5)
    (u : k ∈ near M i) (v : k ∈ near M j) (ki : k ≠ i) (kj : k ≠ j) :
    near M i = near M j := by
  have h := meet_three e u v ki kj
  have l := card_sdiff_add_card_inter (near M i) (near M j)
  exact same_parts G a b minj (by omega) (s.trans t.symm)

theorem near_minimum (G : Good M) (a : wt M i = 6) (b : wt M j = 6)
    (pos : ∀ t ∈ near M j, 0 < hit M t)
    (h : near M i ⊆ near M j) : near M i = near M j := by
  apply eq_of_subset_of_card_le h
  by_contra! bad
  have x := card_le_card h
  have ne : (near M j \ near M i).Nonempty := by
    rw [← card_pos,card_sdiff_of_subset h]; omega
  have p := sum_pos (s := near M j \ near M i)
    (fun t ht => pos t (mem_sdiff.mp ht).1) ne
  have e := sum_sdiff (f := hit M) h
  rw [near_load G a,near_load G b] at e
  omega

theorem group_of_two (G : Good M) (a : wt M i = 6) (h : j ∈ misses M i)
    (same : near M i = near M j) (s : (near M i).card = 5)
    (m : ∀ z ∈ near M i, wt M z = 6 → (near M z).card = 5)
    (l : ∀ z ∈ near M i, wt M z = 6 → ∀ t ∈ near M z, 3 ≤ hit M t)
    (p : k ∈ near M i) (w : wt M k = 6) : near M i = near M k := by
  by_cases e : k = i
  · rw [e]
  by_cases f : k = j
  · rw [f,same]
  have miss := (near_iff.mp p).resolve_left e
  have r : j ∈ near M k := near_comm.mp (same ▸ p)
  exact triangle_same G a w miss (l _ p w) s (m _ p w)
    (near_of_miss h) r (miss_iff.mp h).1 (Ne.symm f)
