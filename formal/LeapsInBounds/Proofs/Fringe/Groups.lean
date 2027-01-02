import LeapsInBounds.Proofs.Fringe.Special

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Fringe38
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000


namespace CaseB
variable {M : Grid} {i j k r z : Ix} (B : CaseB M)
include B

theorem zsix (w : wt M z = 5) (e : i ∈ misses M z) :
    wt M i = 6 ∧ (near M i).card = 5 := by
  have v := B.x3 (missed_small B.full e) (B.zmiss w e)
  rw [near_size,v.2.2]
  exact ⟨v.1,rfl⟩

theorem tsix (p : Pivot M r) (e : i ∈ misses M r) : wt M i = 6 :=
  (B.x3 (missed_small B.full e) (B.rmiss p e)).1

theorem step_t (w : wt M z = 5) (p : Pivot M r) (m : i ∈ misses M r)
    (s : ¬ Disjoint (labels M i) (labels M z)) : near M i = near M r := by
  have x := B.rmiss p m
  have b := B.tsix p m
  have h : near M i ⊆ near M r := by
    intro j hj
    rcases near_iff.mp hj with rfl|e
    · exact near_of_miss m
    have u := missed_small B.full e
    have l := B.lower _ u
    by_cases a : hit M j = 4
    · have d := B.unique_four (by omega) x e (miss_comm.mp m) a (B.rfacts p).2.1
      rw [d]
      exact self_near _ _
    rcases B.either w p u (by omega) with f|f
    · have h := (B.zsix w f).1
      have t : i ≠ z := by intro c; rw [c] at b; omega
      exact False.elim (s (part_disjoint (coverAt B.good h)
        (near_of_miss (miss_comm.mp e)) (near_of_miss (miss_comm.mp f)) t))
    · exact near_of_miss f
  exact eq_of_subset_of_card_le h (by rw [B.tcard p (near_of_miss m),B.rcard p])

theorem rgroup (p : Pivot M r) (e : i ∈ near M r) (v : wt M i = 6) :
    near M r = near M i := by
  obtain ⟨z,w⟩ := B.existsZ
  obtain ⟨t,m,h⟩ := B.share w p
  have q := B.step_t w p m h
  exact group_of_two B.good (B.rfacts p).1 m q.symm (B.rcard p)
    (fun _ u _ => B.tcard p u) (fun _ _ a => B.min_near a) e v

theorem tgroup (p : Pivot M r) (m : i ∈ misses M r)
    (a : j ∈ near M i) (v : wt M j = 6) : near M i = near M j := by
  have e := B.rgroup p (near_of_miss m) (B.tsix p m)
  rw [← e] at a ⊢
  exact B.rgroup p a v

theorem zgroup (w : wt M z = 5) (m : i ∈ misses M z)
    (a : j ∈ near M i) (v : wt M j = 6) : near M i = near M j := by
  rcases near_iff.mp a with rfl|e
  · rfl
  obtain ⟨r,p⟩ := B.existsR
  obtain ⟨u,c⟩ := B.zsix w m
  have h : hit M j = 3 := by
    have l := B.lower j (by omega)
    by_contra ne
    have t := B.unique_four (by omega) (B.zmiss w m) e (miss_comm.mp m)
      (by omega) (B.zfacts w).1
    rw [t] at v
    omega
  have o : j ∈ misses M z := by
    rcases B.either w p (by omega) h with f|f
    · exact f
    have g := B.rgroup p (near_of_miss f) v
    have back : i ∈ near M r := g.symm ▸ near_of_miss (miss_comm.mp e)
    have d : i ≠ r := by
      have q := (B.rfacts p).2.1
      have t := B.zmiss w m
      intro eq; rw [eq] at t;omega
    have mr := (near_iff.mp back).resolve_left d
    exact False.elim (B.rz p w (B.unique_four (by omega) (B.zmiss w m)
      (miss_comm.mp mr) (miss_comm.mp m) (B.rfacts p).2.1 (B.zfacts w).1))
  have iz : z ≠ i := by intro d; rw [d] at w; omega
  have jz : z ≠ j := by intro d; rw [d] at w; omega
  exact triangle_same B.good u v e (B.min_near v) c (B.zsix w o).2
    (near_of_miss (miss_comm.mp m)) (near_of_miss (miss_comm.mp o)) iz jz

theorem coherent : Coherent M := by
  intro i u j e v
  have l := B.lower i (by omega)
  by_cases h : hit M i = 4
  · rcases B.types (by omega) h with a|b|c
    · omega
    · exact B.rgroup b e v
    · exact B.sgroup c e
  obtain ⟨r,p⟩ := B.existsR
  obtain ⟨z,w⟩ := B.existsZ
  rcases B.either w p (by omega) (by omega : hit M i = 3) with m|m
  · exact B.zgroup w m e v
  · exact B.tgroup p m e v

theorem sizes (u : wt M i = 6) : 4 ≤ (near M i).card := by
  have e := B.misses_eq i
  have x := B.offset_range i
  have l := B.left.rows i
  rw [near_size]
  omega
