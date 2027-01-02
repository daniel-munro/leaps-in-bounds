import LeapsInBounds.Proofs.Fringe.Sixteen

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Fringe38
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000


/-- The ordinary rows that avoid the exceptional column and meet four heavy columns. -/
def InS (M : Grid) (i : Ix) : Prop := wt M i = 6 ∧ hit M i = 4 ∧ offset M i = 0

namespace CaseB
variable {M : Grid} {i j k r z : Ix} (B : CaseB M)
include B

theorem rfacts (p : Pivot M r) :
    wt M r = 6 ∧ hit M r = 4 ∧ (misses M r).card = 4 := B.rtype p.1 p.2

theorem rz (p : Pivot M r) (v : wt M z = 5) : r ≠ z := by
  have := B.rfacts p
  intro e
  rw [e] at this
  omega

theorem zmiss (w : wt M z = 5) (e : i ∈ misses M z) : hit M i = 3 := by
  have a := B.zfacts w
  refine all_equal 3 (f := hit M) (fun j h => (B.misses_range z j h).1) ?_ i e
  rw [B.weight_on_misses,w,a.1,a.2.2]
  decide

theorem rmiss (p : Pivot M r) (e : i ∈ misses M r) : hit M i = 3 := by
  have a := B.rfacts p
  refine all_equal 3 (f := hit M) (fun j h => (B.misses_range r j h).1) ?_ i e
  rw [B.weight_on_misses,a.1,a.2.1,a.2.2]
  decide

theorem scard (p : InS M i) : (near M i).card = 4 := by
  have e := B.misses_eq i
  rw [p.1,p.2.1,p.2.2] at e
  rw [near_size]
  omega

theorem smiss (p : InS M i) (e : j ∈ misses M i) : hit M j = 4 := by
  refine all_below 4 (f := hit M) (fun j h => (B.misses_range i j h).2) ?_ j e
  have a := B.scard p
  rw [near_size] at a
  rw [B.weight_on_misses,p.1,p.2.1]
  omega

theorem types (u : wt M i < 7) (x : hit M i = 4) :
    wt M i = 5 ∨ Pivot M i ∨ InS M i := by
  have := B.offset_range i
  have v := B.left.rows i
  unfold InS Pivot
  omega

theorem sgroup (s : InS M i) (e : j ∈ near M i) : near M i = near M j := by
  rcases near_iff.mp e with rfl|m
  · rfl
  have good : InS M j := by
    rcases B.types (missed_small B.full m) (B.smiss s m) with z|r|t
    · have := B.zmiss z (miss_comm.mp m)
      exact absurd s.2.1 (by omega)
    · have := B.rmiss r (miss_comm.mp m)
      exact absurd s.2.1 (by omega)
    · exact t
  exact small_same B.good s.1 good.1 m (B.min_near good.1) (B.scard s) (B.scard good)

theorem threes (u : wt M i < 7) (x : hit M i = 3) :
    ∃ t ∈ misses M i, hit M t = 4 ∧ ∀ j ∈ misses M i, j ≠ t → hit M j = 3 := by
  obtain ⟨w,_,c⟩ := B.x3 u x
  have e : ∑ j ∈ misses M i, (-hit M j) = ((misses M i).card : ℤ)*(-3) - 1 := by
    rw [sum_neg_distrib,B.weight_on_misses,w,x,c]
    decide
  obtain ⟨t,ht,y,v⟩ := almost (-3) (f := fun j => -hit M j)
    (fun j hj => by have := B.misses_range i j hj; omega) e
  exact ⟨t,ht,by omega,fun j a b => by have := v j a b; omega⟩

theorem either (w : wt M z = 5) (p : Pivot M r) (u : wt M i < 7) (x : hit M i = 3) :
    i ∈ misses M z ∨ i ∈ misses M r := by
  obtain ⟨t,ht,y,_⟩ := B.threes u x
  rcases B.types (missed_small B.full ht) y with a|b|c
  · rw [B.uniqZ w a]
    exact .inl (miss_comm.mp ht)
  · rw [B.uniqR p b]
    exact .inr (miss_comm.mp ht)
  · have f := B.smiss c (miss_comm.mp ht)
    omega

theorem unique_four (u : wt M i < 7) (x : hit M i = 3)
    (a : j ∈ misses M i) (b : k ∈ misses M i)
    (v : hit M j = 4) (y : hit M k = 4) : j = k := by
  obtain ⟨t,_,_,other⟩ := B.threes u x
  have hj : j = t := by by_contra bad; have := other _ a bad; omega
  have hk : k = t := by by_contra bad; have := other _ b bad; omega
  exact hj.trans hk.symm

theorem rcard (p : Pivot M r) : (near M r).card = 5 := by
  rw [near_size,(B.rfacts p).2.2]

theorem tcard (p : Pivot M r) (m : i ∈ near M r) : (near M i).card = 5 := by
  rcases near_iff.mp m with rfl|e
  · exact B.rcard p
  · rw [near_size,(B.x3 (missed_small B.full e) (B.rmiss p e)).2.2]

theorem share (w : wt M z = 5) (p : Pivot M r) :
    ∃ t ∈ misses M r, ¬ Disjoint (labels M t) (labels M z) := by
  have d := B.rz p w
  have a := labels_le_one B.valid d
  have b := labels_hit M z
  rw [(B.zfacts w).1] at b
  have f : ¬ labels M z ⊆ labels M r := by
    intro bad
    rw [inter_eq_right.mpr bad] at a
    omega
  obtain ⟨c,hc,k⟩ := not_subset.mp f
  have q := coverAt B.good (B.rfacts p).1 c (label_high hc)
  obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0 < ((near M r).filter
    (fun j => c ∈ labels M j)).card)
  obtain ⟨h,v⟩ := mem_filter.mp ht
  refine ⟨t,(near_iff.mp h).resolve_left ?_,fun u => disjoint_left.mp u v hc⟩
  rintro rfl
  exact k v
