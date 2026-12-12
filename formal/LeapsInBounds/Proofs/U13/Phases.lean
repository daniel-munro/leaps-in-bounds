module

public import LeapsInBounds.Proofs.U13.Classes
public import LeapsInBounds.Proofs.U13.Geometry
import all LeapsInBounds.Proofs.U10.High

namespace LeapsInBounds.Proofs.U13
open Finset LeapsInBounds.UnitDistance LeapsInBounds.Proofs.U10
open Classical

private theorem phase_classes {o a b : Plane} {n : Finset Plane}
    (hn : ∀ x ∈ n, dist x o = 1) (hs : n.card = 5) (hr : unitPairs n = 3)
    (ha : a ∈ n) (hb : b ∈ n) (hab : phase o a ≠ phase o b) :
    ∃ p q : Finset Plane, p ∪ q = n ∧ Disjoint p q ∧
      unitPairs p + 1 = p.card ∧ unitPairs q + 1 = q.card ∧
      (∀ x ∈ p, phase o x = phase o a) ∧ (∀ x ∈ q, phase o x = phase o b) := by
  let p := n.filter (fun x => phase o x = phase o a)
  let q := n \ p
  have hp : p ⊆ n := filter_subset _ _
  have hq : q ⊆ n := sdiff_subset
  have hm {x : Plane} : x ∈ p ↔ x ∈ n ∧ phase o x = phase o a := by simp [p]
  have hqmem {x : Plane} : x ∈ q ↔ x ∈ n ∧ x ∉ p := mem_sdiff
  have hap : a ∈ p := hm.mpr ⟨ha,rfl⟩
  have hbq : b ∈ q := hqmem.mpr ⟨hb,fun h => hab (hm.mp h).2.symm⟩
  have dis : Disjoint p q := disjoint_left.mpr fun _ h h' => (hqmem.mp h').2 h
  have part : p ∪ q = n := by
    rw [union_comm]; exact sdiff_union_of_subset hp
  have size_partition : p.card + q.card = n.card := by
    rw [← card_union_of_disjoint dis,part]
  have pp := card_pos.mpr (show p.Nonempty from ⟨a,hap⟩)
  have qp := card_pos.mpr (show q.Nonempty from ⟨b,hbq⟩)
  have fp := circle_bound (fun x hx => hn x (hp hx)) ⟨a,hap⟩ (by omega : p.card ≤ 5)
  have fq := circle_bound (fun x hx => hn x (hq hx)) ⟨b,hbq⟩ (by omega : q.card ≤ 5)
  have within_p (x : Plane) (hx : x ∈ p) : near x n = near x p := by
    ext y
    simp only [mem_near]
    constructor
    · rintro ⟨hy,e⟩
      exact ⟨hm.mpr ⟨hy,(phase_edge (hn x (hp hx)) (hn y hy) e).symm.trans (hm.mp hx).2⟩,e⟩
    · rintro ⟨hy,e⟩; exact ⟨hp hy,e⟩
  have within_q (x : Plane) (hx : x ∈ q) : near x n = near x q := by
    ext y
    simp only [mem_near]
    constructor
    · rintro ⟨hy,e⟩
      refine ⟨hqmem.mpr ⟨hy,fun h => (hqmem.mp hx).2 (hm.mpr ⟨hq hx,?_⟩)⟩,e⟩
      exact (phase_edge (hn x (hq hx)) (hn y hy) e).trans (hm.mp h).2
    · rintro ⟨hy,e⟩; exact ⟨hq hy,e⟩
  have sums : (∑ x ∈ n, (near x n).card) =
      (∑ x ∈ p, (near x p).card) + ∑ x ∈ q, (near x q).card := by
    calc
      _ = ∑ x ∈ p ∪ q, (near x n).card := by rw [part]
      _ = _ := by
        rw [sum_union dis]
        exact congrArg₂ (· + ·)
          (sum_congr rfl fun x hx => congrArg Finset.card (within_p x hx))
          (sum_congr rfl fun x hx => congrArg Finset.card (within_q x hx))
  simp only [degree_sum] at sums

  have ep : unitPairs p + 1 = p.card := by omega
  have eq : unitPairs q + 1 = q.card := by omega
  refine ⟨p,q,part,dis,ep,eq,fun _ hx => (hm.mp hx).2,?_⟩
  intro x hx
  by_contra e
  have bound := U10.split_phase_bound (fun z hz => hn z (hq hz))
    (show q.card ≤ 6 by omega) hx hbq e
  omega

private theorem two_contacts {s : Finset Plane} {o x : Plane} (hx : x ∈ doubles s o) :
    ∃ a b, a ∈ near x (near o s) ∧ b ∈ near x (near o s) ∧ a ≠ b := by
  have size := (mem_doubles.mp hx).2
  exact one_lt_card_iff.mp (by omega)

/-- A double has exactly two ring contacts and there is at most one exterior
point outside the doubles. The centre is not a neighbour. -/
private theorem double_degree {s : Finset Plane} {o : Plane} (h : Good s o)
    (hd : 6 ≤ (doubles s o).card) {x : Plane} (hx : x ∈ doubles s o) :
    (near x s).card ≤ (near x (doubles s o)).card + 3 := by
  let n := near o s
  let d := doubles s o
  let t := outside s o
  let u := t \ d
  have ds : d ⊆ t := filter_subset _ _
  have ns : n ⊆ s.erase o := by
    intro z hz
    exact mem_erase.mpr ⟨fun e => not_self_near o s (show o ∈ n from e ▸ hz),near_subset o s hz⟩
  have tc : t.card = 7 := by
    change (s.erase o \ n).card = 7
    rw [card_sdiff_of_subset ns,card_erase_of_mem h.center,h.size,show n.card = 5 from h.five]
  have few : u.card ≤ 1 := by
    change (t \ d).card ≤ 1
    rw [card_sdiff_of_subset ds,tc]
    change 6 ≤ d.card at hd
    omega
  have xt := mem_outside.mp (mem_doubles.mp hx).1
  have sub : near x s ⊆ near x n ∪ near x d ∪ u := by
    intro z hz
    obtain ⟨zs,xz⟩ := mem_near.mp hz
    by_cases zn : z ∈ n
    · exact mem_union_left _ (mem_union_left _ (mem_near.mpr ⟨zn,xz⟩))
    by_cases zd : z ∈ d
    · exact mem_union_left _ (mem_union_right _ (mem_near.mpr ⟨zd,xz⟩))
    apply mem_union_right
    apply mem_sdiff.mpr
    refine ⟨mem_outside.mpr ⟨⟨?_,zs⟩,?_⟩,zd⟩
    · rintro rfl
      exact xt.2 ((dist_comm _ _).trans xz)
    · exact fun oz => zn (mem_near.mpr ⟨zs,oz⟩)
  have size := (mem_doubles.mp hx).2
  change (near x n).card = 2 at size
  have one := card_le_card sub
  have two := card_union_le (near x n) (near x d)
  have three := card_union_le (near x n ∪ near x d) u
  change (near x s).card ≤ (near x d).card + 3
  omega

private theorem double_neighbour {s : Finset Plane} {o : Plane} (h : Good s o)
    (hd : 6 ≤ (doubles s o).card) {x : Plane} (hx : x ∈ doubles s o) :
    ∃ y ∈ doubles s o, dist x y = 1 := by
  have ub := double_degree h hd hx
  have lb := h.lower x (mem_outside.mp (mem_doubles.mp hx).1).1.2
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < (near x (doubles s o)).card)
  exact ⟨y,(mem_near.mp hy).1,(mem_near.mp hy).2⟩

private theorem distinct_phases {s : Finset Plane} {o : Plane} (h : Good s o)
    (hd : 6 ≤ (doubles s o).card) :
    ∃ a ∈ near o s, ∃ b ∈ near o s, phase o a ≠ phase o b := by
  by_contra! same
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (doubles s o).card)
  obtain ⟨y,hy,xy⟩ := double_neighbour h hd hx
  obtain ⟨a,b,ha,hb,ab⟩ := two_contacts hx
  obtain ⟨c,_,hc,_,_⟩ := two_contacts hy
  have px : Pure s o x := ⟨a,ha,b,hb,ab,same a (mem_near.mp ha).1 b (mem_near.mp hb).1⟩
  exact adjacent_pure hx hy px xy hc a ha (same c (mem_near.mp hc).1 a (mem_near.mp ha).1)

private theorem pure_impossible {s : Finset Plane} {o a b : Plane} (h : Good s o)
    (hd : 6 ≤ (doubles s o).card)
    (which : ∀ x ∈ near o s, phase o x = phase o a ∨ phase o x = phase o b) :
    ∀ x ∈ doubles s o, ¬ Pure s o x := by
  have opposite {p u v : Plane} (hp : p ∈ near o s) (hu : u ∈ near o s) (hv : v ∈ near o s)
      (up : phase o u ≠ phase o p) (vp : phase o v ≠ phase o p) :
      phase o u = phase o v := by
    rcases which p hp with hp | hp <;> rcases which u hu with hu | hu <;>
      rcases which v hv with hv | hv <;> grind
  have neighbour_pure {x y : Plane} (hx : x ∈ doubles s o) (px : Pure s o x)
      (hy : y ∈ doubles s o) (xy : dist x y = 1) : Pure s o y := by
    obtain ⟨p,_,hp,_,_⟩ := two_contacts hx
    obtain ⟨u,v,hu,hv,uv⟩ := two_contacts hy
    refine ⟨u,hu,v,hv,uv,opposite (mem_near.mp hp).1 (mem_near.mp hu).1 (mem_near.mp hv).1 ?_ ?_⟩
    · exact adjacent_pure hx hy px xy hu p hp
    · exact adjacent_pure hx hy px xy hv p hp
  have low {x : Plane} (hx : x ∈ doubles s o) (px : Pure s o x) : (near x s).card = 4 := by
    have cap : (near x (doubles s o)).card ≤ 1 := by
      apply card_le_one.mpr
      intro y hy z hz
      by_contra yz
      obtain ⟨hy,xy⟩ := mem_near.mp hy
      obtain ⟨hz,xz⟩ := mem_near.mp hz
      have py := neighbour_pure hx px hy xy
      have pz := neighbour_pure hx px hz xz
      obtain ⟨p,_,hp,_,_⟩ := two_contacts hx
      obtain ⟨u,_,hu,_,_⟩ := two_contacts hy
      obtain ⟨v,_,hv,_,_⟩ := two_contacts hz
      exact pure_fork hx hy hz px py pz xy xz yz hu hv
        (opposite (mem_near.mp hp).1 (mem_near.mp hu).1 (mem_near.mp hv).1
          (adjacent_pure hx hy px xy hu p hp) (adjacent_pure hx hz px xz hv p hp))
    have lb := h.lower x (mem_outside.mp (mem_doubles.mp hx).1).1.2
    have ub := double_degree h hd hx
    omega
  intro x hx px
  obtain ⟨y,hy,xy⟩ := double_neighbour h hd hx
  exact h.independent x (mem_outside.mp (mem_doubles.mp hx).1).1.2
    y (mem_outside.mp (mem_doubles.mp hy).1).1.2 (low hx px) (low hy (neighbour_pure hx px hy xy)) xy

public theorem split_exists {s : Finset Plane} {o : Plane} (h : Good s o)
    (hr : unitPairs (near o s) = 3) (hd : 6 ≤ (doubles s o).card) :
    ∃ a b, Split s o a b := by
  obtain ⟨a,ha,b,hb,ab⟩ := distinct_phases h hd
  obtain ⟨p,q,part,apart,ep,eq,sp,sq⟩ := phase_classes
    (fun z hz => (dist_comm _ _).trans (mem_near.mp hz).2) h.five hr ha hb ab
  have which (z : Plane) (hz : z ∈ near o s) : phase o z = phase o a ∨ phase o z = phase o b := by
    rw [← part] at hz
    exact (mem_union.mp hz).elim (fun k => Or.inl (sp _ k)) (fun k => Or.inr (sq _ k))
  have noPure := pure_impossible h hd which
  have mixed (x : Plane) (hx : x ∈ doubles s o) : (near x p).card = 1 ∧ (near x q).card = 1 := by
    have cap (c : Finset Plane) (j : Plane) (sub : c ⊆ near o s)
        (fixed : ∀ z ∈ c, phase o z = phase o j) : (near x c).card ≤ 1 := by
      by_contra! bad
      obtain ⟨u,v,hu,hv,uv⟩ := one_lt_card_iff.mp bad
      have lift (z : Plane) (hz : z ∈ near x c) : z ∈ near x (near o s) :=
        mem_near.mpr ⟨sub (mem_near.mp hz).1,(mem_near.mp hz).2⟩
      exact noPure x hx ⟨u,lift u hu,v,lift v hv,uv,
        (fixed u (mem_near.mp hu).1).trans (fixed v (mem_near.mp hv).1).symm⟩
    have cp := cap p a (fun z hz => part ▸ mem_union_left q hz) sp
    have cq := cap q b (fun z hz => part ▸ mem_union_right p hz) sq
    have ct := near_union x apart
    rw [part,(mem_doubles.mp hx).2] at ct
    constructor <;> omega
  by_cases order : q.card ≤ p.card
  · exact ⟨p,q,⟨part,apart,order,ep,eq,mixed⟩⟩
  · exact ⟨q,p,⟨(union_comm _ _).trans part,apart.symm,(by omega),eq,ep,
      fun x hx => (mixed x hx).symm⟩⟩

end LeapsInBounds.Proofs.U13
