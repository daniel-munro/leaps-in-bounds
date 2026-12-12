module

public import LeapsInBounds.Proofs.U10.Hexagon

namespace LeapsInBounds.Proofs.U10

open Finset LeapsInBounds.UnitDistance
open Classical

/-- Two nonempty phase classes (or unions of classes) each lose a forest edge. -/
private theorem split_phase_bound {o a b : Plane} {n : Finset Plane}
    (hn : ∀ x ∈ n, dist x o = 1) (hs : n.card ≤ 6)
    (ha : a ∈ n) (hb : b ∈ n) (hab : phase o a ≠ phase o b) :
    unitPairs n + 2 ≤ n.card := by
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
  omega

public theorem high_impossible {s : Finset Plane} {o : Plane} (hs : s.card = 10)
    (ho : o ∈ s) (hm : ∀ x ∈ s, 4 ≤ (near x s).card)
    (hhigh : 5 ≤ (near o s).card) : False := by
  let n := near o s
  let t := s.erase o \ n
  have hn : n ⊆ s := near_subset o s
  have no : o ∉ n := not_self_near o s
  have nc (x : Plane) (hx : x ∈ n) : dist x o = 1 := (dist_comm _ _).trans (mem_near.mp hx).2
  have ns : n ⊆ s.erase o := fun x hx => mem_erase.mpr ⟨fun h => no (h ▸ hx), hn hx⟩
  have tm {x : Plane} (hx : x ∈ t) : (x ≠ o ∧ x ∈ s) ∧ x ∉ n :=
    ⟨mem_erase.mp (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have dc (x : Plane) (hx : x ∈ t) : dist x o ≠ 1 :=
    fun e => (tm hx).2 (mem_near.mpr ⟨(tm hx).1.2,(dist_comm _ _).trans e⟩)
  have dis : Disjoint n t := disjoint_left.mpr fun _ hx ht => (tm ht).2 hx
  have part : n ∪ t = s.erase o := by
    rw [union_comm]; exact sdiff_union_of_subset ns
  have ct : n.card + t.card = 9 := by
    rw [← card_union_of_disjoint dis,part,card_erase_of_mem ho,hs]
  have allset : insert o (n ∪ t) = s := by rw [part,insert_erase ho]
  have no' : o ∉ n ∪ t := by simp [part]
  have split (x : Plane) : (near x s).card =
      (if dist x o = 1 then 1 else 0) + ((near x n).card + (near x t).card) := by
    calc
      _ = (near x (insert o (n ∪ t))).card := by rw [allset]
      _ = _ := by rw [near_insert_card _ _ _ no',near_union _ dis]
  have dcap (x : Plane) (hx : x ∈ t) : (near x n).card ≤ 2 :=
    common_bound (tm hx).1.1 nc
  have rcap (x : Plane) (hx : x ∈ n) : (near x n).card ≤ 2 :=
    common_bound (x := x) (o := o) (fun h => no (h ▸ hx)) nc
  have total : 4*n.card ≤ n.card + (2*unitPairs n + ∑ x ∈ t, (near x n).card) := by
    have h := Finset.sum_le_sum (s := n) (fun x hx =>
      show 4 ≤ 1 + ((near x n).card + (near x t).card) by
        have h := hm x (hn hx); rw [split,ite_eq_left (nc x hx)] at h; exact h)
    simp only [sum_add_distrib,degree_sum,cross_sum n t] at h
    simpa [Nat.mul_comm] using h
  have inner : 2*unitPairs n ≤ 2*n.card := by
    have h := sum_le_sum (s := n) rcap
    simpa [degree_sum,Nat.mul_comm] using h
  have crossCap : (∑ x ∈ t, (near x n).card) ≤ 2*t.card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := t) dcap)
  change 5 ≤ n.card at hhigh
  have six : n.card ≤ 6 := by omega
  have flat (a : Plane) (ha : a ∈ n) (b : Plane) (hb : b ∈ n) : phase o a = phase o b := by
    by_contra e
    have h := split_phase_bound nc six ha hb e
    omega
  let d := t.filter (fun x => (near x n).card = 2)
  let u := t \ d
  have dm {x : Plane} : x ∈ d ↔ x ∈ t ∧ (near x n).card = 2 := by simp [d]
  have um {x : Plane} : x ∈ u ↔ x ∈ t ∧ x ∉ d := mem_sdiff
  have du : Disjoint d u := disjoint_left.mpr fun _ hx hu => (um.mp hu).2 hx
  have parts : d ∪ u = t := by
    rw [union_comm]; exact sdiff_union_of_subset (filter_subset _ _)
  have ct' : d.card + u.card = t.card := by rw [← card_union_of_disjoint du,parts]
  have singles (x : Plane) (hx : x ∈ u) : (near x n).card ≤ 1 := by
    have h := dcap x (um.mp hx).1
    have e : (near x n).card ≠ 2 := fun e => (um.mp hx).2 (dm.mpr ⟨(um.mp hx).1,e⟩)
    omega
  have refined : (∑ x ∈ t, (near x n).card) ≤ 2*d.card + u.card := by
    have sd := sum_le_sum (s := d) (fun x hx => (dm.mp hx).2.le)
    have su := sum_le_sum (s := u) singles
    calc
      _ = (∑ x ∈ d, (near x n).card) + ∑ x ∈ u, (near x n).card := by
        rw [← sum_union du,parts]
      _ ≤ _ := by simpa [Nat.mul_comm] using Nat.add_le_add sd su
  have inner5 (h : n.card = 5) : unitPairs n ≤ 4 := by
    have f := circle_bound nc (card_pos.mp (by omega)) (by omega)
    omega
  have few : u.card ≤ 1 := by
    by_cases h : n.card = 5
    · have f := inner5 h; omega
    · omega
  have dpos : 0 < d.card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp dpos
  have xt := (dm.mp hx).1
  have independent (y : Plane) (hy : y ∈ d) : dist x y ≠ 1 := by
    have yt := (dm.mp hy).1
    have xx := (dm.mp hx).2
    obtain ⟨a,b,ha,hb,hab⟩ := one_lt_card_iff.mp (by omega : 1 < (near x n).card)
    have yy := (dm.mp hy).2
    obtain ⟨c,e,hc,he,hce⟩ := one_lt_card_iff.mp (by omega : 1 < (near y n).card)
    obtain ⟨ha,xa⟩ := mem_near.mp ha
    obtain ⟨hb,xb⟩ := mem_near.mp hb
    obtain ⟨hc,yc⟩ := mem_near.mp hc
    obtain ⟨he,ye⟩ := mem_near.mp he
    exact no_double_edge (tm xt).1.1 (tm yt).1.1 (dc x xt) (dc y yt) hab hce
      (nc a ha) (nc b hb) (nc c hc) (nc e he) xa xb yc ye
      (flat a ha b hb) (flat a ha c hc) (flat a ha e he)
  have outside : near x t ⊆ u := by
    intro y hy
    obtain ⟨hy,e⟩ := mem_near.mp hy
    exact um.mpr ⟨hy,fun hd => independent y hd e⟩
  have last := card_le_card outside
  have mind := hm x (tm xt).1.2
  rw [split,ite_eq_right (dc x xt),(dm.mp hx).2] at mind
  omega

end LeapsInBounds.Proofs.U10
