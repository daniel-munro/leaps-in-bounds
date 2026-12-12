module

public import LeapsInBounds.Proofs.U11.Common
public import LeapsInBounds.Proofs.UnitDistanceFour
public import LeapsInBounds.Proofs.UnitDistanceFive
import all LeapsInBounds.Proofs.U10.High

namespace LeapsInBounds.Proofs.U11

open Finset LeapsInBounds.UnitDistance LeapsInBounds.Proofs.U10
open Classical

private theorem union_count {n t : Finset Plane} (h : Disjoint n t) :
    unitPairs (n ∪ t) = unitPairs n + unitPairs t + ∑ x ∈ t, (near x n).card := by
  have sm := degree_sum (n ∪ t)
  rw [sum_union h] at sm
  simp only [near_union _ h,sum_add_distrib,degree_sum,cross_sum n t] at sm
  omega

public theorem ring_bound {s : Finset Plane} (hs : s.card = 11) (he : 24 ≤ unitPairs s)
    (hm : ∀ x ∈ s, 4 ≤ (near x s).card) : LocalBound s := by
  intro o ho hhigh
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
  have ct : n.card + t.card = 10 := by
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
  have ringSum : (∑ x ∈ n, (near x s).card) =
      n.card + (2*unitPairs n + ∑ x ∈ t, (near x n).card) := by
    calc
      _ = ∑ x ∈ n, (1 + ((near x n).card + (near x t).card)) :=
        sum_congr rfl fun x hx => by rw [split,ite_eq_left (nc x hx)]
      _ = _ := by simp [sum_add_distrib,degree_sum,cross_sum n t]
  have total : 4*n.card ≤ n.card + (2*unitPairs n + ∑ x ∈ t, (near x n).card) := by
    rw [← ringSum]
    simpa [Nat.mul_comm] using sum_le_sum (s := n) (fun x hx => hm x (hn hx))
  have inner : 2*unitPairs n ≤ 2*n.card := by
    have h := sum_le_sum (s := n) rcap
    simpa [degree_sum,Nat.mul_comm] using h
  have crossCap : (∑ x ∈ t, (near x n).card) ≤ 2*t.card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := t) dcap)
  change 5 ≤ n.card at hhigh
  have six : n.card ≤ 6 := by omega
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
  have edges : unitPairs n + unitPairs t + (∑ x ∈ t, (near x n).card) + n.card = unitPairs s := by
    have h := erase_count s ho
    rw [← part,union_count dis] at h
    exact h
  have exclude (large : n.card ≤ unitPairs n + 1) : False := by
    have flat (a : Plane) (ha : a ∈ n) (b : Plane) (hb : b ∈ n) : phase o a = phase o b := by
      by_contra e
      have h := LeapsInBounds.Proofs.U10.split_phase_bound nc six ha hb e
      omega
    have independent (x : Plane) (hx : x ∈ d) (y : Plane) (hy : y ∈ d) : dist x y ≠ 1 := by
      have xt := (dm.mp hx).1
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
    have few : u.card ≤ 2 := by
      by_cases five : n.card = 5
      · have ht := LeapsInBounds.Proofs.UnitDistanceFive.upper t (by omega : t.card = 5)
        have hi := inner5 five
        omega
      · have ht := LeapsInBounds.Proofs.UnitDistanceFour.upper t (by omega : t.card = 4)
        omega
    have sixFew (six' : n.card = 6) : u.card ≤ 1 := by
      have ht := LeapsInBounds.Proofs.UnitDistanceFour.upper t (by omega : t.card = 4)
      omega
    have many : 3 ≤ d.card := by
      by_cases h : n.card = 6
      · have := sixFew h; omega
      · omega
    have full (x : Plane) (hx : x ∈ d) : near x t = u := by
      have sub : near x t ⊆ u := by
        intro y hy
        obtain ⟨hy,e⟩ := mem_near.mp hy
        exact um.mpr ⟨hy,fun hd => independent x hx y hd e⟩
      have xt := (dm.mp hx).1
      have mind := hm x (tm xt).1.2
      rw [split,ite_eq_right (dc x xt),(dm.mp hx).2] at mind
      exact eq_of_subset_of_card_le sub (by omega)
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < d.card)
    have xt := (dm.mp hx).1
    have mind := hm x (tm xt).1.2
    rw [split,ite_eq_right (dc x xt),(dm.mp hx).2,full x hx] at mind
    obtain ⟨a,b,ha,hb,hab⟩ := one_lt_card_iff.mp (by omega : 1 < u.card)
    have contact (z : Plane) (hz : z ∈ d) (v : Plane) (hv : v ∈ u) : dist z v = 1 :=
      (mem_near.mp (show v ∈ near z t by rw [full z hz]; exact hv)).2
    have cb := common_bound (o := a) (x := b) (n := d) hab.symm (fun z hz => contact z hz a ha)
    have allNear : near b d = d := by
      ext z
      exact ⟨fun hz => (mem_near.mp hz).1,
        fun hz => mem_near.mpr ⟨hz,(dist_comm _ _).trans (contact z hz b hb)⟩⟩
    rw [allNear] at cb
    omega
  have small : unitPairs n + 1 < n.card := by
    by_contra! h
    exact exclude h
  have five : n.card = 5 := by omega
  have three : unitPairs n = 3 := by omega
  refine ⟨five,three,?_,?_⟩
  · change (∑ x ∈ n, (near x s).card) ≤ 21
    omega
  · rintro ⟨y,hy,hy5⟩ x hxs hxo hdist
    change y ∈ n at hy
    have lower : 21 ≤ ∑ v ∈ n, (near v s).card := by
      have m := sum_le_sum (s := n.erase y) (fun v hv => hm v (hn (mem_erase.mp hv).2))
      have c : (n.erase y).card = 4 := by rw [card_erase_of_mem hy,five]
      have h : 16 ≤ ∑ v ∈ n.erase y, (near v s).card := by simpa [c] using m
      have e := sum_erase_add (s := n) (fun v => (near v s).card) hy
      omega
    have ux : u.card = 0 := by omega
    have tx : x ∈ t := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxo,hxs⟩,fun h => hdist (mem_near.mp h).2⟩
    have dx : x ∈ d := by
      by_contra h
      have pos := card_pos.mpr (show u.Nonempty from ⟨x,um.mpr ⟨tx,h⟩⟩)
      omega
    exact (dm.mp dx).2

end LeapsInBounds.Proofs.U11
