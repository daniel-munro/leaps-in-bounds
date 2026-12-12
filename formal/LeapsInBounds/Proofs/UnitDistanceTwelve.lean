module

public import LeapsInBounds.Proofs.UnitDistanceEleven
import all LeapsInBounds.Proofs.U10.High

/-!
# Twelve points determine at most twenty-seven unit distances

Deletion would force minimum degree five. Counting edges incident with
a neighborhood leaves exactly five neighbors and six exterior points.
All six must touch the neighborhood twice, and hence form an independent
set by the hexagon lemma.
-/

namespace LeapsInBounds.Proofs.UnitDistanceTwelve
open Finset U10 LeapsInBounds.UnitDistance
open Classical

public theorem upper : UnitDistance.UpperBound 12 27 := by
  intro s hs
  by_contra! he
  have minimum (x : Plane) (hx : x ∈ s) : 5 ≤ (near x s).card := by
    have := UnitDistanceEleven.upper (s.erase x) (by rw [card_erase_of_mem hx,hs])
    have := erase_count s hx
    omega
  obtain ⟨o,ho⟩ := card_pos.mp (by omega : 0 < s.card)
  let n := near o s
  let t := s.erase o \ n
  have hn : n ⊆ s := near_subset o s
  have no : o ∉ n := not_self_near o s
  have ns : n ⊆ s.erase o := fun x hx => mem_erase.mpr ⟨fun h => no (h ▸ hx), hn hx⟩
  have nc (x : Plane) (hx : x ∈ n) : dist x o = 1 := (dist_comm _ _).trans (mem_near.mp hx).2
  have tm {x : Plane} (hx : x ∈ t) : (x ≠ o ∧ x ∈ s) ∧ x ∉ n :=
    ⟨mem_erase.mp (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have dc (x : Plane) (hx : x ∈ t) : dist x o ≠ 1 :=
    fun e => (tm hx).2 (mem_near.mpr ⟨(tm hx).1.2,(dist_comm _ _).trans e⟩)
  have dis : Disjoint n t := disjoint_left.mpr fun _ hx ht => (tm ht).2 hx
  have part : n ∪ t = s.erase o := by
    rw [union_comm]; exact sdiff_union_of_subset ns
  have ct : n.card + t.card = 11 := by
    rw [← card_union_of_disjoint dis,part,card_erase_of_mem ho,hs]
  have split (x : Plane) : (near x s).card =
      (if dist x o = 1 then 1 else 0) + ((near x n).card + (near x t).card) := by
    have eq : insert o (n ∪ t) = s := by rw [part,insert_erase ho]
    have out : o ∉ n ∪ t := by simp [part]
    calc
      _ = (near x (insert o (n ∪ t))).card := by rw [eq]
      _ = _ := by rw [near_insert_card _ _ _ out,near_union _ dis]
  have total : 5*n.card ≤ n.card + (2*unitPairs n + ∑ x ∈ t, (near x n).card) := by
    have lower := sum_le_sum (s := n) (fun x hx =>
      show 5 ≤ 1 + ((near x n).card + (near x t).card) by
        have h := minimum x (hn hx); rw [split,ite_eq_left (nc x hx)] at h; exact h)
    simp only [sum_add_distrib,degree_sum,cross_sum n t] at lower
    simpa [Nat.mul_comm] using lower
  have inner : 2*unitPairs n ≤ 2*n.card := by
    have h := sum_le_sum (s := n) (fun x hx =>
      common_bound (x := x) (o := o) (fun e => no (e ▸ hx)) nc)
    simpa [degree_sum,Nat.mul_comm] using h
  have cap (x : Plane) (hx : x ∈ t) : (near x n).card ≤ 2 := common_bound (tm hx).1.1 nc
  have outer : (∑ x ∈ t, (near x n).card) ≤ 2*t.card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := t) cap)
  have high : 5 ≤ n.card := minimum o ho
  have five : n.card = 5 := by omega
  have short := circle_bound nc (card_pos.mp (by omega)) (by omega)
  have flat (a : Plane) (ha : a ∈ n) (b : Plane) (hb : b ∈ n) : phase o a = phase o b := by
    by_contra e
    have := U10.split_phase_bound nc (by omega) ha hb e
    omega
  have double (x : Plane) (hx : x ∈ t) : 1 < (near x n).card := by
    by_contra! h
    have strict := Finset.sum_lt_sum (s := t) (f := fun z => (near z n).card)
      (g := fun _ => 2) cap ⟨x,hx,by omega⟩
    have strict' : (∑ z ∈ t, (near z n).card) < 2*t.card := by
      simpa [Nat.mul_comm] using strict
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < t.card)
  have deg := minimum x (tm hx).1.2
  rw [split,ite_eq_right (dc x hx)] at deg
  have := cap x hx
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < (near x t).card)
  obtain ⟨hy,xy⟩ := mem_near.mp hy
  obtain ⟨a,b,ha,hb,ab⟩ := one_lt_card_iff.mp (double x hx)
  obtain ⟨c,d,hc,hd,cd⟩ := one_lt_card_iff.mp (double y hy)
  obtain ⟨ha,xa⟩ := mem_near.mp ha
  obtain ⟨hb,xb⟩ := mem_near.mp hb
  obtain ⟨hc,yc⟩ := mem_near.mp hc
  obtain ⟨hd,yd⟩ := mem_near.mp hd
  exact no_double_edge (tm hx).1.1 (tm hy).1.1 (dc x hx) (dc y hy) ab cd
    (nc a ha) (nc b hb) (nc c hc) (nc d hd) xa xb yc yd
    (flat a ha b hb) (flat a ha c hc) (flat a ha d hd) xy

end LeapsInBounds.Proofs.UnitDistanceTwelve
