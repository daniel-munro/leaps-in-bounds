module

public import LeapsInBounds.Proofs.U13.Common
import all LeapsInBounds.Proofs.U10.High

namespace LeapsInBounds.Proofs.U13
open Finset LeapsInBounds.UnitDistance LeapsInBounds.Proofs.U10
open Classical

public theorem good_ring {s : Finset Plane} {o : Plane} (h : Good s o) :
    unitPairs (near o s) = 3 ∧ 6 ≤ (doubles s o).card := by
  have hs := h.size
  have ho := h.center
  let n := near o s
  let t := outside s o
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
  have ct : n.card + t.card = 12 := by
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
  have ringSum : (∑ x ∈ n, (near x s).card) =
      n.card + (2*unitPairs n + ∑ x ∈ t, (near x n).card) := by
    calc
      _ = ∑ x ∈ n, (1 + ((near x n).card + (near x t).card)) :=
        sum_congr rfl fun x hx => by rw [split,ite_eq_left (nc x hx)]
      _ = _ := by simp [sum_add_distrib,degree_sum,cross_sum n t]
  have five : n.card = 5 := h.five
  have weight : 24 ≤ ∑ x ∈ n, (near x s).card := h.weight
  have ringCap := circle_bound nc (card_pos.mp (by omega)) (by omega : n.card ≤ 5)
  let d := doubles s o
  let u := t \ d
  have dm {x : Plane} : x ∈ d ↔ x ∈ t ∧ (near x n).card = 2 := mem_doubles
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
  have exclude (four : unitPairs n = 4) : False := by
    have six : n.card ≤ 6 := by omega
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
    have few : u.card ≤ 3 := by omega
    have sub (x : Plane) (hx : x ∈ d) : near x t ⊆ u := by
      intro y hy
      obtain ⟨hy,e⟩ := mem_near.mp hy
      exact um.mpr ⟨hy,fun hd => independent x hx y hd e⟩
    have degD (x : Plane) (hx : x ∈ d) :
        (near x s).card = 2 + (near x t).card := by
      rw [split,ite_eq_right (dc x (dm.mp hx).1),(dm.mp hx).2,Nat.zero_add]
    have cap (x : Plane) (hx : x ∈ t) : (near x s).card ≤ 5 := by
      by_contra! hh
      have ex := (h.special x hx hh).1
      have hd : x ∈ d := dm.mpr ⟨hx,ex⟩
      have bounds := card_le_card (sub x hd)
      have deg := degD x hd
      omega
    have full (x : Plane) (hx : x ∈ d) (hi : 5 ≤ (near x s).card) : near x t = u := by
      have deg := degD x hx
      exact eq_of_subset_of_card_le (sub x hx) (by omega)
    have unique (x : Plane) (hx : x ∈ d) (hi : 5 ≤ (near x s).card)
        (y : Plane) (hy : y ∈ d) (hj : 5 ≤ (near y s).card) : x = y := by
      by_contra hxy
      have contact (z : Plane) (hz : z ∈ d) (hh : 5 ≤ (near z s).card) (v : Plane) (hv : v ∈ u) :
          dist v z = 1 := (dist_comm _ _).trans (mem_near.mp (show v ∈ near z t by
            rw [full z hz hh]; exact hv)).2
      have cb := common_bound (o := x) (x := y) (n := u) (Ne.symm hxy) (contact x hx hi)
      have en : near y u = u := by
        ext z
        exact ⟨fun hz => (mem_near.mp hz).1,fun hz => mem_near.mpr ⟨hz,(dist_comm _ _).trans (contact y hy hj z hz)⟩⟩
      have deg := degD x hx
      rw [full x hx hi] at deg
      rw [en] at cb
      omega
    have sd : (∑ x ∈ d, (near x s).card) ≤ 4*d.card+1 := by
      by_cases exists_high : ∃ a ∈ d, 5 ≤ (near a s).card
      · obtain ⟨a,ha,hh⟩ := exists_high
        have low (x : Plane) (hx : x ∈ d.erase a) : (near x s).card ≤ 4 := by
          by_contra! big
          exact (mem_erase.mp hx).1 (unique x (mem_erase.mp hx).2 big a ha hh)
        have sumLow : (∑ x ∈ d.erase a, (near x s).card) ≤ 4*(d.card-1) := by
          simpa [card_erase_of_mem ha,Nat.mul_comm] using sum_le_sum (s := d.erase a) low
        have bound := cap a (dm.mp ha).1
        have add := sum_erase_add (s := d) (fun v => (near v s).card) ha
        have pos := card_pos.mpr (show d.Nonempty from ⟨a,ha⟩)
        omega
      · push Not at exists_high
        have low (x : Plane) (hx : x ∈ d) : (near x s).card ≤ 4 := by
          have := exists_high x hx; omega
        have bound : (∑ x ∈ d, (near x s).card) ≤ 4*d.card := by
          simpa [Nat.mul_comm] using sum_le_sum (s := d) low
        omega
    have su : (∑ x ∈ u, (near x s).card) ≤ 5*u.card := by
      simpa [Nat.mul_comm] using sum_le_sum (s := u) (fun x hx => cap x (um.mp hx).1)
    have outsideSum : (∑ x ∈ t, (near x s).card) =
        (∑ x ∈ d, (near x s).card) + ∑ x ∈ u, (near x s).card := by
      rw [← sum_union du,parts]
    have degreeTotal : n.card + ((∑ x ∈ n, (near x s).card) +
        ∑ x ∈ t, (near x s).card) = 2*unitPairs s := by
      calc
        _ = ∑ x ∈ insert o (n ∪ t), (near x s).card := by rw [sum_insert no',sum_union dis]
        _ = _ := by rw [allset,degree_sum]
    have minimum := h.edges
    omega
  have three : unitPairs n = 3 := by
    by_contra hn3
    have four : unitPairs n = 4 := by omega
    exact exclude four
  exact ⟨three,by change 6 ≤ d.card; omega⟩

end LeapsInBounds.Proofs.U13
