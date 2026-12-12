module

public import LeapsInBounds.Proofs.U13.Common
import all LeapsInBounds.Proofs.U10.High

namespace LeapsInBounds.Proofs.U13
open Finset LeapsInBounds.UnitDistance LeapsInBounds.Proofs.U10
open Classical

private theorem union_count {n t : Finset Plane} (h : Disjoint n t) :
    unitPairs (n ∪ t) = unitPairs n + unitPairs t + ∑ x ∈ t, (near x n).card := by
  have sm := degree_sum (n ∪ t)
  rw [sum_union h] at sm
  simp only [near_union _ h,sum_add_distrib,degree_sum,cross_sum n t] at sm
  omega

/-- A centre with at least six neighbours has exactly six. Equality fixes
the four low and two high ring degrees and saturates every exterior contact. -/
public theorem six_local {s : Finset Plane} {o : Plane} (h : Counter s) (ho : o ∈ s)
    (hd : 6 ≤ (near o s).card) : (near o s).card = 6 ∧
    ((near o s).filter (fun x => (near x s).card = 4)).card = 4 ∧
    (∀ x ∈ near o s, (near x s).card ≤ 5) ∧
    (∀ x ∈ outside s o, (near x (near o s)).card = 2) := by
  have hs := h.size
  have he := h.edges
  have hm := h.lower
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
  have rcap (x : Plane) (hx : x ∈ n) : (near x n).card ≤ 2 :=
    common_bound (x := x) (o := o) (fun h => no (h ▸ hx)) nc
  have ringSum : (∑ x ∈ n, (near x s).card) =
      n.card + (2*unitPairs n + ∑ x ∈ t, (near x n).card) := by
    calc
      _ = ∑ x ∈ n, (1 + ((near x n).card + (near x t).card)) :=
        sum_congr rfl fun x hx => by rw [split,ite_eq_left (nc x hx)]
      _ = _ := by simp [sum_add_distrib,degree_sum,cross_sum n t]
  have inner : 2*unitPairs n ≤ 2*n.card := by
    have h := sum_le_sum (s := n) rcap
    simpa [degree_sum,Nat.mul_comm] using h
  have crossCap : (∑ x ∈ t, (near x n).card) ≤ 2*t.card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := t) dcap)
  let high := n.filter (fun x => (near x s).card ≠ 4)
  let low := n.filter (fun x => (near x s).card = 4)
  have hilow : Disjoint high low := disjoint_left.mpr fun _ hp hq =>
    (mem_filter.mp hp).2 (mem_filter.mp hq).2
  have hpart : high ∪ low = n := by
    ext x
    by_cases hx : (near x s).card = 4 <;> simp [high,low,hx]
  have hcards : high.card + low.card = n.card := by
    rw [← card_union_of_disjoint hilow,hpart]
  have highSub : high ⊆ n := filter_subset _ _
  have lowSub : low ⊆ n := filter_subset _ _
  -- Every neighbour in the ring of a low vertex is high.
  have onlyHigh (x : Plane) (hx : x ∈ low) : near x n = near x high := by
    ext y
    simp only [mem_near]
    constructor
    · rintro ⟨hy,xy⟩
      exact ⟨mem_filter.mpr ⟨hy,fun eq => h.independent x (hn (lowSub hx)) y (hn hy)
        (mem_filter.mp hx).2 eq xy⟩,xy⟩
    · exact fun hy => ⟨highSub hy.1,hy.2⟩
  have sumHigh : (∑ x ∈ high, (near x n).card) ≤ 2*high.card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := high) (fun x hx => rcap x (highSub hx))
  have sumLow : (∑ x ∈ low, (near x n).card) ≤ 2*high.card := by
    calc
      _ = ∑ x ∈ low, (near x high).card :=
        sum_congr rfl fun x hx => congrArg card (onlyHigh x hx)
      _ = ∑ x ∈ high, (near x low).card := cross_sum low high
      _ ≤ ∑ x ∈ high, (near x n).card := by
        apply sum_le_sum
        intro x _
        exact card_le_card (fun y hy => mem_near.mpr ⟨lowSub (mem_near.mp hy).1,(mem_near.mp hy).2⟩)
      _ ≤ _ := sumHigh
  have degRing := degree_sum n
  have splitRing : (∑ x ∈ n, (near x n).card) =
      (∑ x ∈ high, (near x n).card) + ∑ x ∈ low, (near x n).card := by
    rw [← sum_union hilow,hpart]
  have byHigh : unitPairs n ≤ 2*high.card := by omega
  let base := fun x : Plane => 4 + if (near x s).card ≠ 4 then 1 else 0
  have lb (x : Plane) (hx : x ∈ n) : base x ≤ (near x s).card := by
    have := hm x (hn hx)
    dsimp [base]
    split_ifs <;> omega
  have bs : (∑ x ∈ n, base x) = 4*n.card + high.card := by
    simp only [base,high,card_filter,sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm n.card 4]
  have lbSum := sum_le_sum (s := n) lb
  change 6 ≤ n.card at hd
  have six : n.card = 6 := by omega
  have tc : t.card = 6 := by omega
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
  have edges : unitPairs n + unitPairs t + (∑ x ∈ t, (near x n).card) + n.card = unitPairs s := by
    have h := erase_count s ho
    rw [← part,union_count dis] at h
    exact h
  have exclude (large : n.card ≤ unitPairs n + 1) : False := by
    have flat (a : Plane) (ha : a ∈ n) (b : Plane) (hb : b ∈ n) : phase o a = phase o b := by
      by_contra e
      have h := LeapsInBounds.Proofs.U10.split_phase_bound nc (by omega) ha hb e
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
    have outerBound := LeapsInBounds.Proofs.UnitDistanceSix.upper t tc
    have few : u.card ≤ 2 := by omega
    have many : 3 ≤ d.card := by omega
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
  have r : unitPairs n = 4 := by
    by_contra e
    exact exclude (by omega)
  have two : high.card = 2 := by omega
  have four : low.card = 4 := by omega
  have fullSum : (∑ x ∈ n, base x) = ∑ x ∈ n, (near x s).card := by omega
  refine ⟨six,four,?_,?_⟩
  · intro x hx
    have eq := (sum_eq_sum_iff_of_le lb).mp fullSum x hx
    change 4 + (if (near x s).card ≠ 4 then 1 else 0) = (near x s).card at eq
    split_ifs at eq <;> omega
  · intro x hx
    have xu : u.card = 0 := by omega
    have tx : x ∈ t := hx
    have dx : x ∈ d := by
      by_contra e
      have pos := card_pos.mpr (show u.Nonempty from ⟨x,um.mpr ⟨tx,e⟩⟩)
      omega
    exact (dm.mp dx).2

end LeapsInBounds.Proofs.U13
