module

public import LeapsInBounds.Proofs.U13.Columns
public import LeapsInBounds.Proofs.U13.Grid

namespace LeapsInBounds.Proofs.U13
open Finset LeapsInBounds.UnitDistance LeapsInBounds.Proofs.U10
open Classical

/-- All six grid cells are occupied. The remaining exterior point has
at most one neighbor per column, and at most one on the ring. -/
public theorem grid_impossible {s : Finset Plane} {o : Plane} {a b : Finset Plane}
    (h : Good s o) (g : Grid s o a b) : False := by
  let n := near o s
  let t := outside s o
  let d := doubles s o
  have sub : n ⊆ s.erase o :=
    fun x hx => mem_erase.mpr ⟨fun e => not_self_near o s (show o ∈ n from e ▸ hx),near_subset o s hx⟩
  have part : n ∪ t = s.erase o := by rw [union_comm]; exact sdiff_union_of_subset sub
  have dis : Disjoint n t := disjoint_left.mpr fun _ hn ht => (mem_sdiff.mp ht).2 hn
  have nt : t.card = 7 := by
    rw [show t = s.erase o \ n from rfl,card_sdiff_of_subset sub,card_erase_of_mem h.center,h.size]
    change 13 - 1 - (near o s).card = 7
    rw [h.five]
  have dt : d ⊆ t := filter_subset _ _
  have one : (t \ d).card = 1 := by
    rw [card_sdiff_of_subset dt,nt]
    have dc : d.card = 6 := g.count
    omega
  obtain ⟨w,hw⟩ := card_eq_one.mp one
  have wtd : w ∈ t \ d := by rw [hw]; simp
  obtain ⟨wt,wd⟩ := mem_sdiff.mp wtd
  have grid : near w t = near w d := by
    ext x; simp only [mem_near]
    constructor
    · rintro ⟨xt,wx⟩
      refine ⟨?_,wx⟩
      by_contra xout
      have m := mem_sdiff.mpr ⟨xt,xout⟩
      rw [hw,mem_singleton] at m
      simp [m] at wx
    · rintro ⟨xd,wx⟩; exact ⟨dt xd,wx⟩
  have bound (v : Plane) (hv : v ∈ b) : (near v (near w d)).card ≤ 1 := by
    have swap : near v (near w d) = near w (near v d) := by
      ext x; simp only [mem_near]; grind
    rw [swap]
    exact column_cap h g wt wd v hv
  have hits (x : Plane) (hx : x ∈ near w d) : (near x b).card = 1 :=
    (g.mixed x (near_subset w d hx)).2
  have small : (near w d).card ≤ 2 := by
    have cnt := sum_le_sum (s := b) bound
    rw [cross_sum, sum_congr rfl hits] at cnt
    simpa [g.columns] using cnt
  have nowhere := mem_outside.mp wt
  have two := common_bound (o := o) (x := w) (n := n) nowhere.1.1
    (fun z hz => (dist_comm _ _).trans (mem_near.mp hz).2)
  have ne : (near w n).card ≠ 2 := fun eq => wd (mem_doubles.mpr ⟨wt,eq⟩)
  have full : insert o (n ∪ t) = s := by rw [part,insert_erase h.center]
  have out : o ∉ n ∪ t := by simp [part]
  have deg : 4 ≤ (near w (insert o (n ∪ t))).card := by
    rw [full]; exact h.lower w nowhere.1.2
  have wo : dist w o ≠ 1 := fun e => nowhere.2 ((dist_comm _ _).trans e)
  rw [near_insert_card _ _ _ out,ite_eq_right wo,near_union _ dis,grid] at deg
  omega

end LeapsInBounds.Proofs.U13
