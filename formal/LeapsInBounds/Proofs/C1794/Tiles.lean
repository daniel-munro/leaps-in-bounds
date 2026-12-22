module
public import LeapsInBounds.Proofs.C1794.Groups
@[expose] public section
namespace C1794
open Finset Terminal

structure Represents (A B : Traces) (g : Trace) (t : Tile) : Prop where
  left : ∃ i, A i = g ∧ B i = t.1
  right : ∃ i, A i = g ∧ B i = t.2

theorem Represents.mem {A B g t} (a : Represents A B g t) : g ∈ groups A := by
  obtain ⟨i,hi,_⟩ := a.left
  exact mem_image.mpr ⟨i,mem_univ _,hi⟩

namespace Layout
variable {A B : Traces} (h : Layout A B)
include h

theorem unique_fixed {g k : Trace} (a : pinned A B g) (b : pinned A B k) : g = k := by
  obtain ⟨i,_,hi⟩ := mem_image.mp a.1
  obtain ⟨j,_,hj⟩ := mem_image.mp b.1
  by_contra ne
  have le := (h.across i j (by rwa [hi,hj])).2
  rw [a.2 i hi,b.2 j hj] at le
  exact (by decide : ¬(tail4 ∩ tail4).card ≤ 3) le

theorem hits_two {g : Trace} (a : pinned A B g) (i : Ordinary) (ne : A i ≠ g) :
    (B i ∩ tail4).card = 2 := by
  obtain ⟨j,k,jk,m⟩ := card_eq_two.mp (h.frame.group_size a.1)
  have aj : A j = g := in_group.mp (by rw [m]; simp)
  have ak : A k = g := in_group.mp (by rw [m]; simp)
  rcases h.within j k jk (aj.trans ak.symm) with one|⟨_,_,ac⟩
  · rw [a.2 j aj,a.2 k ak] at one
    exact (by decide : (tail4 ∩ tail4).card ≠ 1) one |>.elim
  exact ac i (by rwa [aj])

theorem get_tile {g : Trace} {r : Pos} (rg : g ∈ doubles A B r)
    (free : ¬ pinned A B g) : ∃ t ∈ choices r, Represents A B g t := by
  obtain ⟨gm,rm⟩ := mem_filter.mp rg
  obtain ⟨i,j,ij,eq⟩ := card_eq_two.mp (h.frame.group_size gm)
  have ai : A i = g := in_group.mp (by rw [eq]; simp)
  have aj : A j = g := in_group.mp (by rw [eq]; simp)
  rcases h.within i j ij (ai.trans aj.symm) with one|⟨bi,bj,_⟩
  · have m : r ∈ B i ∩ B j := mem_inter.mpr
      ⟨(mem_filter.mp (rm (in_group.mpr ai))).2,(mem_filter.mp (rm (in_group.mpr aj))).2⟩
    have eqr : B i ∩ B j = {r} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr m)
      (by rw [one,card_singleton])).symm
    have mem : first r ∈ B i ∪ B j := by rw [union_full (h.weight i) (h.weight j) one]; simp
    rcases mem_union.mp mem with l|l
    · exact ⟨(B i,B j),in_choices (h.weight i) (h.weight j) eqr l,
        ⟨i,ai,rfl⟩,⟨j,aj,rfl⟩⟩
    · exact ⟨(B j,B i),in_choices (h.weight j) (h.weight i) ((inter_comm _ _).trans eqr) l,
        ⟨j,aj,rfl⟩,⟨i,ai,rfl⟩⟩
  exfalso
  apply free
  refine ⟨gm,?_⟩
  intro k hk
  have m := in_group.mpr hk
  rw [eq,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl <;> assumption

theorem adj_ok {g k : Trace} {a b : Tile} (u : Represents A B g a) (v : Represents A B k b)
    (ne : g ≠ k) : adj a b = true := by
  have hit {t s : Side} (l : ∃ i, A i = g ∧ B i = t) (r : ∃ i, A i = k ∧ B i = s) :
      p t s = true := by
    obtain ⟨i,ai,rfl⟩ := l
    obtain ⟨j,aj,rfl⟩ := r
    exact decide_eq_true (h.across i j (by rwa [ai,aj]))
  simp only [adj,hit u.left v.left,hit u.left v.right,hit u.right v.left,hit u.right v.right]
  rfl

theorem back_bad {g k l : Trace} {a b c : Tile} (u : Represents A B g a)
    (v : Represents A B k b) (w : Represents A B l c)
    (gk : g ≠ k) (gl : g ≠ l) (kl : k ≠ l)
    (bad : good a b c = false) : (g ∩ k ∩ l).Nonempty := by
  by_contra no
  have meet3 {t s z : Side} (x : ∃ i, A i = g ∧ B i = t)
      (y : ∃ i, A i = k ∧ B i = s) (q : ∃ i, A i = l ∧ B i = z) : meet t s z = true := by
    obtain ⟨i,ai,rfl⟩ := x
    obtain ⟨j,aj,rfl⟩ := y
    obtain ⟨p,ap,rfl⟩ := q
    have cov := h.cover i j p (by rwa [ai,aj]) (by rwa [ai,ap]) (by rwa [aj,ap])
    rw [ai,aj,ap] at cov
    exact decide_eq_true (card_pos.mpr (cov.resolve_left no))
  have all : good a b c = true := by
    simp [good,both,
      meet3 u.left v.left w.left,
      meet3 u.left v.left w.right,
      meet3 u.left v.right w.left,
      meet3 u.left v.right w.right,
      meet3 u.right v.left w.left,
      meet3 u.right v.left w.right,
      meet3 u.right v.right w.left,
      meet3 u.right v.right w.right]
  simp [bad] at all

end Layout
end C1794
