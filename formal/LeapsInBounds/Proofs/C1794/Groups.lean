module
public import LeapsInBounds.Proofs.C1794.Layout

/-! Each of seven groups contains exactly two columns.
A position off the distinguished four-set is occupied twice by
at least two groups if there is an extra twin pair. Otherwise
every position is occupied twice by at least one group. -/
@[expose] public section
namespace C1794
open Finset Terminal

def groups (A : Traces) := univ.image A
def members (A : Traces) (g : Trace) := univ.filter fun i => A i = g
def doubles (A B : Traces) (r : Pos) := (groups A).filter fun g => members A g ⊆ fibre B r
def pinned (A B : Traces) (g : Trace) := g ∈ groups A ∧ ∀ i, A i = g → B i = tail4

theorem Frame.group_size {A : Traces} (h : Frame A) {g : Trace} (hg : g ∈ groups A) :
    (members A g).card = 2 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hg
  exact h.twice i

theorem in_group {A : Traces} {i : Ordinary} {g : Trace} : i ∈ members A g ↔ A i = g := by
  simp [members]

theorem Frame.at_row {A : Traces} (h : Frame A) (r : Pos) :
    ((groups A).filter fun g => r ∈ g).card = 3 := by
  let G := (groups A).filter fun g => r ∈ g
  have sub : Set.MapsTo A ↑(fibre A r) ↑G := by
    intro i hi
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),(mem_filter.mp hi).2⟩
  have n (g : Trace) (hg : g ∈ G) : ((fibre A r).filter fun i => A i = g).card = 2 := by
    obtain ⟨m,j⟩ := mem_filter.mp hg
    have eq : ((fibre A r).filter fun i => A i = g) = members A g := by
      ext i
      simp only [mem_filter,in_group,fibre,mem_univ,true_and]
      exact and_iff_right_of_imp (fun u => u.symm ▸ j)
    rw [eq,h.group_size m]
  have e := card_eq_sum_card_fiberwise sub
  rw [h.freq,sum_congr rfl n,sum_const,Nat.nsmul_eq_mul] at e
  change G.card = 3
  omega

namespace Layout
variable {A B : Traces} (h : Layout A B)
include h
theorem count_full (r : Pos) (D : Finset Trace) (sub : D ⊆ groups A)
    (allin : ∀ i ∈ fibre B r, A i ∈ D) :
    8 ≤ D.card + (doubles A B r).card := by
  have sub' : Set.MapsTo A ↑(fibre B r) ↑D := allin
  have bound (g : Trace) (hg : g ∈ D) :
      ((fibre B r).filter fun i => A i = g).card ≤ 1 + if g ∈ doubles A B r then 1 else 0 := by
    have n := h.frame.group_size (sub hg)
    have le : ((fibre B r).filter fun i => A i = g) ⊆ members A g :=
      fun _ hi => in_group.mpr (mem_filter.mp hi).2
    have m := card_le_card le
    split
    · omega
    · rename_i bad
      by_contra! gt
      have e := eq_of_subset_of_card_le le (by omega)
      apply bad
      exact mem_filter.mpr ⟨sub hg,by rw [← e]; exact filter_subset _ _⟩
  have m := sum_le_sum bound
  rw [← card_eq_sum_card_fiberwise sub',h.freq,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,
    mul_one,← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_one,filter_mem_eq_inter] at m
  exact m.trans (Nat.add_le_add_left (card_le_card inter_subset_right) _)

theorem one_full (r : Pos) : (doubles A B r).Nonempty := by
  have m := h.count_full r (groups A) (fun _ hi => hi) (fun i _ => mem_image_of_mem _ (mem_univ i))
  rw [show (groups A).card = 7 from h.frame.seven] at m
  exact card_pos.mp (by omega)

theorem two_full {g : Trace} (fixg : pinned A B g) {r : Pos} (out : r ∉ tail4) :
    2 ≤ (doubles A B r).card := by
  have sub (i : Ordinary) (hi : i ∈ fibre B r) : A i ∈ (groups A).erase g := by
    refine mem_erase.mpr ⟨?_,mem_image_of_mem _ (mem_univ i)⟩
    intro eq
    exact out (fixg.2 i eq ▸ (mem_filter.mp hi).2)
  have m := h.count_full r _ (erase_subset _ _) sub
  rw [card_erase_of_mem fixg.1,show (groups A).card = 7 from h.frame.seven] at m
  omega

theorem full_unique {g : Trace} {r s : Pos} (rg : g ∈ doubles A B r)
    (sg : g ∈ doubles A B s) (free : ¬pinned A B g) : r = s := by
  obtain ⟨gm,rm⟩ := mem_filter.mp rg
  have sm := (mem_filter.mp sg).2
  obtain ⟨i,j,ij,eq⟩ := card_eq_two.mp (h.frame.group_size gm)
  have ai : A i = g := in_group.mp (by rw [eq]; simp)
  have aj : A j = g := in_group.mp (by rw [eq]; simp)
  rcases h.within i j ij (ai.trans aj.symm) with one|⟨bi,bj,_⟩
  · have m (p : Pos) (sub : members A g ⊆ fibre B p) : p ∈ B i ∩ B j :=
      mem_inter.mpr ⟨(mem_filter.mp (sub (in_group.mpr ai))).2,
        (mem_filter.mp (sub (in_group.mpr aj))).2⟩
    exact card_le_one.mp one.le r (m _ rm) s (m _ sm)
  exfalso
  apply free
  refine ⟨gm,?_⟩
  intro k hk
  have m := in_group.mpr hk
  rw [eq,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl <;> assumption

end Layout
end C1794
