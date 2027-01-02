module

public import LeapsInBounds.Proofs.BookRamsey614.Spacing

@[expose] public section

/-!
# The two missing units at the root
-/

namespace LeapsInBounds.Proofs.BookRamsey614

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o x y u v w : V}

/-- The same vertex may be charged twice. -/
structure Twins (A : Graph) (o x y : V) : Prop where
  first : x ∈ N A o
  second : y ∈ N A o
  units : if x = y then D A o x = 2 else D A o x = 1 ∧ D A o y = 1

theorem split_units {s : Finset V} {f : V → ℤ} (p : ∀ i, 0 ≤ f i) (t : ∑ i ∈ s, f i = 2) :
    ∃ x ∈ s, ∃ y ∈ s, if x = y then f x = 2 else f x = 1 ∧ f y = 1 := by
  have pos (q : Finset V) (r : 0 < ∑ i ∈ q, f i) : ∃ i ∈ q, 0 < f i := by
    by_contra! b
    exact r.not_ge (sum_nonpos b)
  obtain ⟨x,hx,a⟩ := pos s (by omega)
  have u := sum_erase_add s f hx
  have v : 0 ≤ ∑ i ∈ s.erase x, f i := sum_nonneg fun i _ => p i
  by_cases e : 2 ≤ f x
  · exact ⟨x,hx,x,hx,by rw [ite_eq_left rfl];omega⟩
  obtain ⟨y,hy,b⟩ := pos (s.erase x) (by omega)
  have d := single_le_sum (f:=f) (fun i _ => p i) hy
  exact ⟨x,hx,y,(mem_erase.mp hy).2,by rw [ite_eq_right (mem_erase.mp hy).1.symm]; omega⟩

variable (h : Root A o)
include h

theorem Root.split (b : 0 < bill A o) : ∃ x y, Twins A o x y := by
  obtain ⟨x,a,y,c,p⟩ := split_units h.def_nonneg (h.few b).2.2
  exact ⟨x,y,a,c,p⟩

theorem Root.positive (p : Twins A o x y) : 0 < bill A o := by
  have t := single_le_sum (f:=D A o) (fun i _ => h.def_nonneg i) p.first
  have r := p.units
  unfold bill
  split_ifs at r <;> omega

theorem Root.support (p : Twins A o x y) (a : u ∈ N A o) (b : u ≠ x) (c : u ≠ y) :
    D A o u = 0 := by
  have r := p.units
  have k := (h.few (h.positive p)).2.2
  have sub (s : Finset V) (e : s ⊆ N A o) : (∑ i ∈ s, D A o i) ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg e (fun i _ _ => h.def_nonneg i)).trans_eq k
  have := h.def_nonneg u
  split_ifs at r with eq
  · have t := sub {u,x} (by simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨a,p.first⟩)
    simp [b] at t
    omega
  have t := sub {u,x,y} (by
    simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨a,p.first,p.second⟩)
  simp [b,c,eq] at t
  omega

theorem Root.covers (p : Twins A o x y) (a : u ∈ N A o) (b : loss A u = 0) :
    A x u + A y u ≤ share A o u := by
  have mn := (h.few (h.positive p)).2.1 u b
  apply le_trans _ (h.nextShare h.ho (mem_N.mp a) b mn)
  let s := ({x,y} : Finset V).filter (fun i => A u i = 1)
  have sub : s ⊆ N A u := fun _ w => mem_N.mpr (mem_filter.mp w).2
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (f:=D A o) (fun i _ _ => h.def_nonneg i))
  have r := p.units
  unfold s
  rw [sum_filter,h.ok.symm x u,h.ok.symm y u]
  split_ifs at r with eq
  · subst y
    rcases h.ok.binary u x with d|d <;> simp [d,r]
  rcases h.ok.binary u x with l|l <;> rcases h.ok.binary u y with d|d <;> simp [eq,r.1,r.2,l,d]

/-- At load four there must be at least six incidences beyond the internal deficit sum. -/
theorem Root.six (p : Twins A o x y) (a : load A o = 4) :
    localSum A o + 6 ≤ ∑ i ∈ N A o, (A x i + A y i) := by
  rw [sum_add_distrib,h.nb p.first,h.nb p.second]
  have k := (h.few (h.positive p)).2.2
  have v := h.budget h.ho
  have b := p.units
  split_ifs at b with eq
  · subst y
    have t := h.retained h.ho
    have q : 2 ≤ spare A o := by
      have s : ∀ i ∈ N A o, 0 ≤ D A o i * (D A o i - 1) := fun i _ => by
        nlinarith [BookRamseyRow4.quad_ge (D A o i) 0]
      have r := single_le_sum s p.first
      rw [b] at r
      exact r
    omega
  omega
end LeapsInBounds.Proofs.BookRamsey614
