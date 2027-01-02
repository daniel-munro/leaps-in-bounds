module

public import LeapsInBounds.Proofs.BookRamsey614.Mark

@[expose] public section

/-!
# All marked neighbourhoods obey the search constraints
-/

namespace LeapsInBounds.Proofs.BookRamsey614

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o : V} {f : ℕ → V} {c i j v r : ℕ}

theorem Twins.swap {x y : V} (p : Twins A o x y) : Twins A o y x := by
  have t := p.units
  refine ⟨p.second,p.first,?_⟩
  by_cases d : x = y
  · subst y;exact t
  rw [ite_eq_right d] at t
  rw [ite_eq_right (Ne.symm d)]
  exact And.symm t

theorem Root.out_of_square (h : Root A o) {x y a b d : V}
    (p : Twins A o x y) (ne : x ≠ y) (s : Square A o x a b d) :
    y ∉ points x a b d := by
  intro w
  have u := h.smallLoad p ne
  have m := h.two s
  have t := h.room _ (h.onSquare s).1
  obtain ⟨_,a1,b1⟩ := mem_co.mp s.left
  obtain ⟨_,a2,b2⟩ := mem_co.mp s.right
  simp [points,s.apart,red_ne h.ok a1,red_ne h.ok b1,red_ne h.ok a2,red_ne h.ok b2,s.diff] at t
  have e := p.units
  rw [ite_eq_right ne] at e
  have := h.def_nonneg a
  have := h.def_nonneg b
  have := h.def_nonneg d
  simp only [points,mem_insert,mem_singleton] at w
  rcases w with w|w|w|w
  · exact ne w.symm
  all_goals rw [w] at e; omega

variable (m : Mark A o c f)
include m

theorem Mark.cap (a : i < 18) (b : j < 18) (ne : i ≠ j)
    (u : i ≠ centre c) (v : j ≠ centre c) : (both (link A f) i j).card ≤ 2 := by
  rw [m.count]
  have x := m.into i a
  have y := m.into j b
  have t := m.ne a b ne
  have k := m.type
  by_cases n : c = 0 ∨ c = 3
  · exact m.normal n _ x _ y t
  have p : c = 1 ∨ c = 2 ∨ c = 4 := by omega
  have e : centre c < 18 := by unfold centre; split_ifs <;> omega
  by_contra! s
  exact (m.special p _ x _ y t s).elim (m.ne e a u.symm) (m.ne e b v.symm)

theorem Mark.twins (h : 3 ≤ c) (hv : v ≤ 1) :
    Twins A o (f v) (f (1-v)) := by
  rcases (show v = 0 ∨ v = 1 by omega) with rfl|rfl
  · exact m.twice h
  exact (m.twice h).swap

variable (h : Root A o)
include h

theorem Mark.lengths (a : i < 18) :
    (adj (link A f) 18 i).card = presc c i := by
  have t := m.length h a
  have x := m.into i a
  unfold presc
  by_cases l : c ≤ 1
  · rw [(m.regular l).1 (f i) x] at t
    split_ifs <;> omega
  by_cases d : c = 2
  · have p := m.once d
    have u := p.units
    rw [ite_eq_left rfl] at u
    by_cases b : i = 0
    · subst i;split_ifs <;> omega
    have z := m.ne a (by decide : 0 < 18) b
    rw [h.support p x z z] at t
    split_ifs <;> omega
  have p := m.twice (by omega)
  have u := p.units
  rw [ite_eq_right (m.ne (by decide : 0 < 18) (by decide : 1 < 18) (by decide))] at u
  by_cases b : i = 0
  · subst i;split_ifs <;> omega
  by_cases b' : i = 1
  · subst i;split_ifs <;> omega
  rw [h.support p x (m.ne a (by decide) b) (m.ne a (by decide) b')] at t
  split_ifs <;> omega

theorem Mark.rule (hc : 2 ≤ c) (hv : v ≤ 1) (u : c = 2 → v = 0)
    (p : Box (link A f) v j i r) :
    c ≠ 2 ∧ 1-v ∉ cell v j i r ∧ (c = 4 → 2 ∈ cell v j i r) := by
  have sq := m.square p
  have g : c ≠ 2 := by
    intro e
    rw [u e] at sq
    exact h.noBoth (m.once e) sq (Or.inl rfl)
  have a := m.twins (by omega) hv
  have ne := m.ne (by omega : v < 18) (by omega : 1-v < 18) (by omega)
  refine ⟨g,?_,?_⟩
  · rw [m.member p (by omega)]
    exact h.out_of_square a ne sq
  intro d
  rw [m.member p (by decide)]
  exact h.contains a ne sq (m.into _ (by decide)) (m.heavy d)

theorem Mark.layout : Layout c (link A f) := by
  refine ⟨m.type,fun i j => h.ok.symm _ _,fun i => h.ok.loopless _,fun i j => h.ok.binary _ _,
    fun _ a => m.lengths h a,m.triangle h,fun e => (m.regular e).2,?_,?_,
    fun _ _ => m.cap,fun _ _ _ _ => m.rule h,?_,m.order⟩
  · intro e;rw [m.count];exact m.small e
  · intro e;rw [m.count];exact m.large e
  intro e v j i r u a b hv p q
  have t := m.twins (by omega) hv
  have ne := m.ne (by omega : v < 18) (by omega : 1-v < 18) (by omega)
  exact m.overlap p q (h.meet t ne (m.square p) (m.square q))
end LeapsInBounds.Proofs.BookRamsey614
