module

public import LeapsInBounds.Proofs.BookRamsey614.Twins

@[expose] public section

/-!
# Cycles through deficient vertices
-/

namespace LeapsInBounds.Proofs.BookRamsey614

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o x y u v w : V}

variable (h : Root A o)
include h

theorem Root.noBoth (p : Twins A o x y) (s : Square A o x w u v)
    (d : y = x ∨ y = w) : False := by
  obtain ⟨sub,xw,b⟩ := h.onSquare s
  have t := h.few (h.positive p)
  have m := h.room _ sub
  change massOn A _ ≤ _ at m
  have units := p.units
  have := h.def_nonneg u
  have := h.def_nonneg v
  have := h.def_nonneg w
  have cost : 4 ≤ massOn A (points x w u v) := by
    split_ifs at units with eq
    · omega
    have f : y = w := d.resolve_left (Ne.symm eq)
    rw [f] at units
    omega
  have a : load A o = 4 := by omega
  have k := h.six p a
  let tag (i : V) := if i = u then (2:ℤ) else 0
  let tag' (i : V) := if i = v then (2:ℤ) else 0
  have r (i : V) (hi : i ∈ N A o) :
      A x i + A y i ≤ share A o i + tag i + tag' i := by
    have u0 := (h.rowShare o i).1
    have i1 := h.ok.binary x i
    have i2 := h.ok.binary y i
    unfold tag tag'
    split_ifs with iu iv
    all_goals try omega
    rename_i iv
    by_cases cx : i = x
    · rw [cx] at u0
      rcases d with f|f <;> rw [cx,f] <;> have z := h.ok.loopless x <;>
        have z' := h.ok.symm w x <;> omega
    by_cases cw : i = w
    · rw [cw] at u0
      rcases d with f|f <;> rw [cw,f] <;> have z := h.ok.loopless w <;> omega
    have e : i ∉ points x w u v := by simp [points,cx,cw,iu,iv]
    have l := h.outside _ sub hi e
    have j := h.small i
    have z := h.covers p hi (by omega)
    omega
  have q := sum_le_sum r
  have t1 : ∑ i ∈ N A o, tag i = 2 := by simp [tag,(mem_co.mp s.left).1]
  have t2 : ∑ i ∈ N A o, tag' i = 2 := by simp [tag',(mem_co.mp s.right).1]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,t1,t2] at q
  rw [sum_add_distrib] at k
  unfold localSum at k
  linarith! only [q,k]

theorem Root.smallLoad (p : Twins A o x y) (ne : x ≠ y) : load A o ≤ 3 := by
  have t := h.few (h.positive p)
  by_contra! b
  have a : load A o = 4 := by omega
  have c : (co A o x y).card ≤ 1 := by
    by_contra! z
    obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp z
    exact h.noBoth p ⟨p.first,p.second,ne,hu,hv,uv⟩ (Or.inr rfl)
  have k := h.six p a
  let tag (i : V) : ℤ := if A x i = 1 ∧ A y i = 1 then 1 else 0
  have r (i : V) (hi : i ∈ N A o) :
      A x i + A y i ≤ share A o i + loss A i + tag i := by
    have u0 := (h.rowShare o i).1
    have i1 := h.ok.binary x i
    have i2 := h.ok.binary y i
    have v := h.small i
    have l := h.covers p hi
    unfold tag
    split_ifs <;> omega
  have tc : ∑ i ∈ N A o, tag i = (co A o x y).card := by
    unfold tag co
    rw [sum_boole]
  have q := sum_le_sum r
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,tc] at q
  rw [sum_add_distrib] at k
  unfold localSum at k
  unfold load at a
  have d : ((co A o x y).card:ℤ) ≤ 1 := by omega
  linarith! only [q,k,a,d]

theorem Root.meet (p : Twins A o x y) (ne : x ≠ y) {j a b : V}
    (s : Square A o x w u v) (r : Square A o y j a b) :
    ¬ Disjoint (points x w u v) (points y j a b) := by
  intro d
  have t := h.smallLoad p ne
  have b1 := p.units
  rw [ite_eq_right ne] at b1
  obtain ⟨e,_,m⟩ := h.onSquare s
  obtain ⟨f,_,n⟩ := h.onSquare r
  have z := h.room _ (union_subset e f)
  rw [sum_union d] at z
  unfold massOn at m n
  have := h.def_nonneg w
  have := h.def_nonneg u
  have := h.def_nonneg v
  have := h.def_nonneg j
  have := h.def_nonneg a
  have := h.def_nonneg b
  omega

theorem Root.contains (p : Twins A o x y) (ne : x ≠ y)
    (s : Square A o x w u v) {j : V} (hj : j ∈ N A o) (m : 2 ≤ loss A j) :
    j ∈ points x w u v := by
  by_contra e
  have t := h.smallLoad p ne
  have b := p.units
  rw [ite_eq_right ne] at b
  obtain ⟨sub,_,r⟩ := h.onSquare s
  have := h.def_nonneg w
  have := h.def_nonneg u
  have := h.def_nonneg v
  have := h.outside _ sub hj e
  omega
end LeapsInBounds.Proofs.BookRamsey614
