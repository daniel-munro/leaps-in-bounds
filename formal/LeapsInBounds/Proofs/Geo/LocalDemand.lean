import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union
open Finset

/-! A kernel proof of the local rejection rule and the final count.
    This file assumes the local tests. It contains no enumeration. -/
namespace C1584.LocalDemand
variable {V J : Type} [DecidableEq V] [Fintype V]

def through (I : Finset J) (R : J → Finset V) (v : V) : Finset J :=
  I.filter fun i => v ∈ R i

def covers (U : Finset (Finset V)) (I : Finset J) (R : J → Finset V) : Prop :=
  ∀ t ∈ U, ∃ i ∈ I, t ⊆ R i

def hood (U : Finset (Finset V)) (v : V) : Finset V :=
  (U.filter fun t => v ∈ t).biUnion id

def cost (U : Finset (Finset V)) (v : V) : ℕ :=
  if (hood U v).card = 0 then 0 else if (hood U v).card ≤ 7 then 1 else 2

def demand (U : Finset (Finset V)) : ℕ := ∑ v, cost U v

theorem incidence (I : Finset J) (R : J → Finset V) :
    ∑ v, (through I R v).card = ∑ i ∈ I, (R i).card := by
  calc
    _ = ∑ v : V, ∑ i ∈ I, if v ∈ R i then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro v _
      rw [← sum_filter]
      simp [through]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      simp

variable {U : Finset (Finset V)} {I : Finset J} {R : J → Finset V}

omit [Fintype V] in
theorem neighbor (hc : covers U I R) (v : V) {x : V} (hx : x ∈ hood U v) :
    ∃ i ∈ through I R v, x ∈ R i := by
  obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hx
  obtain ⟨hut,hvt⟩ := mem_filter.mp ht
  obtain ⟨i,hi,hsub⟩ := hc t hut
  exact ⟨i, mem_filter.mpr ⟨hi,hsub hvt⟩,hsub hxt⟩

omit [Fintype V] in
theorem single (hc : covers U I R) {v : V} (hs : (through I R v).card = 1) :
    ∃ i ∈ I, hood U v ⊆ R i := by
  obtain ⟨i,hi⟩ := card_eq_one.mp hs
  have hm : i ∈ through I R v := by rw [hi]; exact mem_singleton_self i
  refine ⟨i, (mem_filter.mp hm).1, ?_⟩
  intro x hx
  obtain ⟨j,hj,hjx⟩ := neighbor hc v hx
  rw [hi,mem_singleton] at hj
  exact hj ▸ hjx

omit [Fintype V] in
theorem cost_le (hc : covers U I R) (hr : ∀ i ∈ I, (R i).card = 7) (v : V) :
    cost U v ≤ (through I R v).card := by
  unfold cost
  split
  · exact Nat.zero_le _
  next hn =>
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
    obtain ⟨i,hi,_⟩ := neighbor hc v hx
    have hp := card_pos.mpr (show (through I R v).Nonempty from ⟨i,hi⟩)
    split
    · omega
    next h =>
      by_contra ht
      obtain ⟨j,hj,hs⟩ := single hc (v := v) (by omega)
      exact h ((card_le_card hs).trans (hr j hj).le)

theorem total (I : Finset J) (R : J → Finset V) (b : ℕ)
    (hr : ∀ i ∈ I, (R i).card = b) : ∑ v, (through I R v).card = I.card * b := by
  rw [incidence, sum_congr rfl hr, sum_const]
  simp

theorem budget (hc : covers U I R) (hr : ∀ i ∈ I, (R i).card = 7) :
    demand U ≤ I.card * 7 := by
  rw [← total I R 7 hr]
  exact sum_le_sum fun v _ => cost_le hc hr v

def remaining (U : Finset (Finset V)) (v : V) :=
  U.filter fun t => ¬ t ⊆ hood U v

/-- At equality a closed neighborhood of size seven is an entire row. -/
theorem forced [DecidableEq J] (hc : covers U I R) (hr : ∀ i ∈ I, (R i).card = 7)
    (he : demand U = I.card * 7) {v : V} (hv : (hood U v).card = 7) :
    demand (remaining U v) ≤ (I.card - 1) * 7 := by
  rw [← total I R 7 hr] at he
  have hvdeg : (through I R v).card = 1 := by
    have h := (sum_eq_sum_iff_of_le (s := univ)
      (fun w _ => cost_le hc hr w)).mp he v (mem_univ _)
    simpa [cost,hv] using h.symm
  obtain ⟨i,hi,hs⟩ := single hc hvdeg
  have heq := eq_of_subset_of_card_le hs (by rw [hr i hi,hv])
  have hc' : covers (remaining U v) (I.erase i) R := by
    intro t ht
    obtain ⟨htU,hn⟩ := mem_filter.mp ht
    obtain ⟨j,hj,hsub⟩ := hc t htU
    refine ⟨j, mem_erase.mpr ⟨?_,hj⟩,hsub⟩
    intro e
    subst j
    rw [heq] at hn
    exact hn hsub
  rw [← card_erase_of_mem hi]
  exact budget hc' (fun j hj => hr _ (mem_erase.mp hj).2)

def rejects (U : Finset (Finset V)) (h : ℕ) : Prop :=
  h * 7 < demand U ∨
  (demand U = h * 7 ∧ ∃ v, (hood U v).card = 7 ∧ (h - 1) * 7 < demand (remaining U v))

theorem exceeds [DecidableEq J] (hc : covers U I R) (hr : ∀ i ∈ I, (R i).card = 7)
    {h : ℕ} (ht : rejects U h) : h < I.card := by
  have hb := budget hc hr
  rcases ht with lt | ⟨he,v,hv,ht⟩
  · omega
  · by_contra hcI
    have hcard : I.card = h := by omega
    subst h
    exact (Nat.not_lt_of_ge (forced hc hr he hv)) ht

abbrev P := Fin 13

/-- The local tests exclude six residual eight-sets. U z may be a subset
    of the triples actually missed at z. -/
theorem noSix (A : Fin 7 → Finset P) (R : Fin 6 → Finset P)
    (U : P → Finset (Finset P))
    (ha : ∀ i, (A i).card = 6) (hr : ∀ i, (R i).card = 8)
    (ha3 : ∀ z, 3 ≤ (through univ A z).card)
    (hc : ∀ z, covers (U z) (through univ R z) (fun i => (R i).erase z))
    (ht : ∀ z, rejects (U z) (if (through univ A z).card = 3 then 3 else 2)) :
    False := by
  have h : ∀ z : P, 7 ≤ (through univ A z).card + (through univ R z).card := by
    intro z
    have h7 : ∀ i ∈ through univ R z, ((R i).erase z).card = 7 := by
      intro i hi
      rw [card_erase_of_mem (mem_filter.mp hi).2, hr i]
    have hh := exceeds (hc z) h7 (ht z)
    have := ha3 z
    split at hh <;> omega
  have bound := sum_le_sum (s := univ) (fun z _ => h z)
  rw [sum_add_distrib, total _ A 6 (fun i _ => ha i),
    total _ R 8 (fun i _ => hr i), sum_const] at bound
  simp [P] at bound

end C1584.LocalDemand
