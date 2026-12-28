module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Card

@[expose] public section

open Finset

namespace C1584

abbrev Point := Fin 15
abbrev Family := Finset (Finset Point)
abbrev Rows := Fin 6 → Finset Point

/-- For a pair of different points, record each further point demanded by
some uncovered set through the pair. The diagonal contributes nothing. -/
def third (U : Family) (i j : Point) : Finset Point :=
  if i = j then ∅ else
    univ.filter fun k => k ≠ i ∧ k ≠ j ∧
      ∃ q ∈ U, i ∈ q ∧ j ∈ q ∧ k ∈ q

def demand (U : Family) (i : Point) : ℕ :=
  ((∑ j : Point, ((third U i j).card + 5) / 6) + 6) / 7

def covers (R : Rows) (U : Family) : Prop :=
  ∀ q ∈ U, ∃ u, q ⊆ R u

def atPoint (R : Rows) (i : Point) : Finset (Fin 6) :=
  univ.filter fun u => i ∈ R u

def atPair (R : Rows) (i j : Point) : Finset (Fin 6) :=
  (atPoint R i).filter fun u => j ∈ (R u).erase i

/-- A row index can occur even if two indexed rows have identical sets. -/
private theorem incidence (S : Finset (Fin 6)) (f : Fin 6 → Finset Point) :
    (∑ j : Point, (S.filter fun u => j ∈ f u).card) =
      ∑ u ∈ S, (f u).card := by
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [← Finset.sum_filter]
  simp

theorem pairBound {U : Family} {R : Rows}
    (sz : ∀ u, (R u).card = 8) (cov : covers R U) (i j : Point) :
    ((third U i j).card + 5) / 6 ≤ (atPair R i j).card := by
  by_cases hij : i = j
  · rw [third, ite_eq_left hij, Finset.card_empty]
    omega
  let f : Fin 6 → Finset Point := fun u => ((R u).erase i).erase j
  have sub : third U i j ⊆ (atPair R i j).biUnion f := by
    intro k hk
    rw [third, ite_eq_right hij] at hk
    obtain ⟨_, hki, hkj, q, hq, hi, hj, hkq⟩ := Finset.mem_filter.mp hk
    obtain ⟨u, hu⟩ := cov q hq
    have hui : u ∈ atPoint R i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu hi⟩
    have huij : u ∈ atPair R i j :=
      Finset.mem_filter.mpr ⟨hui, Finset.mem_erase.mpr ⟨Ne.symm hij, hu hj⟩⟩
    exact Finset.mem_biUnion.mpr ⟨u, huij,
      Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, hu hkq⟩⟩⟩
  have size : ∀ u ∈ atPair R i j, (f u).card ≤ 6 := by
    intro u hu
    have hu' : u ∈ atPoint R i ∧ j ∈ (R u).erase i := Finset.mem_filter.mp hu
    have hui : i ∈ R u := (Finset.mem_filter.mp hu'.1).2
    change (((R u).erase i).erase j).card ≤ 6
    rw [Finset.card_erase_of_mem hu'.2, Finset.card_erase_of_mem hui, sz u]
  have h := (Finset.card_le_card sub).trans
    (Finset.card_biUnion_le_card_mul (atPair R i j) f 6 size)
  omega

theorem pointBound {U : Family} {R : Rows}
    (sz : ∀ u, (R u).card = 8) (cov : covers R U) (i : Point) :
    demand U i ≤ (atPoint R i).card := by
  have h : (∑ j : Point, ((third U i j).card + 5) / 6) ≤
      (atPoint R i).card * 7 := by
    calc
      _ ≤ ∑ j : Point, (atPair R i j).card :=
        Finset.sum_le_sum fun j _ => pairBound sz cov i j
      _ = ∑ u ∈ atPoint R i, ((R u).erase i).card :=
        incidence (atPoint R i) (fun u => (R u).erase i)
      _ = ∑ _u ∈ atPoint R i, (7 : ℕ) := by
        refine Finset.sum_congr rfl ?_
        intro u hu
        have hui : i ∈ R u := (Finset.mem_filter.mp hu).2
        rw [Finset.card_erase_of_mem hui, sz u]
      _ = _ := by simp
  unfold demand
  omega

/-- Six eight-sets covering U can supply at most 48 units of demand. -/
theorem residualBound {U : Family} {R : Rows}
    (sz : ∀ u, (R u).card = 8) (cov : covers R U) :
    (∑ i : Point, demand U i) ≤ 48 := by
  calc
    _ ≤ ∑ i : Point, (atPoint R i).card :=
      Finset.sum_le_sum fun i _ => pointBound sz cov i
    _ = ∑ u : Fin 6, (R u).card := incidence univ R
    _ = 48 := by simp [sz]

/-- This implication still requires a proof of the demand lower bound for
every admissible pair of links in the original problem. -/
theorem obstruction (U : Family) (large : 49 ≤ ∑ i : Point, demand U i)
    (R : Rows) (sz : ∀ u, (R u).card = 8) : ¬ covers R U := by
  intro cov
  have h := residualBound sz cov
  omega

end C1584
