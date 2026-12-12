module

public import LeapsInBounds.Proofs.UnitDistanceNine
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic.Linarith
import all LeapsInBounds.Proofs.UnitDistanceEight

/-!
# Neighborhood counting for planar unit distances

The local definitions and the deletion and circle lemmas below follow
`UnitDistanceEight`. Those helpers are private to the eight-point module.
-/

@[expose] public section
namespace LeapsInBounds.Proofs.U10
open LeapsInBounds.UnitDistance Finset
open Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def near (v : Plane) (s : Finset Plane) := s.filter (fun x => dist v x = 1)

@[simp] theorem mem_near {v x : Plane} {s : Finset Plane} :
    x ∈ near v s ↔ x ∈ s ∧ dist v x = 1 := by simp [near]

theorem near_subset (v : Plane) (s : Finset Plane) : near v s ⊆ s := filter_subset _ _

@[simp] theorem not_self_near (v : Plane) (s : Finset Plane) : v ∉ near v s := by simp

theorem erase_count (s : Finset Plane) {v : Plane} (hv : v ∈ s) :
    unitPairs (s.erase v) + (near v s).card = unitPairs s :=
  UnitDistanceEight.erase_count s hv

theorem circle_bound {o : Plane} {s : Finset Plane}
    (hu : ∀ x ∈ s, dist x o = 1) (hpos : s.Nonempty) (hsize : s.card ≤ 5) :
    unitPairs s + 1 ≤ s.card :=
  UnitDistanceEight.circle_bound hu hpos hsize

theorem common_bound {o x : Plane} (hx : x ≠ o) {n : Finset Plane}
    (u : ∀ z ∈ n, dist z o = 1) : (near x n).card ≤ 2 :=
  UnitDistanceEight.common_bound hx u

theorem near_insert_card (v x : Plane) (s : Finset Plane) (hx : x ∉ s) :
    (near v (insert x s)).card = (if dist v x = 1 then 1 else 0) + (near v s).card :=
  UnitDistanceEight.near_insert_card v x s hx

theorem degree_sum (s : Finset Plane) : ∑ x ∈ s, (near x s).card = 2 * unitPairs s := by
  let G := unitDistanceGraph (s : Set Plane)
  have de : (∑ v : s, G.degree v) = 2 * G.edgeFinset.card := by
    convert! G.sum_degrees_eq_twice_card_edges
  have localDegree (v : s) : G.degree v = (near v.val s).card :=
    UnitDistanceEight.degree_near s v
  have h : (∑ v : s, (near v.val s).card) = 2 * unitPairs s := by
    simp only [localDegree] at de
    simpa only [unitPairs, Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset,
      G] using de
  exact (Finset.sum_attach s (fun v => (near v s).card)).symm.trans h

theorem cross_sum (s t : Finset Plane) :
    ∑ x ∈ s, (near x t).card = ∑ y ∈ t, (near y s).card := by
  simp only [near, Finset.card_filter]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [dist_comm]

theorem near_union (v : Plane) {s t : Finset Plane} (h : Disjoint s t) :
    (near v (s ∪ t)).card = (near v s).card + (near v t).card := by
  have hd : Disjoint (near v s) (near v t) :=
    h.mono (near_subset v s) (near_subset v t)
  unfold near at hd ⊢
  rw [Finset.filter_union, Finset.card_union_of_disjoint hd]

end LeapsInBounds.Proofs.U10
