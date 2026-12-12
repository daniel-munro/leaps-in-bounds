module

public import LeapsInBounds.Proofs.U13.Common

@[expose] public section
namespace LeapsInBounds.Proofs.U13
open Finset LeapsInBounds.UnitDistance LeapsInBounds.Proofs.U10

structure Split (s : Finset Plane) (o : Plane) (a b : Finset Plane) : Prop where
  part : a ∪ b = near o s
  apart : Disjoint a b
  order : b.card ≤ a.card
  edgesA : unitPairs a + 1 = a.card
  edgesB : unitPairs b + 1 = b.card
  mixed : ∀ x ∈ doubles s o, (near x a).card = 1 ∧ (near x b).card = 1

structure Grid (s : Finset Plane) (o : Plane) (a b : Finset Plane) : Prop extends Split s o a b where
  rows : a.card = 3
  columns : b.card = 2
  count : (doubles s o).card = 6
  full : ∀ u ∈ a, ∀ v ∈ b, ∃ x ∈ doubles s o, dist x u = 1 ∧ dist x v = 1

end LeapsInBounds.Proofs.U13
