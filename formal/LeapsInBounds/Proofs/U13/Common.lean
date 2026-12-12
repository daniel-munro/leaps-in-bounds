module

public import LeapsInBounds.Proofs.UnitDistanceTwelve

@[expose] public section
namespace LeapsInBounds.Proofs.U13
open Finset LeapsInBounds.UnitDistance LeapsInBounds.Proofs.U10
open Classical

noncomputable def outside (s : Finset Plane) (o : Plane) := s.erase o \ near o s

@[simp] theorem mem_outside {s : Finset Plane} {o x : Plane} :
    x ∈ outside s o ↔ (x ≠ o ∧ x ∈ s) ∧ dist o x ≠ 1 := by
  simp only [outside, mem_sdiff, mem_erase, mem_near]
  grind

structure Counter (s : Finset Plane) : Prop where
  size : s.card = 13
  edges : 31 ≤ unitPairs s
  lower : ∀ x ∈ s, 4 ≤ (near x s).card
  independent : ∀ x ∈ s, ∀ y ∈ s, (near x s).card = 4 → (near y s).card = 4 → dist x y ≠ 1

structure Good (s : Finset Plane) (o : Plane) : Prop extends Counter s where
  center : o ∈ s
  five : (near o s).card = 5
  weight : 24 ≤ ∑ x ∈ near o s, (near x s).card
  bound : ∀ x ∈ near o s, (near x s).card ≤ 5
  special : ∀ x ∈ outside s o, 6 ≤ (near x s).card →
    (near x (near o s)).card = 2 ∧ ∃ y ∈ near x (near o s), (near y s).card = 4

noncomputable def doubles (s : Finset Plane) (o : Plane) :=
  (outside s o).filter (fun x => (near x (near o s)).card = 2)

@[simp] theorem mem_doubles {s : Finset Plane} {o x : Plane} :
    x ∈ doubles s o ↔ x ∈ outside s o ∧ (near x (near o s)).card = 2 := mem_filter

def Pure (s : Finset Plane) (o x : Plane) : Prop :=
  ∃ a ∈ near x (near o s), ∃ b ∈ near x (near o s), a ≠ b ∧ phase o a = phase o b

end LeapsInBounds.Proofs.U13
