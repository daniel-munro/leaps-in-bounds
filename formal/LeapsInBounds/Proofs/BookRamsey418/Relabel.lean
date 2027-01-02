module

public import LeapsInBounds.Proofs.BookRamsey418.Attach
public import LeapsInBounds.Proofs.BookRamsey418.Dual

@[expose] public section

/-!
# Checking a proposed relabelling of a neighbourhood
-/

namespace LeapsInBounds.Proofs.BookRamsey418

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 43
variable {A : V → V → ℤ}


def relabel (n : ℕ) (i : I) := Fin.ofNat 16 (n >>> (4*i.val))

def matchesAt (G H : Pattern) (n : ℕ) : Prop :=
  ∀ i j, (relabel n i = relabel n j → i = j) ∧ G (relabel n i) (relabel n j) = H i j

instance (G H : Pattern) (n : ℕ) : Decidable (matchesAt G H n) := by
  unfold matchesAt; infer_instance

theorem via_map {G H : Pattern} (n : ℕ) (r : RuledOut H) (p : matchesAt G H n) : RuledOut G := by
  intro A o f h hk cl L
  have e : (fun i j => G (relabel n i) (relabel n j)) = H := by
    funext i j; exact (p i j).2
  have w := L.map (π:=relabel n) (fun i j => (p i j).1)
  rw [e] at w
  exact r h hk cl w

def ClosedCase (x : ℕ) := ∀ y < 2^17, Sparse (graph x y) → First (graph x y) →
    (∀ i, q (graph x y) i ≤ 3) → (∑ i, price (graph x y) i ≤ 112) → RuledOut (graph x y)

theorem by_table {x : ℕ} (L : List ℕ) (p : Grid.covered x L)
    (r : ∀ y ∈ L, RuledOut (graph x y)) : ClosedCase x := by
  intro y hy sp fr bd ub
  exact r y (Grid.complete p hy sp fr bd ub)

end LeapsInBounds.Proofs.BookRamsey418
