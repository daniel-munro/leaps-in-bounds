module

public import LeapsInBounds.Proofs.BookRamsey614.Degree
public import LeapsInBounds.Proofs.BookRamsey614.Nineteen.Pay

@[expose] public section

/-!
# The maximum red degree when avoiding books of sizes six and fourteen
-/

namespace LeapsInBounds.Proofs.BookRamsey614

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 41
variable {A : V → V → ℤ}

theorem exact_max (h : Avoiding 5 13 A) (o : V) (mx : ∀ x, deg A x ≤ deg A o) : deg A o = 18 := by
  have up := max_degree h o mx
  have lo := max_lower h o mx
  have ne : deg A o ≠ 19 := fun he => BookRamsey614.Nineteen.no_top h o mx (Or.inr ⟨rfl,rfl,he⟩)
  omega

end LeapsInBounds.Proofs.BookRamsey614
