module
public import LeapsInBounds.Proofs.B410.Prune

@[expose] public section

namespace LeapsInBounds.Proofs.B410.Gram

def part13 : List {xs : List ℕ // xs.all testA = true} := [
  ⟨[305,308],by decide +kernel⟩,
  ⟨[309,310,312],by decide +kernel⟩,
  ⟨[316,318,320,321,324],by decide +kernel⟩,
  ⟨[325,402,404,406,407],by decide +kernel⟩,
  ⟨[416,418,419,430,435,438],by decide +kernel⟩,
  ⟨[442,444,448,449],by decide +kernel⟩]
