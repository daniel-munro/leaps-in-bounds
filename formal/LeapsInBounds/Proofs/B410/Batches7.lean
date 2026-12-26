module
public import LeapsInBounds.Proofs.B410.Prune

@[expose] public section

namespace LeapsInBounds.Proofs.B410.Gram

def part7 : List {xs : List ℕ // xs.all testA = true} := [
  ⟨[411],by decide +kernel⟩,
  ⟨[464,465,469,475,477],by decide +kernel⟩,
  ⟨[481,513,514,515],by decide +kernel⟩,
  ⟨[517],by decide +kernel⟩,
  ⟨[529],by decide +kernel⟩]
