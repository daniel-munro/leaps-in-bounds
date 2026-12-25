module
public import LeapsInBounds.Proofs.B410.Prune

@[expose] public section

namespace LeapsInBounds.Proofs.B410.Gram

def part10 : List {xs : List ℕ // xs.all testA = true} := [
  ⟨[538],by decide +kernel⟩,
  ⟨[550],by decide +kernel⟩,
  ⟨[560],by decide +kernel⟩,
  ⟨[565],by decide +kernel⟩,
  ⟨[612,616,617,621,625,626,627,628,630,631,636,637],by decide +kernel⟩]
