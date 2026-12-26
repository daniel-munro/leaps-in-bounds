module
public import LeapsInBounds.Proofs.B410.Prune

@[expose] public section

namespace LeapsInBounds.Proofs.B410.Gram

def part1 : List {xs : List ℕ // xs.all testA = true} := [
  ⟨[16,32,34,49],by decide +kernel⟩,
  ⟨[52],by decide +kernel⟩,
  ⟨[53,80,132,133,134],by decide +kernel⟩,
  ⟨[136],by decide +kernel⟩,
  ⟨[144],by decide +kernel⟩,
  ⟨[177,179],by decide +kernel⟩,
  ⟨[180,192,193],by decide +kernel⟩,
  ⟨[194,197],by decide +kernel⟩]
