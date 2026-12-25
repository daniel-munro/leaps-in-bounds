module
public import LeapsInBounds.Proofs.B410.Prune

@[expose] public section

namespace LeapsInBounds.Proofs.B410.Gram

def part3 : List {xs : List ℕ // xs.all testA = true} := [
  ⟨[208,209],by decide +kernel⟩,
  ⟨[211],by decide +kernel⟩,
  ⟨[213,220,221,225],by decide +kernel⟩,
  ⟨[226],by decide +kernel⟩]

def part16 : List {xs : List ℕ // xs.all testA = true} := [
  ⟨[530],by decide +kernel⟩,
  ⟨[537],by decide +kernel⟩,
  ⟨[544,548],by decide +kernel⟩,
  ⟨[549],by decide +kernel⟩]
