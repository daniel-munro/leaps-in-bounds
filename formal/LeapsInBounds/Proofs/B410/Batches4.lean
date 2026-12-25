module
public import LeapsInBounds.Proofs.B410.Prune

@[expose] public section

namespace LeapsInBounds.Proofs.B410.Gram

def part4 : List {xs : List ℕ // xs.all testA = true} := [
  ⟨[240],by decide +kernel⟩,
  ⟨[245,248,252,258,272,273],by decide +kernel⟩,
  ⟨[274,277],by decide +kernel⟩,
  ⟨[288],by decide +kernel⟩,
  ⟨[304],by decide +kernel⟩,
  ⟨[313],by decide +kernel⟩,
  ⟨[315],by decide +kernel⟩]
