module

public import LeapsInBounds.Proofs.MapFoldingIntervals

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingParallel.TwoByFive

open Folding MapFoldingEnumeration MapFoldingPacked MapFoldingIntervals

def prefixTable : List (List Rule) :=
  [[],
   [],
   [⟨16, 4096, 1, 256⟩, ⟨256, 4096, 1, 16⟩],
   []]

def suffixTable : List (List Rule) :=
  [[⟨4096, 1048576, 256, 65536⟩, ⟨65536, 1048576, 1, 16⟩, ⟨65536, 1048576, 256, 4096⟩],
   [⟨65536, 16777216, 1, 256⟩, ⟨65536, 16777216, 16, 4096⟩],
   [⟨1048576, 268435456, 1, 256⟩, ⟨1048576, 268435456, 16, 4096⟩, ⟨1048576, 268435456, 65536, 16777216⟩, ⟨16777216, 268435456, 1, 16⟩, ⟨16777216, 268435456, 256, 4096⟩, ⟨16777216, 268435456, 65536, 1048576⟩],
   [⟨16777216, 4294967296, 256, 65536⟩, ⟨16777216, 4294967296, 4096, 1048576⟩],
   [⟨268435456, 68719476736, 256, 65536⟩, ⟨268435456, 68719476736, 4096, 1048576⟩, ⟨268435456, 68719476736, 16777216, 4294967296⟩, ⟨4294967296, 68719476736, 1, 16⟩, ⟨4294967296, 68719476736, 256, 4096⟩, ⟨4294967296, 68719476736, 65536, 1048576⟩, ⟨4294967296, 68719476736, 16777216, 268435456⟩]]

theorem table_eq :
    ((schedule (rules 5 2) 1 9).map (·.map packRule)) =
      prefixTable ++ suffixTable := by decide +kernel

def totals (xs : List ℕ) : ℕ :=
  (xs.map fun x => countGaps suffixTable 5 x 1048576).sum

end LeapsInBounds.Proofs.MapFoldingParallel.TwoByFive
