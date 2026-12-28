import LeapsInBounds.Proofs.Geo.Packed

namespace C1584.StarTable

/-- Swapping the endpoints of a repeated trace preserves the shared array. -/
def swapPair (i r : Nat) :=
  if r.testBit i == r.testBit (i+1) then r else r ^^^ (3 <<< i)

def addSwaps (i : Nat) (ts : List (List Nat)) := ts ++ ts.map (List.map (swapPair i))

open Lean in
macro "row8 " w:num : term => do
  let a := w.getNat
  if a ≥ 2^104 then Macro.throwError "template exceeds 104 bits"
  let xs : Array Term := (List.range 8).toArray.map fun j => quote ((a >>> (13*j)) % 8192)
  `([$xs,*])

/-- Two templates and twelve exceptional sides, with all three repeated
    pairs permuted independently. The reduction to this list is separate. -/
def catalog : List (List Nat) := addSwaps 4 (addSwaps 2 (addSwaps 0 [
  row8 0xe4b6496e332aa674a568ecc2d5,
  row8 0xe8b6296d3332a6b4a368dcc355,
  row8 0xe4b64d6c373aa6ad33a4ecc3d5,
  row8 0xe4b64d6c3b3aa6ad33a4ecc3d5,
  row8 0xe4b64d6c733aa6ad33a4ecc3d5,
  row8 0xe4b64d6cb33aa6ad33a4ecc3d5,
  row8 0xe4b64d6d333aa6ad33a4ecc3d5,
  row8 0xf0cf25b26b3aa6ad33a4ecc3d5,
  row8 0xe13e65ad553396ad27a4ecc6d5,
  row8 0xe16e65ad553396ad27a4ecc6d5,
  row8 0xe1ae65ad553396ad27a4ecc6d5,
  row8 0xe32e65ad553396ad27a4ecc6d5,
  row8 0xe52e65ad553396ad27a4ecc6d5,
  row8 0xf12e65ad553396ad27a4ecc6d5]))

def expand (r : Nat) :=
  if ((List.range 13).filter (r.testBit ·)).length == 6 then
    ((List.range 13).filter fun j => !r.testBit j).map fun j => r ||| 2^j
  else [r]

def FromCatalog (b : Fin 13 → Nat) : Prop :=
  ∃ t ∈ catalog, ∃ g : Nat → Nat, (∀ r ∈ t, g r ∈ expand r) ∧
    ∀ i : Fin 8, ∃ r ∈ t, ∀ j : Fin 13, (b j).testBit i.val = true → (g r).testBit j.val = true

end C1584.StarTable

namespace C1584.StarTable.ClassOne
/-- The two ordinary templates have four short rows each. The exceptional
    template has two short rows. All additions are independent. -/
def catalog : List (List Nat) := addSwaps 7 (addSwaps 4 (addSwaps 2 (addSwaps 0 [
  row8 0xd4b6466e4b4aa574a598eb44d5,
  row8 0xc6b62a6acb51a5acac98dd4695,
  row8 0xc8bdcaa9b54ad5732a652d2755])))

end C1584.StarTable.ClassOne

namespace C1584.Geo
open StarTable
def catalogTwo : List (List Nat) := addSwaps 7 (addSwaps 4 (addSwaps 2 (addSwaps 0 ([row8 0xd4b6466e4b4aa574a598eb44d5,
  row8 0xe8cea5a95d3256b32ba4eb46d5]))))

def catalogFour : List (List Nat) := addSwaps 4 (addSwaps 2 (addSwaps 0 ([row8 0xcace49a5ad2a9732b868bd4595,
  row8 0xd4b659b2b32e9716b6a8cb45d5,
  row8 0xd8ce59a56d0e9732b968f545d5,
  row8 0xf12e46eb552e996b39692cc5d5,
  row8 0xd2ce89a3ad1a96b2b468dd4695,
  row8 0xd1368663d31d66b2b568dd46d5,
  row8 0xd1ce19a72d1e9792b568dd46d5,
  row8 0xe92e86ed551e98eb35694cc6d5,
  row8 0xd0ee65a4cd1e97553595ab46d5])))

def catalogSix : List (List Nat) := addSwaps 10 (addSwaps 2 (addSwaps 0 ([row8 0xd0b6666d4b52a534a798db4555,
  row8 0xd1366a6d2b51a52ca758dd4565,
  row8 0xd1b6666d0b5aa734a798db4575,
  row8 0xd4ce65b2d3655b172b98bb45a5,
  row8 0xf12ea5b2735aa564a798cf45d5,
  row8 0xd8ce25ac4f5aa5b32ba4db45d5,
  row8 0xd94e29ac2f59a5ab2b64dd45e5,
  row8 0xcab64b6d2b66aacd2b6554c5e5])))

end C1584.Geo
