import LeapsInBounds.Proofs.RamseyPointsPack

namespace LeapsInBounds.Proofs.FlagSeven

/- Each character is one base 92 digit, low end first. Printable ASCII except
   double quote and backslash. Headers and products use the registry layout.
   In a compressed square a coefficient is a literal or an optional negation
   of an earlier coefficient (slot zero represents zero). This elaborator
   only emits a natural number. The existing checker verifies that number. -/
open Lean in
elab "fg% " s:str : term => do
  let mut d := s.getString.foldr (fun c n =>
    let z := c.toNat
    if z < 33 then n else n*92 + (z - (if z < 34 then 33 else if z < 92 then 34 else 35))) 0
  let mut v := d % 512
  let mut shift := 9
  let w := v / 16
  d := d >>> 9
  let blocks := v % 16
  for _ in [:blocks] do
    let count := (d >>> 22) % 256
    v := v + ((d % 2^30) <<< shift)
    shift := shift + 30
    d := d >>> 30
    for _ in [:count] do
      let len := d % 32
      let bits := (d >>> 5) % 32
      v := v + ((d % 1024) <<< shift)
      shift := shift + 10
      let packed := (d >>> 10) % 2
      d := d >>> 11
      let mut vals := #[0]
      for _ in [:len] do
        let mut x := 0
        if packed == 1 && d % 2 == 1 then
          x := vals[(d / 4) % 16]!
          if (d / 2) % 2 == 1 then
            x := if x % 2 == 0 then x - 1 else x + 1
          d := d >>> 6
        else
          x := (d >>> packed) % 2^bits
          d := d >>> (bits + packed)
        vals := vals.push x
        v := v + (x <<< shift)
        shift := shift + bits
    let k := 12 + (d % 4096) * (w + 21)
    v := v + ((d % 2^k) <<< shift)
    d := d >>> k
    shift := shift + k
  return mkRawNatLit v

end LeapsInBounds.Proofs.FlagSeven
