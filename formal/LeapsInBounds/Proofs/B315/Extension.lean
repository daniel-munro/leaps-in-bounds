module

public meta import LeapsInBounds.Proofs.B315.Weights

/-!
A pair term has four free vertices. Evaluate the first mask's four
possibilities separately and check each partial sum by kernel reduction.
The input for a pair is a 6-bit length followed by entries consisting
of a weight and a 32-coordinate array, d = 10 as in `Weights`.
-/

public meta section
namespace LeapsInBounds.Proofs.B315.Packed
open Lean Elab Command

/-- Each 64-bit slot has a presence bit, an omitted slot means coefficient zero. -/
elab "coefficients " n:num s:str : term => do
  let read : Read Nat := do
    let mut result := 0
    for i in [:n.getNat] do
      let a ← bits 1
      let b ← if a==0 then pure (2^63) else bits 64
      result := result + (b <<< (64*i))
    return result
  let (w,r) := read.run (data s.getString)
  if r != 0 then throwError "extra coefficients"
  return mkNatLit w

/-- A 16-bit unrooted index and six four-bit permutation digits per entry. -/
elab "permutations " n:num s:str : term => do
  let (xs,r) := (many n.getNat (bits 40)).run (data s.getString)
  if r != 0 then throwError "extra permutations"
  return toExpr xs

private def adj := "(by funext j k; fin_cases j <;> fin_cases k <;> rfl)"

private def pair (d i : Nat) (s : String) : CommandElabM Unit := do
  let (xs,r) := (vecs 10 32).run (data s)
  if r != 0 then throwError "extra pair weights"
  let marked := d != 0
  let p := if marked then "R" else "U"
  let name := if marked then s!"Bridge{d}Q{i}" else "BridgeUQ0"
  let list := name ++ "list"
  emit s!"def {list} : List (ℕ × ℕ) := {xs}"
  let cost := if marked then s!"extension2 {i} rate{d} {list}" else s!"pairTerms 34 2 {list}"
  let f := s!"2 {p}e3 {p}e4 {p}e5 ({p}e2[{i}]?.getD []) ({cost})"
  emit s!"def {name}fn := fourthGroup {f}"
  let mut args := ""
  let mut proofs := ""
  for j in [:4] do
    let u := s!"{name}part{j}"
    emit s!"def {u} : Packet := fromPair (eval% toPair ({name}fn {j}))"
    emit s!"theorem {u}_ok : {name}fn {j} = {u} := by decide +kernel"
    args := args ++ " " ++ u
    proofs := proofs ++ " " ++ u ++ "_ok"
  emit s!"def {name} : Packet := parts{args}"
  let typ := if marked then s!"Bounded (F A S 6 R6) {name} (-bill2 A S rate{d} {i})"
    else s!"Nonpos (F A univ 6 U6) {name}"
  let rule := if marked then "pair_packet" else "unmarked_pair"
  let more := if marked then s!"{i} {adj} rate{d} " else ""
  let params := if marked then "{S : Finset V} " else ""
  emit (s!"theorem {name}_ok " ++ "{A : M} " ++ params ++ s!"(h : Avoid A) : {typ} := by\n" ++
    s!"  have eq : fourPack {f} = {name} := split4 (f:={name}fn){proofs}\n  rw [←eq]\n" ++
    s!"  exact {rule} h {p}stage2 {p}stage3 {p}stage4 {p}stage5 (i:={i}) (by decide) {more}{list}")

elab "pair_rows " d:num i:num s:str : command => pair d.getNat i.getNat s.getString

elab "triangle_rows " n:num : command => do
  let d := n.getNat
  let v := s!"Bridge{d}T"
  emit s!"def {v}raw := triplePack 3 Re4 Re5 (Re3[5]?.getD []) rate{d}.t"
  emit s!"def {v} : Packet := fromPair (eval% toPair {v}raw)"
  emit (s!"theorem {v}_ok " ++ "{A : M} {S : Finset V} (h : Avoid A) : " ++
    s!"Bounded (F A S 6 R6) {v} (-bill3 A S rate{d}) := by\n" ++
    s!"  have eq : {v}raw = {v} := by decide +kernel\n  rw [←eq]\n" ++
    s!"  exact face_packet h Rstage3 Rstage4 Rstage5 (i:=5) (by decide) {adj} rate{d}")

end LeapsInBounds.Proofs.B315.Packed
