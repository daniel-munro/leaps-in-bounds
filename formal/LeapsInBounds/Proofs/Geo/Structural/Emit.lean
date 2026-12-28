import LeapsInBounds.Proofs.Geo.Structural.Advice
open Lean
namespace C1584.Geo.Structural

private def nsLit (ns : List Nat) : MacroM Term := do
  let xs := ns.toArray.map (fun n => (quote n : Term))
  `([$xs,*])

private def literal : Plan → MacroM Term
  | .empty i => `(Plan.empty $(quote i))
  | .sum => `(Plan.sum)
  | .row i => `(Plan.row $(quote i))
  | .cut i m y n => do `(Plan.cut $(quote i) $(quote m) $(← literal y) $(← literal n))
  | .miss i j k => `(Plan.miss $(quote i) $(quote j) $(quote k))
  | .par i j k => `(Plan.par $(quote i) $(quote j) $(quote k))
  | .plain f => do `(Plan.plain $(← nsLit f))
  | .draw f b => do `(Plan.draw $(← nsLit f) $(← nsLit b))

/- class index, offset in the deduplicated roster, number of jobs, number
   of low grids, and drawing advice with a high sentinel bit. -/
macro "gridBatch " tag:ident cat:ident k:num start:num count:num gridsN:num tape:num : command => do
  let j := k.getNat
  let traces := C1584.Packed.representatives ⟨j%6, Nat.mod_lt _ (by decide)⟩
  let jobs := ((Advice.jobs traces).drop start.getNat).take count.getNat
  let (plans,tail) := (Advice.decode jobs).run tape.getNat
  unless jobs.length == count.getNat && plans.length == gridsN.getNat && tail == 1 do
    Macro.throwError "wrong batch size or unused advice"
  let name := tag.getId.toString
  let id := fun s => mkIdent (Name.mkSimple s)
  let tickets := id ("tickets" ++ name)
  let steps := id ("steps" ++ name)
  let proofId := id ("done" ++ name)
  let pairs ← jobs.toArray.mapM fun (a,b) => do `(($(← nsLit a),$(← nsLit b)))
  let mut decls : Array Command := #[]
  let mut ids : Array Term := #[]
  for (p,i) in plans.zipIdx do
    let n := id ("plan" ++ name ++ "_" ++ toString i)
    ids := ids.push n
    decls := decls.push (← `(command|private noncomputable def $n : Plan := $(← literal p)))
  decls := decls.push (← `(command|def $tickets : Jobs := [$pairs,*]))
  decls := decls.push (← `(command|private noncomputable def $steps : List Plan := [$ids,*]))
  decls := decls.push (← `(command|theorem $proofId : Done (C1584.Packed.representatives $k) $cat $tickets := by
    refine ⟨$steps,?_⟩
    decide +kernel))
  return ⟨mkNullNode (decls.map (·.raw))⟩
end C1584.Geo.Structural
