module
public meta import Lean
public meta import LeapsInBounds.Proofs.TripleSix.Pack

public meta section
namespace LeapsInBounds.Proofs.TripleSix.Generate
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0


/-! Split the verified search into subtrees. A path record gives the
parent index (10 bits) and its outgoing support (9 bits). A leaf
result names a path and the number of columns still to explore. -/
elab "subtrees% " n:num s:str : command => do
  let mut i := 1
  for r in digits (unpack s.getString) n.getNat 19 do
    emit s!"def path{i} : State := nextState path{r%1024} {r/1024}"
    i := i+1

elab "solveSubtrees% " n:num s:str : command => do
  for r in digits (unpack s.getString) n.getNat 14 do
    let i := r%1024
    emit s!"theorem done{i} : Covers accepts {r/1024} path{i} := tested (by decide +kernel)"

end LeapsInBounds.Proofs.TripleSix.Generate
