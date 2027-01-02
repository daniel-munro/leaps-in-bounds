module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart45 : List (ℕ × ℕ × ℕ) :=
  [(73275,75430,67780),(73275,75430,70905),(73275,75430,74030),(73275,75430,77155),(73275,75430,72180),(73275,75430,72805),(73275,75430,73430),(73275,75430,64680),(73275,75430,67805),(73275,75430,70930),(73275,75430,74055),(73275,75430,77180),(73275,75430,62930),(73275,75430,66055),(73275,75430,69180),(73275,75430,75430),(73275,75430,63555),(73275,75430,66680),(73275,75430,69805),(73275,75430,76055)]

theorem donePart45 :
    rowsPart45.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
