module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart36 : List (ℕ × ℕ × ℕ) :=
  [(73275,62930,74055),(73275,62930,14680),(73275,62930,30305),(73275,62930,45930),(73275,62930,61555),(73275,62930,62930),(73275,62930,66055),(73275,62930,69180),(73275,62930,12930),(73275,62930,28555),(73275,62930,44180),(73275,62930,75430),(73275,62930,66680),(73275,62930,69805),(73275,62930,13555),(73275,62930,29180),(73275,62930,44805),(73275,62930,76055),(73275,62930,70430),(73275,62930,73555)]

theorem donePart36 :
    rowsPart36.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
