module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart42 : List (ℕ × ℕ × ℕ) :=
  [(73275,69180,73930),(73275,69180,14555),(73275,69180,30180),(73275,69180,61430),(73275,69180,62930),(73275,69180,66055),(73275,69180,69180),(73275,69180,72305),(73275,69180,12930),(73275,69180,28555),(73275,69180,44180),(73275,69180,59805),(73275,69180,75430),(73275,69180,63555),(73275,69180,66680),(73275,69180,72930),(73275,69180,13555),(73275,69180,29180),(73275,69180,44805),(73275,69180,60430)]

theorem donePart42 :
    rowsPart42.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
