module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart18 : List (ℕ × ℕ × ℕ) :=
  [(73275,72150,74055),(73275,72150,77180),(73275,72150,62930),(73275,72150,66055),(73275,72150,69180),(73275,72150,75430),(73275,72150,64180),(73275,72150,70430),(73275,72150,73555),(73275,72150,76680),(73275,72150,2930),(73275,72150,18555),(73275,72150,34180),(73275,72150,65430),(73275,72150,40430),(73275,72150,56055),(73275,72150,71680),(73275,72150,77930),(73275,72775,73250),(73275,72775,73150)]

theorem donePart18 :
    rowsPart18.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
