module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart46 : List (ℕ × ℕ × ℕ) :=
  [(73275,75430,64180),(73275,75430,67305),(73275,75430,70430),(73275,75430,73555),(73275,75430,76680),(73275,75430,2930),(73275,75430,18555),(73275,75430,34180),(73275,75430,65430),(73275,75430,21680),(73275,75430,37305),(73275,75430,68555),(73275,75430,40430),(73275,75430,56055),(73275,75430,71680),(73275,75430,77930),(73275,77930,73250),(73275,77930,73275),(73275,77930,72150),(73275,77930,72775)]

theorem donePart46 :
    rowsPart46.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
