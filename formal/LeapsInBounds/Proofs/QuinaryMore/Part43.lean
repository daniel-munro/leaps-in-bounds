module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart43 : List (ℕ × ℕ × ℕ) :=
  [(73275,69180,76055),(73275,69180,64180),(73275,69180,67305),(73275,69180,14180),(73275,69180,29805),(73275,69180,45430),(73275,69180,61055),(73275,69180,76680),(73275,69180,67930),(73275,69180,14805),(73275,69180,30430),(73275,69180,46055),(73275,69180,61680),(73275,69180,77305),(73275,69180,15430),(73275,69180,31055),(73275,69180,77930),(73275,75430,73250),(73275,75430,73275),(73275,75430,72150)]

theorem donePart43 :
    rowsPart43.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
