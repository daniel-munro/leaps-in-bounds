module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart30 : List (ℕ × ℕ × ℕ) :=
  [(73275,72755,70930),(73275,72755,74055),(73275,72755,77180),(73275,72755,62930),(73275,72755,66055),(73275,72755,69180),(73275,72755,72305),(73275,72755,75430),(73275,72755,63555),(73275,72755,66680),(73275,72755,69805),(73275,72755,72930),(73275,72755,76055),(73275,72755,64180),(73275,72755,67305),(73275,72755,70430),(73275,72755,73555),(73275,72755,76680),(73275,72755,64805),(73275,72755,67930)]

theorem donePart30 :
    rowsPart30.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
