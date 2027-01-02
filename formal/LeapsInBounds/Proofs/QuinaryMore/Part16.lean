module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart16 : List (ℕ × ℕ × ℕ) :=
  [(73275,73250,76680),(73275,73250,74180),(73275,73250,77305),(73275,73250,77930),(73275,73275,73250),(73275,73275,73275),(73275,73275,72150),(73275,73275,72775),(73275,73275,74025),(73275,73275,73255),(73275,73275,72130),(73275,73275,72755),(73275,73275,74005),(73275,73275,62930),(73275,73275,66055),(73275,73275,69180),(73275,73275,75430),(73275,73275,77930),(73275,72150,73250),(73275,72150,73275)]

theorem donePart16 :
    rowsPart16.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
