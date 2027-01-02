module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart47 : List (ℕ × ℕ × ℕ) :=
  [(73275,77930,74025),(73275,77930,73255),(73275,77930,72130),(73275,77930,72755),(73275,77930,74005),(73275,77930,62930),(73275,77930,66055),(73275,77930,69180),(73275,77930,75430),(73275,77930,77930)]

theorem donePart47 :
    rowsPart47.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
