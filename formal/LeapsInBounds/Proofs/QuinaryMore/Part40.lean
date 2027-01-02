module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart40 : List (ℕ × ℕ × ℕ) :=
  [(73275,66055,77930),(73275,69180,73250),(73275,69180,73150),(73275,69180,73275),(73275,69180,72150),(73275,69180,72775),(73275,69180,73400),(73275,69180,64650),(73275,69180,67775),(73275,69180,70900),(73275,69180,74025),(73275,69180,14650),(73275,69180,30275),(73275,69180,45900),(73275,69180,61525),(73275,69180,77150),(73275,69180,73255),(73275,69180,72130),(73275,69180,72755),(73275,69180,73380)]

theorem donePart40 :
    rowsPart40.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
