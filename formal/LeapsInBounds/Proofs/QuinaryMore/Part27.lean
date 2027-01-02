module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart27 : List (ℕ × ℕ × ℕ) :=
  [(73275,72130,18555),(73275,72130,34180),(73275,72130,49805),(73275,72130,65430),(73275,72130,21680),(73275,72130,52930),(73275,72130,68555),(73275,72130,77930),(73275,72755,73250),(73275,72755,73150),(73275,72755,73275),(73275,72755,72150),(73275,72755,72775),(73275,72755,73400),(73275,72755,64650),(73275,72755,67775),(73275,72755,70900),(73275,72755,74025),(73275,72755,77150),(73275,72755,73130)]

theorem donePart27 :
    rowsPart27.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
