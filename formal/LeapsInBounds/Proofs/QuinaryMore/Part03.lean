module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart03 : List (ℕ × ℕ × ℕ) :=
  [(73250,73275,62930),(73250,73275,66055),(73250,73275,69180),(73250,73275,72305),(73250,73275,75430),(73250,73275,70430),(73250,73275,73555),(73250,73275,76680),(73250,73275,74180),(73250,73275,77305),(73250,73275,77930),(73250,73400,73250),(73250,73400,73150),(73250,73400,73275),(73250,73400,73400),(73250,73400,64650),(73250,73400,67775),(73250,73400,70900),(73250,73400,77150),(73250,73400,73130)]

theorem donePart03 :
    rowsPart03.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
