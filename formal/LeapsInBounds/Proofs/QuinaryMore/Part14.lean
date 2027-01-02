module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart14 : List (ℕ × ℕ × ℕ) :=
  [(73250,77305,73150),(73250,77305,73275),(73250,77305,73400),(73250,77305,70900),(73250,77305,71930),(73250,77305,72555),(73250,77305,64430),(73250,77305,67555),(73250,77305,73805),(73250,77305,76930),(73250,77305,74180),(73250,77305,77305),(73250,77305,74805),(73275,73250,73250),(73275,73250,73150),(73275,73250,73275),(73275,73250,72150),(73275,73250,72775),(73275,73250,73400),(73275,73250,74025)]

theorem donePart14 :
    rowsPart14.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
