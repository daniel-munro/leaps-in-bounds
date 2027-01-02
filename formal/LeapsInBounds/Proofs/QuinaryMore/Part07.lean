module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart07 : List (ℕ × ℕ × ℕ) :=
  [(73250,71930,67930),(73250,71930,74180),(73250,71930,77305),(73250,71930,2930),(73250,71930,18555),(73250,71930,49805),(73250,71930,21680),(73250,71930,37305),(73250,71930,52930),(73250,71930,59180),(73250,71930,74805),(73250,72555,73250),(73250,72555,73150),(73250,72555,73275),(73250,72555,73400),(73250,72555,64650),(73250,72555,67775),(73250,72555,70900),(73250,72555,77150),(73250,72555,73130)]

theorem donePart07 :
    rowsPart07.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
