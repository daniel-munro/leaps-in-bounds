module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart05 : List (ℕ × ℕ × ℕ) :=
  [(73250,73400,71055),(73250,73400,74180),(73250,73400,77305),(73250,73400,2930),(73250,73400,18555),(73250,73400,34180),(73250,73400,49805),(73250,73400,40430),(73250,73400,56055),(73250,73400,59180),(73250,73400,74805),(73250,71930,73250),(73250,71930,73150),(73250,71930,73275),(73250,71930,73400),(73250,71930,64650),(73250,71930,67775),(73250,71930,70900),(73250,71930,77150),(73250,71930,73155)]

theorem donePart05 :
    rowsPart05.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
