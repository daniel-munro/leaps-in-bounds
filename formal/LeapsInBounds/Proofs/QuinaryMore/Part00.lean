module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart00 : List (ℕ × ℕ × ℕ) :=
  [(73250,73250,73250),(73250,73250,73150),(73250,73250,73275),(73250,73250,73400),(73250,73250,71930),(73250,73250,72555),(73250,73250,73805),(73250,73250,74180),(73250,73250,77305),(73250,73150,73250),(73250,73150,73150),(73250,73150,73275),(73250,73150,72150),(73250,73150,72775),(73250,73150,73400),(73250,73150,74025),(73250,73150,73130),(73250,73150,73255),(73250,73150,72130),(73250,73150,72755)]

theorem donePart00 :
    rowsPart00.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
