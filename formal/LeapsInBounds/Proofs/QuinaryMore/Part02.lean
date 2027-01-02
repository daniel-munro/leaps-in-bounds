module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart02 : List (ℕ × ℕ × ℕ) :=
  [(73250,73275,73250),(73250,73275,73150),(73250,73275,73275),(73250,73275,72150),(73250,73275,72775),(73250,73275,73400),(73250,73275,74025),(73250,73275,73130),(73250,73275,73255),(73250,73275,72130),(73250,73275,72755),(73250,73275,73380),(73250,73275,74005),(73250,73275,71930),(73250,73275,72555),(73250,73275,73180),(73250,73275,73805),(73250,73275,72180),(73250,73275,73430),(73250,73275,74055)]

theorem donePart02 :
    rowsPart02.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
