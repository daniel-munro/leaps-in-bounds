module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart15 : List (ℕ × ℕ × ℕ) :=
  [(73275,73250,73130),(73275,73250,73255),(73275,73250,72130),(73275,73250,72755),(73275,73250,73380),(73275,73250,74005),(73275,73250,71930),(73275,73250,72555),(73275,73250,73180),(73275,73250,73805),(73275,73250,72180),(73275,73250,73430),(73275,73250,74055),(73275,73250,62930),(73275,73250,66055),(73275,73250,69180),(73275,73250,72305),(73275,73250,75430),(73275,73250,70430),(73275,73250,73555)]

theorem donePart15 :
    rowsPart15.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
