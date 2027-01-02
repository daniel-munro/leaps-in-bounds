module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart25 : List (ℕ × ℕ × ℕ) :=
  [(73275,72130,72775),(73275,72130,73400),(73275,72130,64650),(73275,72130,67775),(73275,72130,70900),(73275,72130,74025),(73275,72130,77150),(73275,72130,73255),(73275,72130,72130),(73275,72130,72755),(73275,72130,64630),(73275,72130,67755),(73275,72130,74005),(73275,72130,77130),(73275,72130,73155),(73275,72130,72155),(73275,72130,72780),(73275,72130,73405),(73275,72130,64655),(73275,72130,67780)]

theorem donePart25 :
    rowsPart25.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
