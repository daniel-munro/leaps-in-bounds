module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart24 : List (ℕ × ℕ × ℕ) :=
  [(73275,73255,72775),(73275,73255,74025),(73275,73255,73255),(73275,73255,72130),(73275,73255,72755),(73275,73255,74005),(73275,73255,73155),(73275,73255,72155),(73275,73255,72780),(73275,73255,74030),(73275,73255,62930),(73275,73255,66055),(73275,73255,69180),(73275,73255,72305),(73275,73255,75430),(73275,73255,77930),(73275,72130,73250),(73275,72130,73150),(73275,72130,73275),(73275,72130,72150)]

theorem donePart24 :
    rowsPart24.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
