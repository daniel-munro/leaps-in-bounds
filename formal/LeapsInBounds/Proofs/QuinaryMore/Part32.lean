module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart32 : List (ℕ × ℕ × ℕ) :=
  [(73275,74005,73275),(73275,74005,72150),(73275,74005,72775),(73275,74005,73400),(73275,74005,74025),(73275,74005,14650),(73275,74005,30275),(73275,74005,45900),(73275,74005,61525),(73275,74005,73255),(73275,74005,72130),(73275,74005,72755),(73275,74005,74005),(73275,74005,14630),(73275,74005,30255),(73275,74005,61505),(73275,74005,73155),(73275,74005,72155),(73275,74005,72780),(73275,74005,73405)]

theorem donePart32 :
    rowsPart32.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
