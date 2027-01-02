module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart22 : List (ℕ × ℕ × ℕ) :=
  [(73275,74025,72775),(73275,74025,74025),(73275,74025,14650),(73275,74025,30275),(73275,74025,61525),(73275,74025,73130),(73275,74025,73255),(73275,74025,72130),(73275,74025,72755),(73275,74025,73380),(73275,74025,74005),(73275,74025,14630),(73275,74025,30255),(73275,74025,45880),(73275,74025,61505),(73275,74025,72180),(73275,74025,73430),(73275,74025,74055),(73275,74025,14680),(73275,74025,45930)]

theorem donePart22 :
    rowsPart22.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
