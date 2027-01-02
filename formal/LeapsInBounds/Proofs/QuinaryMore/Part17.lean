module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart17 : List (ℕ × ℕ × ℕ) :=
  [(73275,72150,72150),(73275,72150,72775),(73275,72150,64650),(73275,72150,67775),(73275,72150,74025),(73275,72150,77150),(73275,72150,73130),(73275,72150,73255),(73275,72150,72130),(73275,72150,72755),(73275,72150,73380),(73275,72150,64630),(73275,72150,67755),(73275,72150,70880),(73275,72150,74005),(73275,72150,77130),(73275,72150,72180),(73275,72150,73430),(73275,72150,64680),(73275,72150,70930)]

theorem donePart17 :
    rowsPart17.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
