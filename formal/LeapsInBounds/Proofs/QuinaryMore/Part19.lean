module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart19 : List (ℕ × ℕ × ℕ) :=
  [(73275,72775,73275),(73275,72775,72150),(73275,72775,72775),(73275,72775,73400),(73275,72775,64650),(73275,72775,67775),(73275,72775,70900),(73275,72775,74025),(73275,72775,77150),(73275,72775,73130),(73275,72775,73255),(73275,72775,72130),(73275,72775,72755),(73275,72775,73380),(73275,72775,64630),(73275,72775,67755),(73275,72775,70880),(73275,72775,74005),(73275,72775,77130),(73275,72775,71930)]

theorem donePart19 :
    rowsPart19.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
