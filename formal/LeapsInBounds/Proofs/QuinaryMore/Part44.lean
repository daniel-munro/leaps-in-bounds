module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart44 : List (ℕ × ℕ × ℕ) :=
  [(73275,75430,72775),(73275,75430,64650),(73275,75430,67775),(73275,75430,74025),(73275,75430,77150),(73275,75430,73130),(73275,75430,73255),(73275,75430,72130),(73275,75430,72755),(73275,75430,73380),(73275,75430,64630),(73275,75430,67755),(73275,75430,70880),(73275,75430,74005),(73275,75430,77130),(73275,75430,73280),(73275,75430,72155),(73275,75430,72780),(73275,75430,73405),(73275,75430,64655)]

theorem donePart44 :
    rowsPart44.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
