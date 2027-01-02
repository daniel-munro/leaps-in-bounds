module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart28 : List (ℕ × ℕ × ℕ) :=
  [(73275,72755,73255),(73275,72755,72130),(73275,72755,72755),(73275,72755,73380),(73275,72755,64630),(73275,72755,67755),(73275,72755,70880),(73275,72755,74005),(73275,72755,77130),(73275,72755,73155),(73275,72755,73280),(73275,72755,72155),(73275,72755,72780),(73275,72755,73405),(73275,72755,64655),(73275,72755,67780),(73275,72755,70905),(73275,72755,74030),(73275,72755,77155),(73275,72755,71930)]

theorem donePart28 :
    rowsPart28.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
