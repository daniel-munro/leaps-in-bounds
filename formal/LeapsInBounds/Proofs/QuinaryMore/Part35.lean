module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart35 : List (ℕ × ℕ × ℕ) :=
  [(73275,62930,72130),(73275,62930,72755),(73275,62930,73380),(73275,62930,74005),(73275,62930,14630),(73275,62930,30255),(73275,62930,45880),(73275,62930,61505),(73275,62930,73280),(73275,62930,72155),(73275,62930,72780),(73275,62930,73405),(73275,62930,74030),(73275,62930,14655),(73275,62930,30280),(73275,62930,45905),(73275,62930,61530),(73275,62930,72180),(73275,62930,72805),(73275,62930,73430)]

theorem donePart35 :
    rowsPart35.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
