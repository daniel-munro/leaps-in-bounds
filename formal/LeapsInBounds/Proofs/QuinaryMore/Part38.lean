module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart38 : List (ℕ × ℕ × ℕ) :=
  [(73275,66055,72755),(73275,66055,73380),(73275,66055,64630),(73275,66055,67755),(73275,66055,70880),(73275,66055,74005),(73275,66055,14630),(73275,66055,30255),(73275,66055,45880),(73275,66055,61505),(73275,66055,77130),(73275,66055,72180),(73275,66055,72805),(73275,66055,73430),(73275,66055,74055),(73275,66055,14680),(73275,66055,45930),(73275,66055,61555),(73275,66055,62930),(73275,66055,66055)]

theorem donePart38 :
    rowsPart38.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
