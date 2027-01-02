module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart20 : List (ℕ × ℕ × ℕ) :=
  [(73275,72775,72555),(73275,72775,73180),(73275,72775,64430),(73275,72775,67555),(73275,72775,70680),(73275,72775,73805),(73275,72775,76930),(73275,72775,72180),(73275,72775,73430),(73275,72775,64680),(73275,72775,70930),(73275,72775,74055),(73275,72775,77180),(73275,72775,62930),(73275,72775,66055),(73275,72775,69180),(73275,72775,72305),(73275,72775,75430),(73275,72775,64180),(73275,72775,70430)]

theorem donePart20 :
    rowsPart20.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
