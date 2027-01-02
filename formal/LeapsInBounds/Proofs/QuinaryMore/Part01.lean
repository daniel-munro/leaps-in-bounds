module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart01 : List (ℕ × ℕ × ℕ) :=
  [(73250,73150,73380),(73250,73150,74005),(73250,73150,71930),(73250,73150,72555),(73250,73150,73180),(73250,73150,73805),(73250,73150,72180),(73250,73150,73430),(73250,73150,74055),(73250,73150,62930),(73250,73150,66055),(73250,73150,69180),(73250,73150,72305),(73250,73150,75430),(73250,73150,70430),(73250,73150,73555),(73250,73150,76680),(73250,73150,74180),(73250,73150,77305),(73250,73150,77930)]

theorem donePart01 :
    rowsPart01.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
