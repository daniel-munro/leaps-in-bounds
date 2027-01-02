module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart41 : List (ℕ × ℕ × ℕ) :=
  [(73275,69180,74005),(73275,69180,14630),(73275,69180,30255),(73275,69180,61505),(73275,69180,73155),(73275,69180,72155),(73275,69180,72780),(73275,69180,73405),(73275,69180,64655),(73275,69180,67780),(73275,69180,70905),(73275,69180,74030),(73275,69180,14655),(73275,69180,30280),(73275,69180,45905),(73275,69180,61530),(73275,69180,77155),(73275,69180,72055),(73275,69180,72680),(73275,69180,73305)]

theorem donePart41 :
    rowsPart41.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
