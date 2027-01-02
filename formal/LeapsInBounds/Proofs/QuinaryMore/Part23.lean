module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart23 : List (ℕ × ℕ × ℕ) :=
  [(73275,74025,61555),(73275,74025,62930),(73275,74025,66055),(73275,74025,69180),(73275,74025,12930),(73275,74025,28555),(73275,74025,44180),(73275,74025,75430),(73275,74025,70430),(73275,74025,73555),(73275,74025,14180),(73275,74025,45430),(73275,74025,61055),(73275,74025,76680),(73275,74025,15430),(73275,74025,46680),(73275,74025,77930),(73275,73255,73250),(73275,73255,73275),(73275,73255,72150)]

theorem donePart23 :
    rowsPart23.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
