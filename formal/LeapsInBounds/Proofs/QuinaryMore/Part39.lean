module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart39 : List (ℕ × ℕ × ℕ) :=
  [(73275,66055,69180),(73275,66055,12930),(73275,66055,28555),(73275,66055,44180),(73275,66055,75430),(73275,66055,63555),(73275,66055,69805),(73275,66055,13555),(73275,66055,29180),(73275,66055,44805),(73275,66055,76055),(73275,66055,70430),(73275,66055,73555),(73275,66055,14180),(73275,66055,29805),(73275,66055,45430),(73275,66055,61055),(73275,66055,76680),(73275,66055,15430),(73275,66055,46680)]

theorem donePart39 :
    rowsPart39.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
