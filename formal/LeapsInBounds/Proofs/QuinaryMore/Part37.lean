module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart37 : List (ℕ × ℕ × ℕ) :=
  [(73275,62930,14180),(73275,62930,29805),(73275,62930,45430),(73275,62930,61055),(73275,62930,76680),(73275,62930,15430),(73275,62930,31055),(73275,62930,46680),(73275,62930,77930),(73275,66055,73250),(73275,66055,73275),(73275,66055,72150),(73275,66055,72775),(73275,66055,74025),(73275,66055,14650),(73275,66055,30275),(73275,66055,61525),(73275,66055,73130),(73275,66055,73255),(73275,66055,72130)]

theorem donePart37 :
    rowsPart37.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
