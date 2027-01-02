module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart34 : List (ℕ × ℕ × ℕ) :=
  [(73275,74005,66680),(73275,74005,72930),(73275,74005,13555),(73275,74005,29180),(73275,74005,44805),(73275,74005,60430),(73275,74005,76055),(73275,74005,15430),(73275,74005,31055),(73275,74005,77930),(73275,62930,73250),(73275,62930,73275),(73275,62930,72150),(73275,62930,72775),(73275,62930,74025),(73275,62930,14650),(73275,62930,30275),(73275,62930,61525),(73275,62930,73130),(73275,62930,73255)]

theorem donePart34 :
    rowsPart34.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
