module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart26 : List (ℕ × ℕ × ℕ) :=
  [(73275,72130,70905),(73275,72130,74030),(73275,72130,77155),(73275,72130,72055),(73275,72130,72680),(73275,72130,64555),(73275,72130,67680),(73275,72130,73930),(73275,72130,77055),(73275,72130,62930),(73275,72130,66055),(73275,72130,69180),(73275,72130,72305),(73275,72130,75430),(73275,72130,63555),(73275,72130,66680),(73275,72130,69805),(73275,72130,72930),(73275,72130,76055),(73275,72130,2930)]

theorem donePart26 :
    rowsPart26.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
