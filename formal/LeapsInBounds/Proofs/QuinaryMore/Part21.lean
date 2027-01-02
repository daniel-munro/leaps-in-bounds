module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart21 : List (ℕ × ℕ × ℕ) :=
  [(73275,72775,73555),(73275,72775,76680),(73275,72775,64805),(73275,72775,71055),(73275,72775,74180),(73275,72775,77305),(73275,72775,2930),(73275,72775,18555),(73275,72775,34180),(73275,72775,49805),(73275,72775,65430),(73275,72775,40430),(73275,72775,56055),(73275,72775,71680),(73275,72775,59180),(73275,72775,74805),(73275,72775,77930),(73275,74025,73250),(73275,74025,73275),(73275,74025,72150)]

theorem donePart21 :
    rowsPart21.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
