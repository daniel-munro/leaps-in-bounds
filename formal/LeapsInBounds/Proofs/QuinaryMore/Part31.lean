module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart31 : List (ℕ × ℕ × ℕ) :=
  [(73275,72755,71055),(73275,72755,74180),(73275,72755,77305),(73275,72755,2930),(73275,72755,18555),(73275,72755,34180),(73275,72755,49805),(73275,72755,65430),(73275,72755,21680),(73275,72755,37305),(73275,72755,52930),(73275,72755,68555),(73275,72755,40430),(73275,72755,56055),(73275,72755,71680),(73275,72755,59180),(73275,72755,74805),(73275,72755,77930),(73275,74005,73250),(73275,74005,73150)]

theorem donePart31 :
    rowsPart31.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
