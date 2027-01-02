module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart33 : List (ℕ × ℕ × ℕ) :=
  [(73275,74005,74030),(73275,74005,14655),(73275,74005,30280),(73275,74005,45905),(73275,74005,61530),(73275,74005,72055),(73275,74005,72680),(73275,74005,73930),(73275,74005,14555),(73275,74005,30180),(73275,74005,61430),(73275,74005,62930),(73275,74005,66055),(73275,74005,69180),(73275,74005,72305),(73275,74005,12930),(73275,74005,28555),(73275,74005,44180),(73275,74005,59805),(73275,74005,75430)]

theorem donePart33 :
    rowsPart33.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
