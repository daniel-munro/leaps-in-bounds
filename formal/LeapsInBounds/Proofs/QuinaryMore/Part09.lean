module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart09 : List (ℕ × ℕ × ℕ) :=
  [(73250,72555,67680),(73250,72555,70805),(73250,72555,73930),(73250,72555,77055),(73250,72555,73430),(73250,72555,64680),(73250,72555,67805),(73250,72555,70930),(73250,72555,74055),(73250,72555,77180),(73250,72555,64805),(73250,72555,71055),(73250,72555,74180),(73250,72555,77305),(73250,72555,2930),(73250,72555,18555),(73250,72555,34180),(73250,72555,49805),(73250,72555,65430),(73250,72555,40430)]

theorem donePart09 :
    rowsPart09.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
