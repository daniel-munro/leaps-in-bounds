module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart13 : List (ℕ × ℕ × ℕ) :=
  [(73250,73805,62305),(73250,73805,77930),(73250,74180,73250),(73250,74180,73150),(73250,74180,73275),(73250,74180,73400),(73250,74180,14650),(73250,74180,30275),(73250,74180,45900),(73250,74180,71930),(73250,74180,72555),(73250,74180,73805),(73250,74180,14430),(73250,74180,30055),(73250,74180,61305),(73250,74180,74180),(73250,74180,14805),(73250,74180,61680),(73250,74180,77305),(73250,77305,73250)]

theorem donePart13 :
    rowsPart13.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
