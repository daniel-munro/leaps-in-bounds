module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart10 : List (ℕ × ℕ × ℕ) :=
  [(73250,72555,56055),(73250,72555,59180),(73250,72555,74805),(73250,73805,73250),(73250,73805,73150),(73250,73805,73275),(73250,73805,72150),(73250,73805,72775),(73250,73805,73400),(73250,73805,74025),(73250,73805,14650),(73250,73805,30275),(73250,73805,45900),(73250,73805,61525),(73250,73805,73155),(73250,73805,73280),(73250,73805,72155),(73250,73805,72780),(73250,73805,73405),(73250,73805,74030)]

theorem donePart10 :
    rowsPart10.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
