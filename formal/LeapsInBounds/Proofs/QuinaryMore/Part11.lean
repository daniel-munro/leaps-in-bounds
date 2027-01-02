module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart11 : List (ℕ × ℕ × ℕ) :=
  [(73250,73805,14655),(73250,73805,30280),(73250,73805,45905),(73250,73805,61530),(73250,73805,71930),(73250,73805,72555),(73250,73805,73805),(73250,73805,14430),(73250,73805,30055),(73250,73805,61305),(73250,73805,72055),(73250,73805,72680),(73250,73805,73305),(73250,73805,73930),(73250,73805,14555),(73250,73805,30180),(73250,73805,45805),(73250,73805,61430),(73250,73805,62930),(73250,73805,66055)]

theorem donePart11 :
    rowsPart11.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
