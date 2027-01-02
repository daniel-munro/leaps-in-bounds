module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart12 : List (ℕ × ℕ × ℕ) :=
  [(73250,73805,72305),(73250,73805,12930),(73250,73805,28555),(73250,73805,59805),(73250,73805,75430),(73250,73805,66680),(73250,73805,69805),(73250,73805,72930),(73250,73805,13555),(73250,73805,29180),(73250,73805,44805),(73250,73805,60430),(73250,73805,76055),(73250,73805,74180),(73250,73805,14805),(73250,73805,30430),(73250,73805,61680),(73250,73805,77305),(73250,73805,15430),(73250,73805,31055)]

theorem donePart12 :
    rowsPart12.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
