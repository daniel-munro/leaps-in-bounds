module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart29 : List (ℕ × ℕ × ℕ) :=
  [(73275,72755,72555),(73275,72755,73180),(73275,72755,64430),(73275,72755,67555),(73275,72755,70680),(73275,72755,73805),(73275,72755,76930),(73275,72755,72055),(73275,72755,72680),(73275,72755,73305),(73275,72755,64555),(73275,72755,67680),(73275,72755,70805),(73275,72755,73930),(73275,72755,77055),(73275,72755,72180),(73275,72755,72805),(73275,72755,73430),(73275,72755,64680),(73275,72755,67805)]

theorem donePart29 :
    rowsPart29.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
