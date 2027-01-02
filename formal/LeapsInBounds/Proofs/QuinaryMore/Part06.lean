module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart06 : List (ℕ × ℕ × ℕ) :=
  [(73250,71930,73280),(73250,71930,73405),(73250,71930,64655),(73250,71930,67780),(73250,71930,70905),(73250,71930,77155),(73250,71930,71930),(73250,71930,72555),(73250,71930,64430),(73250,71930,67555),(73250,71930,73805),(73250,71930,76930),(73250,71930,72680),(73250,71930,73305),(73250,71930,64555),(73250,71930,67680),(73250,71930,70805),(73250,71930,73930),(73250,71930,77055),(73250,71930,64805)]

theorem donePart06 :
    rowsPart06.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
