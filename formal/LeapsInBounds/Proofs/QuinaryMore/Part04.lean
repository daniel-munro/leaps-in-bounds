module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart04 : List (ℕ × ℕ × ℕ) :=
  [(73250,73400,73255),(73250,73400,73380),(73250,73400,64630),(73250,73400,67755),(73250,73400,70880),(73250,73400,77130),(73250,73400,71930),(73250,73400,72555),(73250,73400,73180),(73250,73400,64430),(73250,73400,67555),(73250,73400,70680),(73250,73400,73805),(73250,73400,76930),(73250,73400,73430),(73250,73400,64680),(73250,73400,70930),(73250,73400,74055),(73250,73400,77180),(73250,73400,64805)]

theorem donePart04 :
    rowsPart04.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
