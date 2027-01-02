module
public import LeapsInBounds.Proofs.QuinaryMore.Check

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def rowsPart08 : List (ℕ × ℕ × ℕ) :=
  [(73250,72555,73255),(73250,72555,72130),(73250,72555,72755),(73250,72555,73380),(73250,72555,64630),(73250,72555,67755),(73250,72555,70880),(73250,72555,74005),(73250,72555,77130),(73250,72555,71930),(73250,72555,72555),(73250,72555,73180),(73250,72555,64430),(73250,72555,67555),(73250,72555,70680),(73250,72555,73805),(73250,72555,76930),(73250,72555,72055),(73250,72555,73305),(73250,72555,64555)]

theorem donePart08 :
    rowsPart08.all (fun a => check a.1 a.2.1 a.2.2) = true := by
  decide +kernel

end LeapsInBounds.Proofs.QuinaryMore
