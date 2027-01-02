import LeapsInBounds.Proofs.FlagCoding
import LeapsInBounds.Proofs.RamseySixTable

namespace LeapsInBounds.Proofs.FlagSeven
open LeapsInBounds.Proofs.RamseyPoints LeapsInBounds.Proofs.RamseyCounting
set_option maxHeartbeats 500000000
set_option maxRecDepth 256000

abbrev Entry := ℕ × ℕ × ℕ

def Good (l : List Entry) := ∀ e ∈ l, Good2 e

def pass (l : List Entry) (a b n mask pack : ℕ) :=
  check 2 4 720 twoUnits twoReps6 ![a,b] n (U2 l) mask (unpack 16 pack)

theorem from_pass {l : List Entry} {a b n mask pack : ℕ}
    (prior : Good l) (cert : pass l a b n mask pack = true) : Ramsey.UpperBound a b n :=
  toUpper2 (two_good (U2_good prior) cert)

theorem include_upper {l : List Entry} {a b n : ℕ}
    (prior : Good l) (r : Ramsey.UpperBound a b n) : Good ((a,b,n)::l) :=
  good_cons prior (ofUpper2 r)

def initial : List Entry := (3,7,23)::sixTable.take 20
def middle : List Entry := (5,7,139)::initial
def finish : List Entry := (6,7,264)::middle

end LeapsInBounds.Proofs.FlagSeven
