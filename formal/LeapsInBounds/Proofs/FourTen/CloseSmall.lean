module
public import LeapsInBounds.Proofs.FourTen.Cases
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

theorem closed0 : ¬Candidate [0,5,90,170,255] :=
  last_reject (d := 1) (by decide) (by decide) (.cons (by decide +kernel) .zero)

theorem closed1 : ¬Candidate [0,1,86,106,154,255] :=
  last_reject (d := 1) (by decide) (by decide) (.cons (by decide +kernel) .zero)

theorem closed2 : ¬Candidate [0,5,17,20,106,191] :=
  last_reject (d := 1) (by decide) (by decide) (.cons (by decide +kernel) .zero)

theorem closed3 : ¬Candidate [0,5,17,84,106,191] :=
  last_reject (d := 1) (by decide) (by decide) (.cons (by decide +kernel) .zero)

theorem closed4 : ¬Candidate [0,5,17,84,170,255] :=
  last_reject (d := 1) (by decide) (by decide) (.cons (by decide +kernel) .zero)

theorem closed5 : ¬Candidate [0,5,17,90,170,255] :=
  last_reject (d := 1) (by decide) (by decide) (.cons (by decide +kernel) .zero)

theorem closed8 : ¬Candidate [0,5,81,106,154,255] :=
  last_reject (d := 1) (by decide) (by decide) (.cons (by decide +kernel) .zero)

theorem closed9 : ¬Candidate [0,5,81,106,159,250] :=
  last_reject (d := 1) (by decide) (by decide) (.cons (by decide +kernel) .zero)

theorem closed10 : ¬Candidate [0,5,81,166,168,255] :=
  last_reject (d := 1) (by decide) (by decide) (.cons (by decide +kernel) .zero)


end LeapsInBounds.Proofs.FourTen
