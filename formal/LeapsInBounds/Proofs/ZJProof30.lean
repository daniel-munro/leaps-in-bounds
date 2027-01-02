import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u186 : Link (spec 12) d12_7 d12_8 402 438 :=
  verify (jtrace% 12 7 402 438) (by decide +kernel) (by decide +kernel)

theorem u187 : Link (spec 12) d12_7 d12_8 438 457 :=
  verify (jtrace% 12 7 438 457) (by decide +kernel) (by decide +kernel)

theorem u188 : Link (spec 12) d12_7 d12_8 457 484 :=
  verify (jtrace% 12 7 457 484) (by decide +kernel) (by decide +kernel)

theorem u189 : Link (spec 12) d12_7 d12_8 484 515 :=
  verify (jtrace% 12 7 484 515) (by decide +kernel) (by decide +kernel)

theorem u190 : Link (spec 12) d12_7 d12_8 515 543 :=
  verify (jtrace% 12 7 515 543) (by decide +kernel) (by decide +kernel)

theorem u191 : Link (spec 12) d12_7 d12_8 543 565 :=
  verify (jtrace% 12 7 543 565) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
