import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u152 : Link (spec 12) d12_6 d12_7 472 484 :=
  verify (jtrace% 12 6 472 484) (by decide +kernel) (by decide +kernel)

theorem u153 : Link (spec 12) d12_6 d12_7 484 497 :=
  verify (jtrace% 12 6 484 497) (by decide +kernel) (by decide +kernel)

theorem u154 : Link (spec 12) d12_6 d12_7 497 509 :=
  verify (jtrace% 12 6 497 509) (by decide +kernel) (by decide +kernel)

theorem u155 : Link (spec 12) d12_6 d12_7 509 523 :=
  verify (jtrace% 12 6 509 523) (by decide +kernel) (by decide +kernel)

theorem u156 : Link (spec 12) d12_6 d12_7 523 536 :=
  verify (jtrace% 12 6 523 536) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
