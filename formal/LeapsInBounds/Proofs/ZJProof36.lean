import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u223 : Link (spec 12) d12_8 d12_9 493 550 :=
  verify (jtrace% 12 8 493 550) (by decide +kernel) (by decide +kernel)

theorem u224 : Link (spec 12) d12_8 d12_9 550 592 :=
  verify (jtrace% 12 8 550 592) (by decide +kernel) (by decide +kernel)

theorem u225 : Link (spec 12) d12_8 d12_9 592 630 :=
  verify (jtrace% 12 8 592 630) (by decide +kernel) (by decide +kernel)

theorem u226 : Link (spec 12) d12_8 d12_9 630 670 :=
  verify (jtrace% 12 8 630 670) (by decide +kernel) (by decide +kernel)

theorem u227 : Link (spec 12) d12_8 d12_9 670 701 :=
  verify (jtrace% 12 8 670 701) (by decide +kernel) (by decide +kernel)

theorem u228 : Link (spec 12) d12_8 d12_9 701 739 :=
  verify (jtrace% 12 8 701 739) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
