import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u163 : Link (spec 12) d12_6 d12_7 615 627 :=
  verify (jtrace% 12 6 615 627) (by decide +kernel) (by decide +kernel)

theorem u164 : Link (spec 12) d12_6 d12_7 627 637 :=
  verify (jtrace% 12 6 627 637) (by decide +kernel) (by decide +kernel)

theorem u165 : Link (spec 12) d12_6 d12_7 637 646 :=
  verify (jtrace% 12 6 637 646) (by decide +kernel) (by decide +kernel)

theorem u166 : Link (spec 12) d12_6 d12_7 646 655 :=
  verify (jtrace% 12 6 646 655) (by decide +kernel) (by decide +kernel)

theorem u167 : Link (spec 12) d12_6 d12_7 655 664 :=
  verify (jtrace% 12 6 655 664) (by decide +kernel) (by decide +kernel)

theorem u168 : Link (spec 12) d12_6 d12_7 664 672 :=
  verify (jtrace% 12 6 664 672) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
