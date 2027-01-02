import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u229 : Link (spec 12) d12_8 d12_9 739 772 :=
  verify (jtrace% 12 8 739 772) (by decide +kernel) (by decide +kernel)

theorem u230 : Link (spec 12) d12_8 d12_9 772 808 :=
  verify (jtrace% 12 8 772 808) (by decide +kernel) (by decide +kernel)

theorem u231 : Link (spec 12) d12_8 d12_9 808 845 :=
  verify (jtrace% 12 8 808 845) (by decide +kernel) (by decide +kernel)

theorem u232 : Link (spec 12) d12_8 d12_9 845 884 :=
  verify (jtrace% 12 8 845 884) (by decide +kernel) (by decide +kernel)

theorem u233 : Link (spec 12) d12_8 d12_9 884 919 :=
  verify (jtrace% 12 8 884 919) (by decide +kernel) (by decide +kernel)

theorem u234 : Link (spec 12) d12_8 d12_9 919 955 :=
  verify (jtrace% 12 8 919 955) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
