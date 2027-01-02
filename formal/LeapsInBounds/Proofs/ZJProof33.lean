import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u204 : Link (spec 12) d12_7 d12_8 852 871 :=
  verify (jtrace% 12 7 852 871) (by decide +kernel) (by decide +kernel)

theorem u205 : Link (spec 12) d12_7 d12_8 871 888 :=
  verify (jtrace% 12 7 871 888) (by decide +kernel) (by decide +kernel)

theorem u206 : Link (spec 12) d12_7 d12_8 888 902 :=
  verify (jtrace% 12 7 888 902) (by decide +kernel) (by decide +kernel)

theorem u207 : Link (spec 12) d12_7 d12_8 902 920 :=
  verify (jtrace% 12 7 902 920) (by decide +kernel) (by decide +kernel)

theorem u208 : Link (spec 12) d12_7 d12_8 920 940 :=
  verify (jtrace% 12 7 920 940) (by decide +kernel) (by decide +kernel)

theorem u209 : Link (spec 12) d12_7 d12_8 940 959 :=
  verify (jtrace% 12 7 940 959) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
