import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u169 : Link (spec 12) d12_6 d12_7 672 681 :=
  verify (jtrace% 12 6 672 681) (by decide +kernel) (by decide +kernel)

theorem u170 : Link (spec 12) d12_6 d12_7 681 688 :=
  verify (jtrace% 12 6 681 688) (by decide +kernel) (by decide +kernel)

theorem u171 : Link (spec 12) d12_6 d12_7 688 696 :=
  verify (jtrace% 12 6 688 696) (by decide +kernel) (by decide +kernel)

theorem u172 : Link (spec 12) d12_6 d12_7 696 705 :=
  verify (jtrace% 12 6 696 705) (by decide +kernel) (by decide +kernel)

theorem u173 : Link (spec 12) d12_6 d12_7 705 711 :=
  verify (jtrace% 12 6 705 711) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
