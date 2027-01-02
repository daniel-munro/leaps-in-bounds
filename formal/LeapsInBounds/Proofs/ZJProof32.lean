import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u198 : Link (spec 12) d12_7 d12_8 741 765 :=
  verify (jtrace% 12 7 741 765) (by decide +kernel) (by decide +kernel)

theorem u199 : Link (spec 12) d12_7 d12_8 765 785 :=
  verify (jtrace% 12 7 765 785) (by decide +kernel) (by decide +kernel)

theorem u200 : Link (spec 12) d12_7 d12_8 785 803 :=
  verify (jtrace% 12 7 785 803) (by decide +kernel) (by decide +kernel)

theorem u201 : Link (spec 12) d12_7 d12_8 803 821 :=
  verify (jtrace% 12 7 803 821) (by decide +kernel) (by decide +kernel)

theorem u202 : Link (spec 12) d12_7 d12_8 821 837 :=
  verify (jtrace% 12 7 821 837) (by decide +kernel) (by decide +kernel)

theorem u203 : Link (spec 12) d12_7 d12_8 837 852 :=
  verify (jtrace% 12 7 837 852) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
