import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u61 : Link (spec 11) d11_10 d11_11 0 61 :=
  verify (jtrace% 11 10 0 61) (by decide +kernel) (by decide +kernel)

theorem u62 : Link (spec 11) d11_10 d11_11 61 100 :=
  verify (jtrace% 11 10 61 100) (by decide +kernel) (by decide +kernel)

theorem u63 : Link (spec 11) d11_11 d11_12 0 18 :=
  verify (jtrace% 11 11 0 18) (by decide +kernel) (by decide +kernel)

theorem u64 : Link (spec 11) d11_12 d11_13 0 2 :=
  verify (jtrace% 11 12 0 2) (by decide +kernel) (by decide +kernel)

theorem u65 : Link (spec 11) d11_13 d11_14 0 1 :=
  verify (jtrace% 11 13 0 1) (by decide +kernel) (by decide +kernel)

theorem u66 : Link (spec 11) d11_14 blank 0 1 :=
  verify (jtrace% 11 14 0 1) (by decide +kernel) (by decide +kernel)

theorem u67 : Link (spec 12) d12_0 d12_1 0 1 :=
  verify (jtrace% 12 0 0 1) (by decide +kernel) (by decide +kernel)

theorem u68 : Link (spec 12) d12_1 d12_2 0 2 :=
  verify (jtrace% 12 1 0 2) (by decide +kernel) (by decide +kernel)

theorem u69 : Link (spec 12) d12_1 d12_2 2 4 :=
  verify (jtrace% 12 1 2 4) (by decide +kernel) (by decide +kernel)

theorem u70 : Link (spec 12) d12_2 d12_3 0 6 :=
  verify (jtrace% 12 2 0 6) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
