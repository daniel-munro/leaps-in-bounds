import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u0 : Link (spec 8) d8_0 d8_1 0 1 :=
  verify (jtrace% 8 0 0 1) (by decide +kernel) (by decide +kernel)

theorem u1 : Link (spec 8) d8_1 d8_2 0 1 :=
  verify (jtrace% 8 1 0 1) (by decide +kernel) (by decide +kernel)

theorem u2 : Link (spec 8) d8_2 blank 0 1 :=
  verify (jtrace% 8 2 0 1) (by decide +kernel) (by decide +kernel)

theorem u3 : Link (spec 9) d9_0 d9_1 0 1 :=
  verify (jtrace% 9 0 0 1) (by decide +kernel) (by decide +kernel)

theorem u4 : Link (spec 9) d9_1 d9_2 0 2 :=
  verify (jtrace% 9 1 0 2) (by decide +kernel) (by decide +kernel)

theorem u5 : Link (spec 9) d9_2 d9_3 0 4 :=
  verify (jtrace% 9 2 0 4) (by decide +kernel) (by decide +kernel)

theorem u6 : Link (spec 9) d9_3 blank 0 3 :=
  verify (jtrace% 9 3 0 3) (by decide +kernel) (by decide +kernel)

theorem u7 : Link (spec 10) d10_0 d10_1 0 1 :=
  verify (jtrace% 10 0 0 1) (by decide +kernel) (by decide +kernel)

theorem u8 : Link (spec 10) d10_1 d10_2 0 3 :=
  verify (jtrace% 10 1 0 3) (by decide +kernel) (by decide +kernel)

theorem u9 : Link (spec 10) d10_2 d10_3 0 10 :=
  verify (jtrace% 10 2 0 10) (by decide +kernel) (by decide +kernel)

theorem u10 : Link (spec 10) d10_3 d10_4 0 20 :=
  verify (jtrace% 10 3 0 20) (by decide +kernel) (by decide +kernel)

theorem u11 : Link (spec 10) d10_4 d10_5 0 11 :=
  verify (jtrace% 10 4 0 11) (by decide +kernel) (by decide +kernel)

theorem u12 : Link (spec 10) d10_5 d10_6 0 14 :=
  verify (jtrace% 10 5 0 14) (by decide +kernel) (by decide +kernel)

theorem u13 : Link (spec 10) d10_6 d10_7 0 15 :=
  verify (jtrace% 10 6 0 15) (by decide +kernel) (by decide +kernel)

theorem u14 : Link (spec 10) d10_7 blank 0 6 :=
  verify (jtrace% 10 7 0 6) (by decide +kernel) (by decide +kernel)

theorem u15 : Link (spec 11) d11_0 d11_1 0 1 :=
  verify (jtrace% 11 0 0 1) (by decide +kernel) (by decide +kernel)

theorem u16 : Link (spec 11) d11_1 d11_2 0 3 :=
  verify (jtrace% 11 1 0 3) (by decide +kernel) (by decide +kernel)

theorem u17 : Link (spec 11) d11_2 d11_3 0 4 :=
  verify (jtrace% 11 2 0 4) (by decide +kernel) (by decide +kernel)

theorem u18 : Link (spec 11) d11_2 d11_3 4 10 :=
  verify (jtrace% 11 2 4 10) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
