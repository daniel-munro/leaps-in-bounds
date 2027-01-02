import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u31 : Link (spec 11) d11_6 d11_7 90 107 :=
  verify (jtrace% 11 6 90 107) (by decide +kernel) (by decide +kernel)

theorem u32 : Link (spec 11) d11_6 d11_7 107 123 :=
  verify (jtrace% 11 6 107 123) (by decide +kernel) (by decide +kernel)

theorem u33 : Link (spec 11) d11_6 d11_7 123 136 :=
  verify (jtrace% 11 6 123 136) (by decide +kernel) (by decide +kernel)

theorem u34 : Link (spec 11) d11_6 d11_7 136 140 :=
  verify (jtrace% 11 6 136 140) (by decide +kernel) (by decide +kernel)

theorem u35 : Link (spec 11) d11_7 d11_8 0 31 :=
  verify (jtrace% 11 7 0 31) (by decide +kernel) (by decide +kernel)

theorem u36 : Link (spec 11) d11_7 d11_8 31 62 :=
  verify (jtrace% 11 7 31 62) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
