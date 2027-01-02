import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u37 : Link (spec 11) d11_7 d11_8 62 85 :=
  verify (jtrace% 11 7 62 85) (by decide +kernel) (by decide +kernel)

theorem u38 : Link (spec 11) d11_7 d11_8 85 107 :=
  verify (jtrace% 11 7 85 107) (by decide +kernel) (by decide +kernel)

theorem u39 : Link (spec 11) d11_7 d11_8 107 131 :=
  verify (jtrace% 11 7 107 131) (by decide +kernel) (by decide +kernel)

theorem u40 : Link (spec 11) d11_7 d11_8 131 163 :=
  verify (jtrace% 11 7 131 163) (by decide +kernel) (by decide +kernel)

theorem u41 : Link (spec 11) d11_7 d11_8 163 190 :=
  verify (jtrace% 11 7 163 190) (by decide +kernel) (by decide +kernel)

theorem u42 : Link (spec 11) d11_7 d11_8 190 216 :=
  verify (jtrace% 11 7 190 216) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
