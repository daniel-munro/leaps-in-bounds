import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u55 : Link (spec 11) d11_9 d11_10 0 47 :=
  verify (jtrace% 11 9 0 47) (by decide +kernel) (by decide +kernel)

theorem u56 : Link (spec 11) d11_9 d11_10 47 99 :=
  verify (jtrace% 11 9 47 99) (by decide +kernel) (by decide +kernel)

theorem u57 : Link (spec 11) d11_9 d11_10 99 153 :=
  verify (jtrace% 11 9 99 153) (by decide +kernel) (by decide +kernel)

theorem u58 : Link (spec 11) d11_9 d11_10 153 208 :=
  verify (jtrace% 11 9 153 208) (by decide +kernel) (by decide +kernel)

theorem u59 : Link (spec 11) d11_9 d11_10 208 259 :=
  verify (jtrace% 11 9 208 259) (by decide +kernel) (by decide +kernel)

theorem u60 : Link (spec 11) d11_9 d11_10 259 291 :=
  verify (jtrace% 11 9 259 291) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
