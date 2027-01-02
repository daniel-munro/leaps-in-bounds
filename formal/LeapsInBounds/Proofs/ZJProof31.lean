import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u192 : Link (spec 12) d12_7 d12_8 565 592 :=
  verify (jtrace% 12 7 565 592) (by decide +kernel) (by decide +kernel)

theorem u193 : Link (spec 12) d12_7 d12_8 592 621 :=
  verify (jtrace% 12 7 592 621) (by decide +kernel) (by decide +kernel)

theorem u194 : Link (spec 12) d12_7 d12_8 621 655 :=
  verify (jtrace% 12 7 621 655) (by decide +kernel) (by decide +kernel)

theorem u195 : Link (spec 12) d12_7 d12_8 655 682 :=
  verify (jtrace% 12 7 655 682) (by decide +kernel) (by decide +kernel)

theorem u196 : Link (spec 12) d12_7 d12_8 682 717 :=
  verify (jtrace% 12 7 682 717) (by decide +kernel) (by decide +kernel)

theorem u197 : Link (spec 12) d12_7 d12_8 717 741 :=
  verify (jtrace% 12 7 717 741) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
