module

public import LeapsInBounds.Proofs.C7.Base
public import LeapsInBounds.Proofs.C7.Local

namespace LeapsInBounds.Proofs.C7

/-- The three comparisons specify the vertical orders of the pairs
in the bottom-right, top-left and top-right quadrants. -/
public theorem case6 {p : Fin 7 → Point} (h : Pattern p)
    (hy0 : axis p 0 true ≤ axis p 1 true)
    (hy1 : axis p 3 true ≤ axis p 2 true)
    (hy2 : axis p 5 true ≤ axis p 4 true) : False := by
  have p0 := initial (p := p) (i := 0) h.p0
  have p1 := initial (p := p) (i := 1) h.p1
  have p2 := initial (p := p) (i := 2) h.p2
  have p3 := initial (p := p) (i := 3) h.p3
  have p4 := initial (p := p) (i := 4) h.p4
  have p5 := initial (p := p) (i := 5) h.p5
  have p6 := initial (p := p) (i := 6) h.p6
  have s00 := startGap h 1 0 false (show axis p 0 false ≤ axis p 1 false from mul_le_mul_of_nonneg_right h.x01 (by norm_num : (0:ℝ) ≤ 10000)) p1.2.2 p0.2.1 p0.2.2 p1.2.1 (by decide)
  have lo10 := gapLo s00 p0.1.1
  have hi00 := gapHi s00 p1.1.2
  have s02 := startGap h 1 0 true hy0 p1.1.2 p0.1.1 hi00 lo10 (by decide)
  have lo12 := gapLo s02 p0.2.1
  have hi02 := gapHi s02 p1.2.2
  have s20 := startGap h 3 2 false (show axis p 2 false ≤ axis p 3 false from mul_le_mul_of_nonneg_right h.x23 (by norm_num : (0:ℝ) ≤ 10000)) p3.2.2 p2.2.1 p2.2.2 p3.2.1 (by decide)
  have lo30 := gapLo s20 p2.1.1
  have hi20 := gapHi s20 p3.1.2
  have s22 := startGap h 2 3 true hy1 hi20 lo30 p3.1.2 p2.1.1 (by decide)
  have lo22 := gapLo s22 p3.2.1
  have hi32 := gapHi s22 p2.2.2
  have s40 := startGap h 5 4 false (show axis p 4 false ≤ axis p 5 false from mul_le_mul_of_nonneg_right h.x45 (by norm_num : (0:ℝ) ≤ 10000)) p5.2.2 p4.2.1 p4.2.2 p5.2.1 (by decide)
  have lo50 := gapLo s40 p4.1.1
  have hi40 := gapHi s40 p5.1.2
  have s42 := startGap h 4 5 true hy2 hi40 lo50 p5.1.2 p4.1.1 (by decide)
  have lo42 := gapLo s42 p5.2.1
  have hi52 := gapHi s42 p4.2.2
  have g1 := gap_step h 5 1 true 16386 p5.2.1 p1.2.2 p5.1.2 lo10 p1.1.2 lo50 (by decide)
  have l2 := gapLo g1 lo12
  have u3 := gapHi g1 hi52
  have g4 := gap_step h 5 4 false 14532 lo50 hi40 hi52 lo42 p4.2.2 l2 (by decide)
  have l5 := gapLo g4 p4.1.1
  have u6 := gapHi g4 p5.1.2
  have g7 := gap_step h 4 5 true 7194 lo42 hi52 u6 l5 p5.1.2 p4.1.1 (by decide)
  have l8 := gapLo g7 l2
  have g9 := gap_step h 1 0 false 14532 lo10 hi00 u3 p0.2.1 hi02 lo12 (by decide)
  have l10 := gapLo g9 p0.1.1
  have u11 := gapHi g9 p1.1.2
  have g12 := gap_step h 1 0 true 7194 lo12 hi02 p1.1.2 p0.1.1 u11 l10 (by decide)
  have u13 := gapHi g12 u3
  have g14 := gap_step h 4 2 false 16386 p4.1.1 hi20 p4.2.2 lo22 p2.2.2 l8 (by decide)
  have u15 := gapHi g14 u6
  have g16 := gap_step h 4 3 false 7194 p4.1.1 p3.1.2 p4.2.2 p3.2.1 hi32 l8 (by decide)
  have u17 := gapHi g16 u6
  have g18 := gap_step h 4 3 true 12521 l8 hi32 u6 lo30 u17 p4.1.1 (by decide)
  have l19 := gapLo g18 p3.2.1
  have u20 := gapHi g18 p4.2.2
  have g21 := gap_step h 5 1 true 19569 l2 u3 p5.1.2 l10 p1.1.2 l5 (by decide)
  have l22 := gapLo g21 lo12
  have u23 := gapHi g21 hi52
  have g24 := gap_step h 5 4 false 16986 l5 u6 hi52 l19 p4.2.2 l22 (by decide)
  have l25 := gapLo g24 p4.1.1
  have u26 := gapHi g24 p5.1.2
  have g27 := gap_step h 4 5 true 7194 l19 hi52 u26 l25 p5.1.2 p4.1.1 (by decide)
  have l28 := gapLo g27 l22
  have g29 := gap_step h 0 6 false 7194 p0.1.1 p6.1.2 u13 p6.2.1 p6.2.2 p0.2.1 (by decide)
  have u30 := gapHi g29 u11
  have g31 := gap_step h 3 6 true 12521 p3.2.1 p6.2.2 u17 p6.1.1 u30 lo30 (by decide)
  have u32 := gapHi g31 u20
  have g33 := gap_step h 1 0 false 16986 l10 u11 u23 p0.2.1 u13 lo12 (by decide)
  have l34 := gapLo g33 p0.1.1
  have u35 := gapHi g33 p1.1.2
  have g36 := gap_step h 1 0 true 7194 lo12 u13 p1.1.2 p0.1.1 u35 l34 (by decide)
  have u37 := gapHi g36 u23
  have g38 := gap_step h 2 3 true 12521 lo22 u20 u15 lo30 u17 p2.1.1 (by decide)
  have l39 := gapLo g38 p3.2.1
  have g40 := gap_step h 4 2 false 19034 p4.1.1 u15 p4.2.2 l39 p2.2.2 l28 (by decide)
  have l41 := gapLo g40 p2.1.1
  have u42 := gapHi g40 u26
  have g43 := gap_step h 4 3 false 7194 l41 u17 p4.2.2 p3.2.1 u20 l28 (by decide)
  have u44 := gapHi g43 u26
  have g45 := gap_step h 4 3 true 15076 l28 u20 u26 lo30 u44 l41 (by decide)
  have u46 := gapHi g45 p4.2.2
  have g47 := gap_step h 5 1 true 19929 l22 u23 p5.1.2 l34 p1.1.2 l25 (by decide)
  have l48 := gapLo g47 lo12
  have u49 := gapHi g47 hi52
  have g50 := gap_step h 5 4 false 17204 l25 u26 hi52 l28 p4.2.2 l48 (by decide)
  have l51 := gapLo g50 l41
  have u52 := gapHi g50 p5.1.2
  have g53 := gap_step h 4 5 true 8098 l28 hi52 u52 l51 p5.1.2 l41 (by decide)
  have l54 := gapLo g53 l48
  have u55 := gapHi g53 p4.2.2
  have g56 := gap_step h 0 6 false 15786 p0.1.1 u30 u37 p6.2.1 u32 p0.2.1 (by decide)
  have u57 := gapHi g56 u35
  have g58 := gap_step h 3 6 true 15076 p3.2.1 u32 u44 p6.1.1 u57 lo30 (by decide)
  have u59 := gapHi g58 u46
  have g60 := gap_step h 1 0 false 17204 l34 u35 u49 p0.2.1 u37 lo12 (by decide)
  have l61 := gapLo g60 p0.1.1
  have u62 := gapHi g60 p1.1.2
  have g63 := gap_step h 1 0 true 7194 lo12 u37 p1.1.2 p0.1.1 u62 l61 (by decide)
  have u64 := gapHi g63 u49
  have g65 := gap_step h 2 3 true 15076 l39 u46 u42 lo30 u44 p2.1.1 (by decide)
  have l66 := gapLo g65 p3.2.1
  have g67 := gap_step h 4 2 false 19676 l41 u42 p4.2.2 l66 p2.2.2 l54 (by decide)
  have l68 := gapLo g67 p2.1.1
  have u69 := gapHi g67 u52
  have g70 := gap_step h 4 3 false 7194 l68 u44 p4.2.2 p3.2.1 u46 l54 (by decide)
  have u71 := gapHi g70 u52
  have g72 := gap_step h 4 3 true 15264 l54 u46 u52 lo30 u71 l68 (by decide)
  have u73 := gapHi g72 p4.2.2
  have g74 := gap_step h 5 1 true 19946 l48 u49 p5.1.2 l61 p1.1.2 l51 (by decide)
  have l75 := gapLo g74 lo12
  have u76 := gapHi g74 u55
  have g77 := gap_step h 5 4 false 17214 l51 u52 u55 l54 p4.2.2 l75 (by decide)
  have l78 := gapLo g77 l68
  have u79 := gapHi g77 p5.1.2
  have g80 := gap_step h 4 5 true 9415 l54 u55 u79 l78 p5.1.2 l68 (by decide)
  have l81 := gapLo g80 l75
  have u82 := gapHi g80 p4.2.2
  have g83 := gap_step h 0 6 false 18670 p0.1.1 u57 u64 p6.2.1 u59 p0.2.1 (by decide)
  have l84 := gapLo g83 p6.1.1
  have u85 := gapHi g83 u62
  have g86 := gap_step h 3 6 true 15264 p3.2.1 u59 u71 p6.1.1 u85 lo30 (by decide)
  have u87 := gapHi g86 u73
  have g88 := gap_step h 1 0 false 17718 l61 u62 u76 p0.2.1 u64 lo12 (by decide)
  have l89 := gapLo g88 l84
  have u90 := gapHi g88 p1.1.2
  have g91 := gap_step h 1 0 true 7220 lo12 u64 p1.1.2 l84 u90 l89 (by decide)
  have l92 := gapLo g91 p0.2.1
  have u93 := gapHi g91 u76
  have g94 := gap_step h 2 3 true 15264 l66 u73 u69 lo30 u71 p2.1.1 (by decide)
  have l95 := gapLo g94 p3.2.1
  have g96 := gap_step h 4 2 false 19709 l68 u69 p4.2.2 l95 p2.2.2 l81 (by decide)
  have l97 := gapLo g96 p2.1.1
  have u98 := gapHi g96 u79
  have g99 := gap_step h 4 3 false 7194 l97 u71 p4.2.2 p3.2.1 u73 l81 (by decide)
  have u100 := gapHi g99 u79
  have g101 := gap_step h 4 3 true 15272 l81 u73 u79 lo30 u100 l97 (by decide)
  have u102 := gapHi g101 p4.2.2
  have g103 := gap_step h 5 1 true 19978 l75 u76 p5.1.2 l89 p1.1.2 l78 (by decide)
  have l104 := gapLo g103 l92
  have u105 := gapHi g103 u82
  have g106 := gap_step h 5 4 false 17248 l78 u79 u82 l81 p4.2.2 l104 (by decide)
  have l107 := gapLo g106 l97
  have u108 := gapHi g106 p5.1.2
  have g109 := gap_step h 4 5 true 9477 l81 u82 u108 l107 p5.1.2 l97 (by decide)
  have l110 := gapLo g109 l104
  have g112 := gap_step h 0 6 false 18811 l84 u85 u93 p6.2.1 u87 p0.2.1 (by decide)
  have l113 := gapLo g112 p6.1.1
  have u114 := gapHi g112 u90
  have g115 := gap_step h 6 0 true 3965 p6.2.1 u93 u114 l113 u90 p6.1.1 (by decide)
  have l116 := gapLo g115 p0.2.1
  have g117 := gap_step h 3 6 false 8542 lo30 u114 u102 l116 u87 p3.2.1 (by decide)
  have l118 := gapLo g117 p6.1.1
  have g119 := gap_step h 3 6 true 15272 p3.2.1 u87 u100 p6.1.1 u114 l118 (by decide)
  have l120 := gapLo g119 l116
  have u121 := gapHi g119 u102
  have g122 := gap_step h 1 0 false 18361 l89 u90 u105 p0.2.1 u93 l92 (by decide)
  have l123 := gapLo g122 l113
  have u124 := gapHi g122 p1.1.2
  have g125 := gap_step h 1 0 true 7574 l92 u93 p1.1.2 l113 u124 l123 (by decide)
  have u127 := gapHi g125 u105
  have g128 := gap_step h 2 3 true 15272 l95 u102 u98 l118 u100 p2.1.1 (by decide)
  have l129 := gapLo g128 l120
  have g130 := gap_step h 4 2 false 19801 l97 u98 p4.2.2 l129 p2.2.2 l110 (by decide)
  have l131 := gapLo g130 p2.1.1
  have g133 := gap_step h 4 3 false 8542 l131 u100 p4.2.2 l120 u102 l110 (by decide)
  have u134 := gapHi g133 u108
  have g135 := gap_step h 4 3 true 16341 l110 u102 u108 l118 u134 l131 (by decide)
  have u136 := gapHi g135 p4.2.2
  have g146 := gap_step h 0 6 false 18816 l113 u114 u127 l116 u121 p0.2.1 (by decide)
  have l147 := gapLo g146 p6.1.1
  have u148 := gapHi g146 u124
  have g149 := gap_step h 6 0 true 6365 l116 u127 u148 l147 u124 p6.1.1 (by decide)
  have l150 := gapLo g149 p0.2.1
  have g151 := gap_step h 3 6 false 13652 l118 u148 u136 l150 u121 l120 (by decide)
  exact clash g151 u134 p6.1.1 (by decide)

end LeapsInBounds.Proofs.C7
