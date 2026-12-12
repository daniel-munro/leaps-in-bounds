module

public import LeapsInBounds.Proofs.C7.Base
public import LeapsInBounds.Proofs.C7.Local

namespace LeapsInBounds.Proofs.C7

/-- The three comparisons specify the vertical orders of the pairs
in the bottom-right, top-left and top-right quadrants. -/
public theorem case5 {p : Fin 7 → Point} (h : Pattern p)
    (hy0 : axis p 1 true ≤ axis p 0 true)
    (hy1 : axis p 2 true ≤ axis p 3 true)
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
  have s02 := startGap h 0 1 true hy0 hi00 lo10 p1.1.2 p0.1.1 (by decide)
  have lo02 := gapLo s02 p1.2.1
  have hi12 := gapHi s02 p0.2.2
  have s20 := startGap h 3 2 false (show axis p 2 false ≤ axis p 3 false from mul_le_mul_of_nonneg_right h.x23 (by norm_num : (0:ℝ) ≤ 10000)) p3.2.2 p2.2.1 p2.2.2 p3.2.1 (by decide)
  have lo30 := gapLo s20 p2.1.1
  have hi20 := gapHi s20 p3.1.2
  have s22 := startGap h 3 2 true hy1 p3.1.2 p2.1.1 hi20 lo30 (by decide)
  have lo32 := gapLo s22 p2.2.1
  have hi22 := gapHi s22 p3.2.2
  have s40 := startGap h 5 4 false (show axis p 4 false ≤ axis p 5 false from mul_le_mul_of_nonneg_right h.x45 (by norm_num : (0:ℝ) ≤ 10000)) p5.2.2 p4.2.1 p4.2.2 p5.2.1 (by decide)
  have lo50 := gapLo s40 p4.1.1
  have hi40 := gapHi s40 p5.1.2
  have s42 := startGap h 4 5 true hy2 hi40 lo50 p5.1.2 p4.1.1 (by decide)
  have lo42 := gapLo s42 p5.2.1
  have hi52 := gapHi s42 p4.2.2
  have g1 := gap_step h 4 3 false 16386 p4.1.1 p3.1.2 p4.2.2 lo32 p3.2.2 lo42 (by decide)
  have l2 := gapLo g1 lo30
  have u3 := gapHi g1 hi40
  have g4 := gap_step h 5 4 false 7194 lo50 hi40 hi52 lo42 p4.2.2 p5.2.1 (by decide)
  have l5 := gapLo g4 l2
  have g6 := gap_step h 4 5 true 14532 lo42 hi52 hi40 l5 p5.1.2 l2 (by decide)
  have l7 := gapLo g6 p5.2.1
  have u8 := gapHi g6 p4.2.2
  have g9 := gap_step h 3 2 false 7194 lo30 hi20 p3.2.2 p2.2.1 hi22 lo32 (by decide)
  have u10 := gapHi g9 u3
  have g11 := gap_step h 3 2 true 14532 lo32 hi22 u3 p2.1.1 u10 lo30 (by decide)
  have l12 := gapLo g11 p2.2.1
  have u13 := gapHi g11 p3.2.2
  have g14 := gap_step h 4 3 false 19569 l2 u3 p4.2.2 l12 p3.2.2 l7 (by decide)
  have l15 := gapLo g14 lo30
  have u16 := gapHi g14 hi40
  have g17 := gap_step h 5 0 false 12521 l5 hi00 u8 lo02 p0.2.2 p5.2.1 (by decide)
  have l18 := gapLo g17 p0.1.1
  have u19 := gapHi g17 p5.1.2
  have g20 := gap_step h 5 0 true 7194 p5.2.1 p0.2.2 p5.1.2 p0.1.1 u19 l18 (by decide)
  have u21 := gapHi g20 u8
  have g22 := gap_step h 5 1 true 16386 p5.2.1 hi12 p5.1.2 lo10 p1.1.2 l18 (by decide)
  have u23 := gapHi g22 u8
  have g24 := gap_step h 5 4 false 7194 l18 hi40 u8 l7 p4.2.2 p5.2.1 (by decide)
  have l25 := gapLo g24 l15
  have g26 := gap_step h 4 5 true 16986 l7 u8 hi40 l25 p5.1.2 l15 (by decide)
  have l27 := gapLo g26 p5.2.1
  have u28 := gapHi g26 p4.2.2
  have g29 := gap_step h 0 6 false 12521 p0.1.1 p6.1.2 u21 p6.2.1 p6.2.2 lo02 (by decide)
  have u30 := gapHi g29 u19
  have g31 := gap_step h 2 6 true 15786 p2.2.1 p6.2.2 u10 p6.1.1 u30 p2.1.1 (by decide)
  have u32 := gapHi g31 u13
  have g33 := gap_step h 1 0 false 12521 lo10 u19 u23 lo02 u21 p1.2.1 (by decide)
  have l34 := gapLo g33 p0.1.1
  have g35 := gap_step h 3 2 false 7194 lo30 u10 p3.2.2 p2.2.1 u13 l12 (by decide)
  have u36 := gapHi g35 u16
  have g37 := gap_step h 3 2 true 16986 l12 u13 u16 p2.1.1 u36 lo30 (by decide)
  have l38 := gapLo g37 p2.2.1
  have u39 := gapHi g37 p3.2.2
  have g40 := gap_step h 4 3 false 19929 l15 u16 p4.2.2 l38 p3.2.2 l27 (by decide)
  have l41 := gapLo g40 lo30
  have u42 := gapHi g40 hi40
  have g43 := gap_step h 5 0 false 15076 l25 u19 u28 lo02 u21 p5.2.1 (by decide)
  have u44 := gapHi g43 p5.1.2
  have g45 := gap_step h 5 0 true 7194 p5.2.1 u21 p5.1.2 p0.1.1 u44 l25 (by decide)
  have u46 := gapHi g45 u28
  have g47 := gap_step h 5 1 true 19034 p5.2.1 u23 p5.1.2 l34 p1.1.2 l25 (by decide)
  have l48 := gapLo g47 p1.2.1
  have u49 := gapHi g47 u28
  have g50 := gap_step h 5 4 false 8098 l25 hi40 u28 l27 p4.2.2 l48 (by decide)
  have l51 := gapLo g50 l41
  have u52 := gapHi g50 p5.1.2
  have g53 := gap_step h 4 5 true 17204 l27 u28 u52 l51 p5.1.2 l41 (by decide)
  have l54 := gapLo g53 l48
  have u55 := gapHi g53 p4.2.2
  have g56 := gap_step h 0 6 false 15076 p0.1.1 u30 u46 p6.2.1 u32 lo02 (by decide)
  have u57 := gapHi g56 u44
  have g58 := gap_step h 2 6 true 18670 p2.2.1 u32 u36 p6.1.1 u57 p2.1.1 (by decide)
  have l59 := gapLo g58 p6.2.1
  have u60 := gapHi g58 u39
  have g61 := gap_step h 1 0 false 15076 l34 u44 u49 lo02 u46 p1.2.1 (by decide)
  have l62 := gapLo g61 p0.1.1
  have g63 := gap_step h 3 2 false 7220 lo30 u36 p3.2.2 l59 u39 l38 (by decide)
  have l64 := gapLo g63 p2.1.1
  have u65 := gapHi g63 u42
  have g66 := gap_step h 3 2 true 17204 l38 u39 u42 p2.1.1 u65 l64 (by decide)
  have l67 := gapLo g66 l59
  have u68 := gapHi g66 p3.2.2
  have g69 := gap_step h 4 3 false 19947 l41 u42 p4.2.2 l67 p3.2.2 l54 (by decide)
  have l70 := gapLo g69 l64
  have u71 := gapHi g69 u52
  have g72 := gap_step h 5 0 false 15264 l51 u44 u55 lo02 u46 l48 (by decide)
  have u73 := gapHi g72 p5.1.2
  have g74 := gap_step h 5 0 true 7194 l48 u46 p5.1.2 p0.1.1 u73 l51 (by decide)
  have u75 := gapHi g74 u55
  have g76 := gap_step h 5 1 true 19676 l48 u49 p5.1.2 l62 p1.1.2 l51 (by decide)
  have l77 := gapLo g76 p1.2.1
  have u78 := gapHi g76 u55
  have g79 := gap_step h 5 4 false 9415 l51 u52 u55 l54 p4.2.2 l77 (by decide)
  have l80 := gapLo g79 l70
  have u81 := gapHi g79 p5.1.2
  have g82 := gap_step h 4 5 true 17230 l54 u55 u81 l80 p5.1.2 l70 (by decide)
  have l83 := gapLo g82 l77
  have u84 := gapHi g82 p4.2.2
  have g85 := gap_step h 0 6 false 15264 p0.1.1 u57 u75 p6.2.1 u60 lo02 (by decide)
  have u86 := gapHi g85 u73
  have g87 := gap_step h 2 6 true 18811 l59 u60 u65 p6.1.1 u86 p2.1.1 (by decide)
  have l88 := gapLo g87 p6.2.1
  have u89 := gapHi g87 u68
  have g90 := gap_step h 1 0 false 15264 l62 u73 u78 lo02 u75 p1.2.1 (by decide)
  have l91 := gapLo g90 p0.1.1
  have g92 := gap_step h 3 2 false 7574 l64 u65 p3.2.2 l88 u68 l67 (by decide)
  have l93 := gapLo g92 p2.1.1
  have u94 := gapHi g92 u71
  have g95 := gap_step h 3 2 true 17718 l67 u68 u71 p2.1.1 u94 l93 (by decide)
  have l96 := gapLo g95 l88
  have u97 := gapHi g95 p3.2.2
  have g98 := gap_step h 4 3 false 19984 l70 u71 p4.2.2 l96 p3.2.2 l83 (by decide)
  have l99 := gapLo g98 l93
  have u100 := gapHi g98 u81
  have g101 := gap_step h 5 0 false 15286 l80 u73 u84 lo02 u75 l77 (by decide)
  have u102 := gapHi g101 p5.1.2
  have g103 := gap_step h 5 0 true 7194 l77 u75 p5.1.2 p0.1.1 u102 l80 (by decide)
  have u104 := gapHi g103 u84
  have g105 := gap_step h 5 1 true 19709 l77 u78 p5.1.2 l91 p1.1.2 l80 (by decide)
  have l106 := gapLo g105 p1.2.1
  have g108 := gap_step h 5 4 false 9477 l80 u81 u84 l83 p4.2.2 l106 (by decide)
  have l109 := gapLo g108 l99
  have u110 := gapHi g108 p5.1.2
  have g111 := gap_step h 4 5 true 17455 l83 u84 u110 l109 p5.1.2 l99 (by decide)
  have l112 := gapLo g111 l106
  have u113 := gapHi g111 p4.2.2
  have g114 := gap_step h 0 6 false 15286 p0.1.1 u86 u104 p6.2.1 u89 lo02 (by decide)
  have u115 := gapHi g114 u102
  have g116 := gap_step h 6 2 false 3965 p6.1.1 u94 u89 l88 u97 p6.2.1 (by decide)
  have l117 := gapLo g116 p2.1.1
  have g118 := gap_step h 2 6 true 18826 l88 u89 u94 l117 u115 p2.1.1 (by decide)
  have l119 := gapLo g118 p6.2.1
  have u120 := gapHi g118 u97
  have g123 := gap_step h 3 2 false 7611 l93 u94 p3.2.2 l119 u97 l96 (by decide)
  have l124 := gapLo g123 p2.1.1
  have u125 := gapHi g123 u100
  have g126 := gap_step h 3 2 true 18364 l96 u97 u100 p2.1.1 u125 l124 (by decide)
  have l127 := gapLo g126 l119
  have u128 := gapHi g126 p3.2.2
  have g129 := gap_step h 4 3 false 19999 l99 u100 p4.2.2 l127 p3.2.2 l112 (by decide)
  have u131 := gapHi g129 u110
  have g132 := gap_step h 5 0 false 15473 l109 u102 u113 lo02 u104 l106 (by decide)
  have u133 := gapHi g132 p5.1.2
  have g134 := gap_step h 5 0 true 7194 l106 u104 p5.1.2 p0.1.1 u133 l109 (by decide)
  have u135 := gapHi g134 u113
  have g147 := gap_step h 0 6 false 15473 p0.1.1 u115 u135 p6.2.1 u120 lo02 (by decide)
  have u149 := gapHi g147 u133
  have g152 := gap_step h 6 2 false 6374 l117 u125 u120 l119 u128 p6.2.1 (by decide)
  have l153 := gapLo g152 p2.1.1
  have u154 := gapHi g152 u149
  have g155 := gap_step h 2 6 true 18956 l119 u120 u154 l153 u149 p2.1.1 (by decide)
  have l156 := gapLo g155 p6.2.1
  have g164 := gap_step h 2 3 false 7920 p2.1.1 u131 u128 l127 p3.2.2 l156 (by decide)
  exact clash g164 u154 l124 (by decide)

end LeapsInBounds.Proofs.C7
