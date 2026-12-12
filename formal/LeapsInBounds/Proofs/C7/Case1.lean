module

public import LeapsInBounds.Proofs.C7.Base
public import LeapsInBounds.Proofs.C7.Local

namespace LeapsInBounds.Proofs.C7

/-- The three comparisons specify the vertical orders of the pairs
in the bottom-right, top-left and top-right quadrants. -/
public theorem case1 {p : Fin 7 → Point} (h : Pattern p)
    (hy0 : axis p 1 true ≤ axis p 0 true)
    (hy1 : axis p 2 true ≤ axis p 3 true)
    (hy2 : axis p 4 true ≤ axis p 5 true) : False := by
  have p0 := initial (p := p) (i := 0) h.p0
  have p1 := initial (p := p) (i := 1) h.p1
  have p2 := initial (p := p) (i := 2) h.p2
  have p3 := initial (p := p) (i := 3) h.p3
  have p4 := initial (p := p) (i := 4) h.p4
  have p5 := initial (p := p) (i := 5) h.p5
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
  have s40 := startGap h 5 4 false (show axis p 4 false ≤ axis p 5 false from mul_le_mul_of_nonneg_right h.x45 (by norm_num : (0:ℝ) ≤ 10000)) p5.2.2 p4.2.1 p4.2.2 p5.2.1 (by decide)
  have lo50 := gapLo s40 p4.1.1
  have hi40 := gapHi s40 p5.1.2
  have s42 := startGap h 5 4 true hy2 p5.1.2 p4.1.1 hi40 lo50 (by decide)
  have lo52 := gapLo s42 p4.2.1
  have hi42 := gapHi s42 p5.2.2
  have g1 := gap_step h 4 0 true 16386 p4.2.1 p0.2.2 hi40 p0.1.1 hi00 p4.1.1 (by decide)
  have l2 := gapLo g1 lo02
  have u3 := gapHi g1 hi42
  have g4 := gap_step h 4 3 false 14532 p4.1.1 p3.1.2 hi42 lo32 p3.2.2 l2 (by decide)
  have l5 := gapLo g4 lo30
  have g7 := gap_step h 5 4 false 14532 lo50 hi40 p5.2.2 l2 hi42 lo52 (by decide)
  have l8 := gapLo g7 l5
  have u9 := gapHi g7 p5.1.2
  have g10 := gap_step h 5 4 true 12521 lo52 hi42 p5.1.2 l5 u9 l8 (by decide)
  have u12 := gapHi g10 p5.2.2
  have g17 := gap_step h 1 0 false 14532 lo10 hi00 hi12 lo02 u3 p1.2.1 (by decide)
  have u19 := gapHi g17 p1.1.2
  have g27 := gap_step h 0 4 false 9488 p0.1.1 u9 u3 l2 u12 lo02 (by decide)
  exact clash g27 u19 l5 (by decide)

end LeapsInBounds.Proofs.C7
