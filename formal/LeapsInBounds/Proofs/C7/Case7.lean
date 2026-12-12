module

public import LeapsInBounds.Proofs.C7.Base
public import LeapsInBounds.Proofs.C7.Local

namespace LeapsInBounds.Proofs.C7

/-- The three comparisons specify the vertical orders of the pairs
in the bottom-right, top-left and top-right quadrants. -/
public theorem case7 {p : Fin 7 → Point} (h : Pattern p)
    (hy0 : axis p 1 true ≤ axis p 0 true)
    (hy1 : axis p 3 true ≤ axis p 2 true)
    (hy2 : axis p 5 true ≤ axis p 4 true) : False := by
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
  have s22 := startGap h 2 3 true hy1 hi20 lo30 p3.1.2 p2.1.1 (by decide)
  have lo22 := gapLo s22 p3.2.1
  have hi32 := gapHi s22 p2.2.2
  have s40 := startGap h 5 4 false (show axis p 4 false ≤ axis p 5 false from mul_le_mul_of_nonneg_right h.x45 (by norm_num : (0:ℝ) ≤ 10000)) p5.2.2 p4.2.1 p4.2.2 p5.2.1 (by decide)
  have lo50 := gapLo s40 p4.1.1
  have hi40 := gapHi s40 p5.1.2
  have s42 := startGap h 4 5 true hy2 hi40 lo50 p5.1.2 p4.1.1 (by decide)
  have lo42 := gapLo s42 p5.2.1
  have hi52 := gapHi s42 p4.2.2
  refine branch p 0 false 24393 ?_ ?_
  · intro cut3
    refine branch p 0 true 12927 ?_ ?_
    · intro cut4
      have g5 := gap_step h 1 0 false 15260 lo10 cut3 hi12 lo02 cut4 p1.2.1 (by decide)
      have u7 := gapHi g5 p1.1.2
      have g10 := gap_step h 3 0 true 13378 p3.2.1 cut4 p3.1.2 p0.1.1 u7 lo30 (by decide)
      have l11 := gapLo g10 lo02
      have g12 := gap_step h 3 2 false 10930 lo30 hi20 hi32 lo22 p2.2.2 l11 (by decide)
      have l13 := gapLo g12 p2.1.1
      have u14 := gapHi g12 p3.1.2
      have g15 := gap_step h 2 3 true 7194 lo22 hi32 u14 l13 p3.1.2 p2.1.1 (by decide)
      have l16 := gapLo g15 l11
      have g17 := gap_step h 4 3 false 10930 p4.1.1 p3.1.2 p4.2.2 l11 hi32 lo42 (by decide)
      have l18 := gapLo g17 l13
      have g19 := gap_step h 4 3 true 5610 lo42 hi32 hi40 l13 p3.1.2 l18 (by decide)
      have l20 := gapLo g19 l11
      have g21 := gap_step h 5 3 false 16386 lo50 p3.1.2 hi52 l11 hi32 p5.2.1 (by decide)
      have l22 := gapLo g21 l13
      have g23 := gap_step h 5 4 false 7194 l22 hi40 hi52 l20 p4.2.2 p5.2.1 (by decide)
      have l24 := gapLo g23 l18
      have g25 := gap_step h 4 5 true 12686 l20 hi52 hi40 l24 p5.1.2 l18 (by decide)
      have l26 := gapLo g25 p5.2.1
      have g30 := gap_step h 3 0 true 16616 l11 cut4 p3.1.2 p0.1.1 u7 l13 (by decide)
      have l31 := gapLo g30 lo02
      have g32 := gap_step h 3 2 false 14746 l13 u14 hi32 l16 p2.2.2 l31 (by decide)
      have l33 := gapLo g32 p2.1.1
      have g37 := gap_step h 4 3 false 14746 l18 p3.1.2 p4.2.2 l31 hi32 l26 (by decide)
      have l38 := gapLo g37 l33
      have u39 := gapHi g37 hi40
      have g40 := gap_step h 4 3 true 12783 l26 hi32 hi40 l33 u39 l38 (by decide)
      have u42 := gapHi g40 p4.2.2
      have g50 := gap_step h 0 3 false 9959 p0.1.1 u39 cut4 l31 u42 lo02 (by decide)
      exact clash g50 u7 l33 (by decide)
    · intro cut51
      have g52 := gap_step h 0 3 false 10205 p0.1.1 p3.1.2 p0.2.2 p3.2.1 hi32 cut51 (by decide)
      have u53 := gapHi g52 cut3
      have g54 := gap_step h 3 0 true 10207 p3.2.1 p0.2.2 u53 p0.1.1 cut3 lo30 (by decide)
      have l55 := gapLo g54 cut51
      have g56 := gap_step h 3 2 false 14097 lo30 hi20 hi32 lo22 p2.2.2 l55 (by decide)
      have l57 := gapLo g56 p2.1.1
      have u58 := gapHi g56 u53
      have g59 := gap_step h 2 3 true 14096 lo22 hi32 u58 l57 u53 p2.1.1 (by decide)
      have u61 := gapHi g59 p2.2.2
      have g62 := gap_step h 4 0 true 16386 lo42 p0.2.2 hi40 p0.1.1 cut3 p4.1.1 (by decide)
      have l63 := gapLo g62 cut51
      have g64 := gap_step h 4 3 false 14097 p4.1.1 u53 p4.2.2 l55 u61 l63 (by decide)
      have l65 := gapLo g64 l57
      have g66 := gap_step h 4 3 true 11959 l63 u61 hi40 l57 u53 l65 (by decide)
      have l67 := gapLo g66 l55
      have g68 := gap_step h 5 0 false 10205 lo50 cut3 hi52 cut51 p0.2.2 p5.2.1 (by decide)
      have l69 := gapLo g68 p0.1.1
      have g70 := gap_step h 5 0 true 7194 p5.2.1 p0.2.2 p5.1.2 p0.1.1 cut3 l69 (by decide)
      have l71 := gapLo g70 cut51
      have g72 := gap_step h 5 3 false 18737 l69 u53 hi52 l55 u61 l71 (by decide)
      have l73 := gapLo g72 l57
      have g74 := gap_step h 4 5 false 10205 l65 p5.1.2 p4.2.2 l71 hi52 l67 (by decide)
      exact clash g74 hi40 l73 (by decide)
  · intro cut75
    have g76 := gap_step h 1 0 false 7194 lo10 hi00 hi12 lo02 p0.2.2 p1.2.1 (by decide)
    have l77 := gapLo g76 cut75
    have g78 := gap_step h 0 1 true 15259 lo02 hi12 hi00 l77 p1.1.2 cut75 (by decide)
    have l79 := gapLo g78 p1.2.1
    have g90 := gap_step h 0 5 false 13376 cut75 p5.1.2 p0.2.2 p5.2.1 hi52 l79 (by decide)
    exact clash g90 hi00 lo50 (by decide)

end LeapsInBounds.Proofs.C7
