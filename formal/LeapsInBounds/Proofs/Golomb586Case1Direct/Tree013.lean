/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut32
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut34
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree012

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem node_0156 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h5 : x 5 = 75) (h7 : x 7 = 133) (h10 : x 10 = 187) (h11 : x 11 = 217) (h12 : x 12 = 243) (h18 : x 18 = 392) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 14 ≤ (-158 : ℤ) := by
    have hc := cut_688 x h
    rw [h0, h1, h2, h3, h5, h7, h10, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 10 - x 0 ≤ (187 : ℤ) := by
    omega
  have e3 : x 14 - x 10 ≤ (108 : ℤ) := by
    have hc := cut_644 x h
    rw [h0, h1, h2, h3, h5, h7, h10, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (291 : ℤ) ≤ x 14 ∧ x 14 ≤ (295 : ℤ) := by omega
  have hcases : x 14 = 291 ∨ x 14 = 292 ∨ x 14 = 293 ∨ x 14 = 294 ∨ x 14 = 295 := by omega
  rcases hcases with h14 | h14 | h14 | h14 | h14
  · exact clash h h1 h11 h5 h14 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h11 h5 h14 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h14 h14 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h14 h14 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h14 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0157 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h5 : x 5 = 75) (h7 : x 7 = 133) (h10 : x 10 = 187) (h11 : x 11 = 217) (h12 : x 12 = 244) (h18 : x 18 = 392) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 14 ≤ (-158 : ℤ) := by
    have hc := cut_686 x h
    rw [h0, h1, h2, h3, h5, h7, h10, h11, h12, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 10 - x 0 ≤ (187 : ℤ) := by
    omega
  have e3 : x 14 - x 10 ≤ (108 : ℤ) := by
    have hc := cut_642 x h
    rw [h0, h1, h2, h3, h5, h7, h10, h11, h12, h18, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (291 : ℤ) ≤ x 14 ∧ x 14 ≤ (295 : ℤ) := by omega
  have hcases : x 14 = 291 ∨ x 14 = 292 ∨ x 14 = 293 ∨ x 14 = 294 ∨ x 14 = 295 := by omega
  rcases hcases with h14 | h14 | h14 | h14 | h14
  · exact clash h h1 h11 h5 h14 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h11 h5 h14 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h14 h14 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h14 h14 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h14 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0158 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h5 : x 5 = 75) (h7 : x 7 = 133) (h10 : x 10 = 187) (h11 : x 11 = 217) (h18 : x 18 = 392) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 12 ≤ (-109 : ℤ) := by
    have hc := cut_657 x h
    rw [h0, h1, h2, h3, h5, h7, h10, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 10 - x 0 ≤ (187 : ℤ) := by
    omega
  have e3 : x 12 - x 10 ≤ (58 : ℤ) := by
    have hc := cut_646 x h
    rw [h0, h1, h2, h3, h5, h7, h10, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (242 : ℤ) ≤ x 12 ∧ x 12 ≤ (245 : ℤ) := by omega
  have hcases : x 12 = 242 ∨ x 12 = 243 ∨ x 12 = 244 ∨ x 12 = 245 := by omega
  rcases hcases with h12 | h12 | h12 | h12
  · exact node_0155 x h h0 h1 h2 h3 h5 h7 h10 h11 h12 h18 h21 h25 h26 h27 h28
  · exact node_0156 x h h0 h1 h2 h3 h5 h7 h10 h11 h12 h18 h21 h25 h26 h27 h28
  · exact node_0157 x h h0 h1 h2 h3 h5 h7 h10 h11 h12 h18 h21 h25 h26 h27 h28
  · exact clash h h5 h10 h7 h12 (by decide) (by decide) (by decide) (by decide)

theorem node_0159 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h5 : x 5 = 76) (h7 : x 7 = 133) (h10 : x 10 = 187) (h11 : x 11 = 217) (h12 : x 12 = 242) (h18 : x 18 = 392) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 14 ≤ (-158 : ℤ) := by
    have hc := cut_689 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 10 - x 0 ≤ (187 : ℤ) := by
    omega
  have e3 : x 14 - x 10 ≤ (108 : ℤ) := by
    have hc := cut_645 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (291 : ℤ) ≤ x 14 ∧ x 14 ≤ (295 : ℤ) := by omega
  have hcases : x 14 = 291 ∨ x 14 = 292 ∨ x 14 = 293 ∨ x 14 = 294 ∨ x 14 = 295 := by omega
  rcases hcases with h14 | h14 | h14 | h14 | h14
  · exact clash h h3 h14 h14 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h11 h5 h14 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h11 h5 h14 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h14 h14 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h14 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0160 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h5 : x 5 = 76) (h7 : x 7 = 133) (h10 : x 10 = 187) (h11 : x 11 = 217) (h12 : x 12 = 243) (h18 : x 18 = 392) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 14 ≤ (-158 : ℤ) := by
    have hc := cut_689 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 10 - x 0 ≤ (187 : ℤ) := by
    omega
  have e3 : x 14 - x 10 ≤ (108 : ℤ) := by
    have hc := cut_645 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (291 : ℤ) ≤ x 14 ∧ x 14 ≤ (295 : ℤ) := by omega
  have hcases : x 14 = 291 ∨ x 14 = 292 ∨ x 14 = 293 ∨ x 14 = 294 ∨ x 14 = 295 := by omega
  rcases hcases with h14 | h14 | h14 | h14 | h14
  · exact clash h h3 h14 h14 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h11 h5 h14 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h11 h5 h14 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h14 h14 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h14 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0161 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h5 : x 5 = 76) (h7 : x 7 = 133) (h10 : x 10 = 187) (h11 : x 11 = 217) (h12 : x 12 = 246) (h18 : x 18 = 392) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 14 ≤ (-158 : ℤ) := by
    have hc := cut_686 x h
    rw [h0, h1, h2, h3, h5, h7, h10, h11, h12, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 10 - x 0 ≤ (187 : ℤ) := by
    omega
  have e3 : x 14 - x 10 ≤ (108 : ℤ) := by
    have hc := cut_642 x h
    rw [h0, h1, h2, h3, h5, h7, h10, h11, h12, h18, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (291 : ℤ) ≤ x 14 ∧ x 14 ≤ (295 : ℤ) := by omega
  have hcases : x 14 = 291 ∨ x 14 = 292 ∨ x 14 = 293 ∨ x 14 = 294 ∨ x 14 = 295 := by omega
  rcases hcases with h14 | h14 | h14 | h14 | h14
  · exact clash h h3 h14 h14 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h11 h5 h14 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h11 h5 h14 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h14 h14 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h14 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0162 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h5 : x 5 = 76) (h7 : x 7 = 133) (h10 : x 10 = 187) (h11 : x 11 = 217) (h18 : x 18 = 392) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 12 ≤ (-109 : ℤ) := by
    have hc := cut_658 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 10 - x 0 ≤ (187 : ℤ) := by
    omega
  have e3 : x 12 - x 10 ≤ (59 : ℤ) := by
    have hc := cut_646 x h
    rw [h0, h1, h2, h3, h5, h7, h10, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (242 : ℤ) ≤ x 12 ∧ x 12 ≤ (246 : ℤ) := by omega
  have hcases : x 12 = 242 ∨ x 12 = 243 ∨ x 12 = 244 ∨ x 12 = 245 ∨ x 12 = 246 := by omega
  rcases hcases with h12 | h12 | h12 | h12 | h12
  · exact node_0159 x h h0 h1 h2 h3 h5 h7 h10 h11 h12 h18 h21 h25 h26 h27 h28
  · exact node_0160 x h h0 h1 h2 h3 h5 h7 h10 h11 h12 h18 h21 h25 h26 h27 h28
  · exact clash h h5 h10 h7 h12 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h12 h11 h21 (by decide) (by decide) (by decide) (by decide)
  · exact node_0161 x h h0 h1 h2 h3 h5 h7 h10 h11 h12 h18 h21 h25 h26 h27 h28

theorem node_0163 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h5 : x 5 = 77) (h7 : x 7 = 133) (h10 : x 10 = 187) (h11 : x 11 = 217) (h12 : x 12 = 242) (h18 : x 18 = 392) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 14 ≤ (-158 : ℤ) := by
    have hc := cut_689 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 10 - x 0 ≤ (187 : ℤ) := by
    omega
  have e3 : x 14 - x 10 ≤ (108 : ℤ) := by
    have hc := cut_645 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (291 : ℤ) ≤ x 14 ∧ x 14 ≤ (295 : ℤ) := by omega
  have hcases : x 14 = 291 ∨ x 14 = 292 ∨ x 14 = 293 ∨ x 14 = 294 ∨ x 14 = 295 := by omega
  rcases hcases with h14 | h14 | h14 | h14 | h14
  · exact clash h h3 h14 h14 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h14 h14 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h11 h5 h14 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h11 h5 h14 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h14 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0164 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h5 : x 5 = 77) (h7 : x 7 = 133) (h10 : x 10 = 187) (h11 : x 11 = 217) (h12 : x 12 = 244) (h18 : x 18 = 392) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 14 ≤ (-158 : ℤ) := by
    have hc := cut_689 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 10 - x 0 ≤ (187 : ℤ) := by
    omega
  have e3 : x 14 - x 10 ≤ (108 : ℤ) := by
    have hc := cut_645 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (291 : ℤ) ≤ x 14 ∧ x 14 ≤ (295 : ℤ) := by omega
  have hcases : x 14 = 291 ∨ x 14 = 292 ∨ x 14 = 293 ∨ x 14 = 294 ∨ x 14 = 295 := by omega
  rcases hcases with h14 | h14 | h14 | h14 | h14
  · exact clash h h3 h14 h14 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h14 h14 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h11 h5 h14 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h11 h5 h14 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h14 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0165 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h5 : x 5 = 77) (h7 : x 7 = 133) (h10 : x 10 = 187) (h11 : x 11 = 217) (h12 : x 12 = 246) (h18 : x 18 = 392) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 14 ≤ (-158 : ℤ) := by
    have hc := cut_687 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h12, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 10 - x 0 ≤ (187 : ℤ) := by
    omega
  have e3 : x 14 - x 10 ≤ (108 : ℤ) := by
    have hc := cut_643 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h12, h18, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (291 : ℤ) ≤ x 14 ∧ x 14 ≤ (295 : ℤ) := by omega
  have hcases : x 14 = 291 ∨ x 14 = 292 ∨ x 14 = 293 ∨ x 14 = 294 ∨ x 14 = 295 := by omega
  rcases hcases with h14 | h14 | h14 | h14 | h14
  · exact clash h h3 h14 h14 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h14 h14 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h11 h5 h14 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h11 h5 h14 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h14 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0166 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h5 : x 5 = 77) (h7 : x 7 = 133) (h10 : x 10 = 187) (h11 : x 11 = 217) (h18 : x 18 = 392) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 12 ≤ (-109 : ℤ) := by
    have hc := cut_658 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 10 - x 0 ≤ (187 : ℤ) := by
    omega
  have e3 : x 12 - x 10 ≤ (59 : ℤ) := by
    have hc := cut_647 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (242 : ℤ) ≤ x 12 ∧ x 12 ≤ (246 : ℤ) := by omega
  have hcases : x 12 = 242 ∨ x 12 = 243 ∨ x 12 = 244 ∨ x 12 = 245 ∨ x 12 = 246 := by omega
  rcases hcases with h12 | h12 | h12 | h12 | h12
  · exact node_0163 x h h0 h1 h2 h3 h5 h7 h10 h11 h12 h18 h21 h25 h26 h27 h28
  · exact clash h h5 h10 h7 h12 (by decide) (by decide) (by decide) (by decide)
  · exact node_0164 x h h0 h1 h2 h3 h5 h7 h10 h11 h12 h18 h21 h25 h26 h27 h28
  · exact clash h h2 h12 h11 h21 (by decide) (by decide) (by decide) (by decide)
  · exact node_0165 x h h0 h1 h2 h3 h5 h7 h10 h11 h12 h18 h21 h25 h26 h27 h28

theorem node_0167 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h5 : x 5 = 78) (h7 : x 7 = 133) (h10 : x 10 = 187) (h11 : x 11 = 217) (h12 : x 12 = 243) (h18 : x 18 = 392) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 14 ≤ (-158 : ℤ) := by
    have hc := cut_689 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 10 - x 0 ≤ (187 : ℤ) := by
    omega
  have e3 : x 14 - x 10 ≤ (108 : ℤ) := by
    have hc := cut_645 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (291 : ℤ) ≤ x 14 ∧ x 14 ≤ (295 : ℤ) := by omega
  have hcases : x 14 = 291 ∨ x 14 = 292 ∨ x 14 = 293 ∨ x 14 = 294 ∨ x 14 = 295 := by omega
  rcases hcases with h14 | h14 | h14 | h14 | h14
  · exact clash h h3 h14 h14 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h14 h14 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h14 h14 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h11 h5 h14 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h11 h5 h14 (by decide) (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.Golomb586Case1Direct
