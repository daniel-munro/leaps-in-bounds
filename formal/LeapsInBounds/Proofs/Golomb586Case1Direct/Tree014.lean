/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut01
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut03
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut05
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut13
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut20
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut32
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut34
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut37
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut47
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree013

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem node_0168 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h5 : x 5 = 78) (h7 : x 7 = 133) (h10 : x 10 = 187) (h11 : x 11 = 217) (h12 : x 12 = 244) (h18 : x 18 = 392) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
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

theorem node_0169 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h5 : x 5 = 78) (h7 : x 7 = 133) (h10 : x 10 = 187) (h11 : x 11 = 217) (h12 : x 12 = 246) (h18 : x 18 = 392) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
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
  · exact clash h h1 h14 h14 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h11 h5 h14 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h11 h5 h14 (by decide) (by decide) (by decide) (by decide)

theorem node_0170 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h5 : x 5 = 78) (h7 : x 7 = 133) (h10 : x 10 = 187) (h11 : x 11 = 217) (h18 : x 18 = 392) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 12 ≤ (-110 : ℤ) := by
    have hc := cut_659 x h
    rw [h0, h1, h2, h3, h5, h7, h10, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 10 - x 0 ≤ (187 : ℤ) := by
    omega
  have e3 : x 12 - x 10 ≤ (59 : ℤ) := by
    have hc := cut_647 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (243 : ℤ) ≤ x 12 ∧ x 12 ≤ (246 : ℤ) := by omega
  have hcases : x 12 = 243 ∨ x 12 = 244 ∨ x 12 = 245 ∨ x 12 = 246 := by omega
  rcases hcases with h12 | h12 | h12 | h12
  · exact node_0167 x h h0 h1 h2 h3 h5 h7 h10 h11 h12 h18 h21 h25 h26 h27 h28
  · exact node_0168 x h h0 h1 h2 h3 h5 h7 h10 h11 h12 h18 h21 h25 h26 h27 h28
  · exact clash h h2 h12 h11 h21 (by decide) (by decide) (by decide) (by decide)
  · exact node_0169 x h h0 h1 h2 h3 h5 h7 h10 h11 h12 h18 h21 h25 h26 h27 h28

theorem node_0171 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h10 : x 10 = 187) (h11 : x 11 = 217) (h18 : x 18 = 392) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 5 ≤ (59 : ℤ) := by
    have hc := cut_652 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 10 - x 0 ≤ (187 : ℤ) := by
    omega
  have e3 : x 5 - x 10 ≤ (-109 : ℤ) := by
    have hc := cut_656 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (74 : ℤ) ≤ x 5 ∧ x 5 ≤ (78 : ℤ) := by omega
  have hcases : x 5 = 74 ∨ x 5 = 75 ∨ x 5 = 76 ∨ x 5 = 77 ∨ x 5 = 78 := by omega
  rcases hcases with h5 | h5 | h5 | h5 | h5
  · exact clash h h3 h18 h5 h21 (by decide) (by decide) (by decide) (by decide)
  · exact node_0158 x h h0 h1 h2 h3 h5 h7 h10 h11 h18 h21 h25 h26 h27 h28
  · exact node_0162 x h h0 h1 h2 h3 h5 h7 h10 h11 h18 h21 h25 h26 h27 h28
  · exact node_0166 x h h0 h1 h2 h3 h5 h7 h10 h11 h18 h21 h25 h26 h27 h28
  · exact node_0170 x h h0 h1 h2 h3 h5 h7 h10 h11 h18 h21 h25 h26 h27 h28

theorem node_0172 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h18 : x 18 = 392) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-176 : ℤ) := by
    have hc := cut_648 x h
    rw [h0, h1, h2, h3, h7, h11, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 3 - x 0 ≤ (11 : ℤ) := by
    omega
  have e3 : x 10 - x 3 ≤ (184 : ℤ) := by
    have hc := cut_026 x h
    rw [h0, h1, h2, h3, h7, h18, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (187 : ℤ) ≤ x 10 ∧ x 10 ≤ (195 : ℤ) := by omega
  have hcases : x 10 = 187 ∨ x 10 = 188 ∨ x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 ∨ x 10 = 195 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10 | h10
  · exact node_0171 x h h0 h1 h2 h3 h7 h10 h11 h18 h21 h25 h26 h27 h28
  · exact clash h h0 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0173 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 393) (h21 : x 21 = 455) (h24 : x 24 = 549) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-179 : ℤ) := by
    have hc := cut_947 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 17 - x 0 ≤ (372 : ℤ) := by
    omega
  have e3 : x 10 - x 17 ≤ (-179 : ℤ) := by
    have hc := cut_950 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (190 : ℤ) ≤ x 10 ∧ x 10 ≤ (193 : ℤ) := by omega
  have hcases : x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 := by omega
  rcases hcases with h10 | h10 | h10 | h10
  · exact clash h h0 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0174 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 393) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 17 - x 24 ≤ (-177 : ℤ) := by
    have hc := cut_756 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 17 ≤ (-372 : ℤ) := by
    omega
  have e2 : x 18 - x 0 ≤ (393 : ℤ) := by
    omega
  have e3 : x 24 - x 18 ≤ (157 : ℤ) := by
    have hc := cut_336 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (549 : ℤ) ≤ x 24 ∧ x 24 ≤ (550 : ℤ) := by omega
  have hcases : x 24 = 549 ∨ x 24 = 550 := by omega
  rcases hcases with h24 | h24
  · exact node_0173 x h h0 h1 h2 h3 h7 h11 h17 h18 h21 h24 h25 h26 h27 h28
  · exact clash h h17 h24 h18 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0175 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h18 : x 18 = 393) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 21 - x 17 ≤ (92 : ℤ) := by
    have hc := cut_074 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 21 ≤ (-455 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (455 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-83 : ℤ) := by
    have hc := cut_407 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (363 : ℤ) ≤ x 17 ∧ x 17 ≤ (372 : ℤ) := by omega
  have hcases : x 17 = 363 ∨ x 17 = 364 ∨ x 17 = 365 ∨ x 17 = 366 ∨ x 17 = 367 ∨ x 17 = 368 ∨ x 17 = 369 ∨ x 17 = 370 ∨ x 17 = 371 ∨ x 17 = 372 := by omega
  rcases hcases with h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17 | h17
  · exact clash h h0 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h17 h11 h21 (by decide) (by decide) (by decide) (by decide)
  · exact node_0174 x h h0 h1 h2 h3 h7 h11 h17 h18 h21 h25 h26 h27 h28

theorem node_0176 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 410) (h21 : x 21 = 455) (h24 : x 24 = 549) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-179 : ℤ) := by
    have hc := cut_949 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 3 - x 0 ≤ (11 : ℤ) := by
    omega
  have e3 : x 10 - x 3 ≤ (182 : ℤ) := by
    have hc := cut_108 x h
    rw [h0, h1, h2, h3, h7, h17, h18, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (190 : ℤ) ≤ x 10 ∧ x 10 ≤ (193 : ℤ) := by omega
  have hcases : x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 := by omega
  rcases hcases with h10 | h10 | h10 | h10
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h11 h10 h19 (by decide) (by decide) (by decide) (by decide)

theorem node_0177 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h9 : x 9 = 169) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 410) (h21 : x 21 = 455) (h22 : x 22 = 481) (h24 : x 24 = 551) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 14 ≤ (-159 : ℤ) := by
    have hc := cut_273 x h
    rw [h0, h1, h2, h3, h7, h9, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (455 : ℤ) := by
    omega
  have e3 : x 14 - x 21 ≤ (-159 : ℤ) := by
    have hc := cut_277 x h
    rw [h0, h1, h2, h3, h7, h9, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (292 : ℤ) ≤ x 14 ∧ x 14 ≤ (296 : ℤ) := by omega
  have hcases : x 14 = 292 ∨ x 14 = 293 ∨ x 14 = 294 ∨ x 14 = 295 ∨ x 14 = 296 := by omega
  rcases hcases with h14 | h14 | h14 | h14 | h14
  · exact clash h h1 h14 h14 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h9 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h14 h14 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h9 h7 h14 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h14 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0178 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 410) (h21 : x 21 = 455) (h22 : x 22 = 481) (h24 : x 24 = 551) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-158 : ℤ) := by
    have hc := cut_249 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (174 : ℤ) := by
    have hc := cut_115 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (169 : ℤ) ≤ x 9 ∧ x 9 ≤ (174 : ℤ) := by omega
  have hcases : x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9
  · exact node_0177 x h h0 h1 h2 h3 h7 h9 h11 h17 h18 h19 h21 h22 h24 h25 h26 h27 h28
  · exact clash h h0 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h17 h9 h19 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_0179 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h9 : x 9 = 169) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 410) (h21 : x 21 = 455) (h22 : x 22 = 482) (h24 : x 24 = 551) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 14 ≤ (-159 : ℤ) := by
    have hc := cut_273 x h
    rw [h0, h1, h2, h3, h7, h9, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (455 : ℤ) := by
    omega
  have e3 : x 14 - x 21 ≤ (-159 : ℤ) := by
    have hc := cut_277 x h
    rw [h0, h1, h2, h3, h7, h9, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (292 : ℤ) ≤ x 14 ∧ x 14 ≤ (296 : ℤ) := by omega
  have hcases : x 14 = 292 ∨ x 14 = 293 ∨ x 14 = 294 ∨ x 14 = 295 ∨ x 14 = 296 := by omega
  rcases hcases with h14 | h14 | h14 | h14 | h14
  · exact clash h h1 h14 h14 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h9 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h14 h14 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h9 h7 h14 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h14 h28 (by decide) (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.Golomb586Case1Direct
