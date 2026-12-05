/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut01
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut02
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut05
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut20
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut22
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut27
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut47
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Tree016

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem node_0204 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 412) (h21 : x 21 = 455) (h22 : x 22 = 482) (h24 : x 24 = 551) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-158 : ℤ) := by
    have hc := cut_449 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (175 : ℤ) := by
    have hc := cut_308 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (169 : ℤ) ≤ x 9 ∧ x 9 ≤ (175 : ℤ) := by omega
  have hcases : x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9 | h9
  · exact clash h h1 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h17 h9 h19 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h9 h9 h11 (by decide) (by decide) (by decide) (by decide)

theorem node_0205 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 412) (h21 : x 21 = 455) (h22 : x 22 = 485) (h24 : x 24 = 551) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 17 - x 10 ≤ (183 : ℤ) := by
    have hc := cut_037 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 17 ≤ (-372 : ℤ) := by
    omega
  have e2 : x 3 - x 0 ≤ (11 : ℤ) := by
    omega
  have e3 : x 10 - x 3 ≤ (183 : ℤ) := by
    have hc := cut_039 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (189 : ℤ) ≤ x 10 ∧ x 10 ≤ (194 : ℤ) := by omega
  have hcases : x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h17 h10 h24 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h10 h17 h11 h18 (by decide) (by decide) (by decide) (by decide)

theorem node_0206 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 412) (h21 : x 21 = 455) (h24 : x 24 = 551) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 18 - x 22 ≤ (-86 : ℤ) := by
    have hc := cut_414 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 18 ≤ (-395 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 22 - x 25 ≤ (-86 : ℤ) := by
    have hc := cut_416 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (481 : ℤ) ≤ x 22 ∧ x 22 ≤ (485 : ℤ) := by omega
  have hcases : x 22 = 481 ∨ x 22 = 482 ∨ x 22 = 483 ∨ x 22 = 484 ∨ x 22 = 485 := by omega
  rcases hcases with h22 | h22 | h22 | h22 | h22
  · exact node_0203 x h h0 h1 h2 h3 h7 h11 h17 h18 h19 h21 h22 h24 h25 h26 h27 h28
  · exact node_0204 x h h0 h1 h2 h3 h7 h11 h17 h18 h19 h21 h22 h24 h25 h26 h27 h28
  · exact clash h h18 h22 h22 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h21 h24 h22 h26 (by decide) (by decide) (by decide) (by decide)
  · exact node_0205 x h h0 h1 h2 h3 h7 h11 h17 h18 h19 h21 h22 h24 h25 h26 h27 h28

theorem node_0207 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 412) (h21 : x 21 = 455) (h22 : x 22 = 481) (h24 : x 24 = 552) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-158 : ℤ) := by
    have hc := cut_449 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (175 : ℤ) := by
    have hc := cut_298 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (169 : ℤ) ≤ x 9 ∧ x 9 ≤ (175 : ℤ) := by omega
  have hcases : x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9 | h9
  · exact clash h h1 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h17 h9 h19 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h9 h9 h11 (by decide) (by decide) (by decide) (by decide)

theorem node_0208 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 412) (h21 : x 21 = 455) (h22 : x 22 = 484) (h24 : x 24 = 552) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 9 ≤ (-158 : ℤ) := by
    have hc := cut_449 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 9 - x 0 ≤ (175 : ℤ) := by
    have hc := cut_298 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (169 : ℤ) ≤ x 9 ∧ x 9 ≤ (175 : ℤ) := by omega
  have hcases : x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9 | h9 | h9
  · exact clash h h1 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h19 h9 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h17 h9 h19 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h9 h9 h11 (by decide) (by decide) (by decide) (by decide)

theorem node_0209 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 412) (h21 : x 21 = 455) (h22 : x 22 = 485) (h24 : x 24 = 552) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 17 - x 10 ≤ (183 : ℤ) := by
    have hc := cut_038 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 17 ≤ (-372 : ℤ) := by
    omega
  have e2 : x 3 - x 0 ≤ (11 : ℤ) := by
    omega
  have e3 : x 10 - x 3 ≤ (183 : ℤ) := by
    have hc := cut_040 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h22, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (189 : ℤ) ≤ x 10 ∧ x 10 ≤ (194 : ℤ) := by omega
  have hcases : x 10 = 189 ∨ x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 ∨ x 10 = 194 := by omega
  rcases hcases with h10 | h10 | h10 | h10 | h10 | h10
  · exact clash h h3 h11 h10 h18 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h17 h10 h24 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h10 h17 h11 h18 (by decide) (by decide) (by decide) (by decide)

theorem node_0210 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 412) (h21 : x 21 = 455) (h24 : x 24 = 552) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 18 - x 22 ≤ (-86 : ℤ) := by
    have hc := cut_339 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 18 ≤ (-395 : ℤ) := by
    omega
  have e2 : x 25 - x 0 ≤ (571 : ℤ) := by
    omega
  have e3 : x 22 - x 25 ≤ (-86 : ℤ) := by
    have hc := cut_341 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (481 : ℤ) ≤ x 22 ∧ x 22 ≤ (485 : ℤ) := by omega
  have hcases : x 22 = 481 ∨ x 22 = 482 ∨ x 22 = 483 ∨ x 22 = 484 ∨ x 22 = 485 := by omega
  rcases hcases with h22 | h22 | h22 | h22 | h22
  · exact node_0207 x h h0 h1 h2 h3 h7 h11 h17 h18 h19 h21 h22 h24 h25 h26 h27 h28
  · exact clash h h19 h22 h22 h24 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h18 h22 h22 h25 (by decide) (by decide) (by decide) (by decide)
  · exact node_0208 x h h0 h1 h2 h3 h7 h11 h17 h18 h19 h21 h22 h24 h25 h26 h27 h28
  · exact node_0209 x h h0 h1 h2 h3 h7 h11 h17 h18 h19 h21 h22 h24 h25 h26 h27 h28

theorem node_0211 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 412) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 17 - x 24 ≤ (-177 : ℤ) := by
    have hc := cut_943 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 17 ≤ (-372 : ℤ) := by
    omega
  have e2 : x 18 - x 0 ≤ (395 : ℤ) := by
    omega
  have e3 : x 24 - x 18 ≤ (157 : ℤ) := by
    have hc := cut_337 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (549 : ℤ) ≤ x 24 ∧ x 24 ≤ (552 : ℤ) := by omega
  have hcases : x 24 = 549 ∨ x 24 = 550 ∨ x 24 = 551 ∨ x 24 = 552 := by omega
  rcases hcases with h24 | h24 | h24 | h24
  · exact node_0202 x h h0 h1 h2 h3 h7 h11 h17 h18 h19 h21 h24 h25 h26 h27 h28
  · exact clash h h11 h18 h17 h24 (by decide) (by decide) (by decide) (by decide)
  · exact node_0206 x h h0 h1 h2 h3 h7 h11 h17 h18 h19 h21 h24 h25 h26 h27 h28
  · exact node_0210 x h h0 h1 h2 h3 h7 h11 h17 h18 h19 h21 h24 h25 h26 h27 h28

theorem node_0212 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 413) (h21 : x 21 = 455) (h24 : x 24 = 549) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 3 - x 10 ≤ (-179 : ℤ) := by
    have hc := cut_948 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 3 ≤ (-11 : ℤ) := by
    omega
  have e2 : x 3 - x 0 ≤ (11 : ℤ) := by
    omega
  have e3 : x 10 - x 3 ≤ (182 : ℤ) := by
    have hc := cut_107 x h
    rw [h0, h1, h2, h3, h7, h17, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (190 : ℤ) ≤ x 10 ∧ x 10 ≤ (193 : ℤ) := by omega
  have hcases : x 10 = 190 ∨ x 10 = 191 ∨ x 10 = 192 ∨ x 10 = 193 := by omega
  rcases hcases with h10 | h10 | h10 | h10
  · exact clash h h0 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h18 h10 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_0213 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 413) (h21 : x 21 = 455) (h24 : x 24 = 551) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 14 ≤ (-159 : ℤ) := by
    have hc := cut_542 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (455 : ℤ) := by
    omega
  have e3 : x 14 - x 21 ≤ (-159 : ℤ) := by
    have hc := cut_547 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (292 : ℤ) ≤ x 14 ∧ x 14 ≤ (296 : ℤ) := by omega
  have hcases : x 14 = 292 ∨ x 14 = 293 ∨ x 14 = 294 ∨ x 14 = 295 ∨ x 14 = 296 := by omega
  rcases hcases with h14 | h14 | h14 | h14 | h14
  · exact clash h h1 h14 h14 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h14 h14 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h14 h14 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h14 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h14 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0214 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 413) (h21 : x 21 = 455) (h24 : x 24 = 552) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 14 ≤ (-159 : ℤ) := by
    have hc := cut_543 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-133 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (455 : ℤ) := by
    omega
  have e3 : x 14 - x 21 ≤ (-159 : ℤ) := by
    have hc := cut_548 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h24, h25, h26, h27, h28] at hc
    omega
  have hrange : (292 : ℤ) ≤ x 14 ∧ x 14 ≤ (296 : ℤ) := by omega
  have hcases : x 14 = 292 ∨ x 14 = 293 ∨ x 14 = 294 ∨ x 14 = 295 ∨ x 14 = 296 := by omega
  rcases hcases with h14 | h14 | h14 | h14 | h14
  · exact clash h h1 h14 h14 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h14 h14 h28 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h14 h14 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h14 h27 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h2 h14 h14 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_0215 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 133) (h11 : x 11 = 217) (h17 : x 17 = 372) (h18 : x 18 = 395) (h19 : x 19 = 413) (h21 : x 21 = 455) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 17 - x 24 ≤ (-177 : ℤ) := by
    have hc := cut_943 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 17 ≤ (-372 : ℤ) := by
    omega
  have e2 : x 18 - x 0 ≤ (395 : ℤ) := by
    omega
  have e3 : x 24 - x 18 ≤ (157 : ℤ) := by
    have hc := cut_337 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h18, h19, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (549 : ℤ) ≤ x 24 ∧ x 24 ≤ (552 : ℤ) := by omega
  have hcases : x 24 = 549 ∨ x 24 = 550 ∨ x 24 = 551 ∨ x 24 = 552 := by omega
  rcases hcases with h24 | h24 | h24 | h24
  · exact node_0212 x h h0 h1 h2 h3 h7 h11 h17 h18 h19 h21 h24 h25 h26 h27 h28
  · exact clash h h11 h18 h17 h24 (by decide) (by decide) (by decide) (by decide)
  · exact node_0213 x h h0 h1 h2 h3 h7 h11 h17 h18 h19 h21 h24 h25 h26 h27 h28
  · exact node_0214 x h h0 h1 h2 h3 h7 h11 h17 h18 h19 h21 h24 h25 h26 h27 h28

end LeapsInBounds.Proofs.Golomb586Case1Direct
