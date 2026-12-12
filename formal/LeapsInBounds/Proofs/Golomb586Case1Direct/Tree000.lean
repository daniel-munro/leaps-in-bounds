/- Verification-only candidate. Local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut19
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut28
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut29
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut32
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut35
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Cut37

public section
namespace LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem node_0000 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 129) (h10 : x 10 = 187) (h11 : x 11 = 213) (h17 : x 17 = 364) (h21 : x 21 = 450) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 11 - x 18 ≤ (-178 : ℤ) := by
    have hc := cut_741 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 11 ≤ (-213 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (450 : ℤ) := by
    omega
  have e3 : x 18 - x 21 ≤ (-59 : ℤ) := by
    have hc := cut_391 x h
    rw [h0, h1, h2, h3, h7, h10, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (391 : ℤ) ≤ x 18 ∧ x 18 ≤ (391 : ℤ) := by omega
  have hcases : x 18 = 391 := by omega
  have h18 := hcases
  exact clash h h2 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0001 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 129) (h10 : x 10 = 187) (h11 : x 11 = 213) (h21 : x 21 = 450) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-177 : ℤ) := by
    have hc := cut_584 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-187 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (450 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-85 : ℤ) := by
    have hc := cut_394 x h
    rw [h0, h1, h2, h3, h7, h11, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (364 : ℤ) ≤ x 17 ∧ x 17 ≤ (365 : ℤ) := by omega
  have hcases : x 17 = 364 ∨ x 17 = 365 := by omega
  rcases hcases with h17 | h17
  · exact node_0000 x h h0 h1 h2 h3 h7 h10 h11 h17 h21 h25 h26 h27 h28
  · exact clash h h2 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0002 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 129) (h10 : x 10 = 187) (h11 : x 11 = 214) (h21 : x 21 = 450) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 11 - x 18 ≤ (-177 : ℤ) := by
    have hc := cut_641 x h
    rw [h0, h1, h2, h3, h7, h10, h11, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 11 ≤ (-214 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (450 : ℤ) := by
    omega
  have e3 : x 18 - x 21 ≤ (-59 : ℤ) := by
    have hc := cut_391 x h
    rw [h0, h1, h2, h3, h7, h10, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (391 : ℤ) ≤ x 18 ∧ x 18 ≤ (391 : ℤ) := by omega
  have hcases : x 18 = 391 := by omega
  have h18 := hcases
  exact clash h h2 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0003 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 129) (h10 : x 10 = 187) (h21 : x 21 = 450) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 11 ≤ (-84 : ℤ) := by
    have hc := cut_392 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-129 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (450 : ℤ) := by
    omega
  have e3 : x 18 - x 21 ≤ (-59 : ℤ) := by
    have hc := cut_391 x h
    rw [h0, h1, h2, h3, h7, h10, h21, h25, h26, h27, h28] at hc
    omega
  have e4 : x 11 - x 18 ≤ (-177 : ℤ) := by
    have hc := cut_641 x h
    rw [h0, h1, h2, h3, h7, h10, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (213 : ℤ) ≤ x 11 ∧ x 11 ≤ (214 : ℤ) := by omega
  have hcases : x 11 = 213 ∨ x 11 = 214 := by omega
  rcases hcases with h11 | h11
  · exact node_0001 x h h0 h1 h2 h3 h7 h10 h11 h21 h25 h26 h27 h28
  · exact node_0002 x h h0 h1 h2 h3 h7 h10 h11 h21 h25 h26 h27 h28

theorem node_0004 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 129) (h10 : x 10 = 188) (h11 : x 11 = 213) (h17 : x 17 = 364) (h21 : x 21 = 450) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 11 - x 18 ≤ (-178 : ℤ) := by
    have hc := cut_741 x h
    rw [h0, h1, h2, h3, h7, h11, h17, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 11 ≤ (-213 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (450 : ℤ) := by
    omega
  have e3 : x 18 - x 21 ≤ (-58 : ℤ) := by
    have hc := cut_390 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (391 : ℤ) ≤ x 18 ∧ x 18 ≤ (392 : ℤ) := by omega
  have hcases : x 18 = 391 ∨ x 18 = 392 := by omega
  rcases hcases with h18 | h18
  · exact clash h h7 h18 h10 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h18 h10 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0005 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 129) (h10 : x 10 = 188) (h17 : x 17 = 364) (h21 : x 21 = 450) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 11 ≤ (-84 : ℤ) := by
    have hc := cut_392 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-129 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (450 : ℤ) := by
    omega
  have e3 : x 18 - x 21 ≤ (-58 : ℤ) := by
    have hc := cut_390 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have e4 : x 11 - x 18 ≤ (-178 : ℤ) := by
    have hc := cut_741 x h
    rw [h0, h1, h2, h3, h7, h17, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (213 : ℤ) ≤ x 11 ∧ x 11 ≤ (214 : ℤ) := by omega
  have hcases : x 11 = 213 ∨ x 11 = 214 := by omega
  rcases hcases with h11 | h11
  · exact node_0004 x h h0 h1 h2 h3 h7 h10 h11 h17 h21 h25 h26 h27 h28
  · exact clash h h2 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0006 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 129) (h10 : x 10 = 188) (h17 : x 17 = 366) (h21 : x 21 = 450) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 11 ≤ (-85 : ℤ) := by
    have hc := cut_394 x h
    rw [h0, h1, h2, h3, h7, h17, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-129 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (450 : ℤ) := by
    omega
  have e3 : x 18 - x 21 ≤ (-58 : ℤ) := by
    have hc := cut_390 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have e4 : x 11 - x 18 ≤ (-176 : ℤ) := by
    have hc := cut_593 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (214 : ℤ) ≤ x 11 ∧ x 11 ≤ (216 : ℤ) := by omega
  have hcases : x 11 = 214 ∨ x 11 = 215 ∨ x 11 = 216 := by omega
  rcases hcases with h11 | h11 | h11
  · exact clash h h0 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0007 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 129) (h10 : x 10 = 188) (h21 : x 21 = 450) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-176 : ℤ) := by
    have hc := cut_569 x h
    rw [h0, h1, h2, h3, h7, h10, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-188 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (450 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_393 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (364 : ℤ) ≤ x 17 ∧ x 17 ≤ (366 : ℤ) := by omega
  have hcases : x 17 = 364 ∨ x 17 = 365 ∨ x 17 = 366 := by omega
  rcases hcases with h17 | h17 | h17
  · exact node_0005 x h h0 h1 h2 h3 h7 h10 h17 h21 h25 h26 h27 h28
  · exact clash h h3 h10 h10 h17 (by decide) (by decide) (by decide) (by decide)
  · exact node_0006 x h h0 h1 h2 h3 h7 h10 h17 h21 h25 h26 h27 h28

theorem node_0008 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 129) (h10 : x 10 = 189) (h17 : x 17 = 365) (h21 : x 21 = 450) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 11 ≤ (-84 : ℤ) := by
    have hc := cut_392 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-129 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (450 : ℤ) := by
    omega
  have e3 : x 18 - x 21 ≤ (-58 : ℤ) := by
    have hc := cut_390 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have e4 : x 11 - x 18 ≤ (-177 : ℤ) := by
    have hc := cut_706 x h
    rw [h0, h1, h2, h3, h7, h10, h17, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (213 : ℤ) ≤ x 11 ∧ x 11 ≤ (215 : ℤ) := by omega
  have hcases : x 11 = 213 ∨ x 11 = 214 ∨ x 11 = 215 := by omega
  rcases hcases with h11 | h11 | h11
  · exact clash h h2 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h7 h17 h11 h21 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h0 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_0009 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 129) (h10 : x 10 = 189) (h17 : x 17 = 366) (h21 : x 21 = 450) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 11 ≤ (-85 : ℤ) := by
    have hc := cut_394 x h
    rw [h0, h1, h2, h3, h7, h17, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-129 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (450 : ℤ) := by
    omega
  have e3 : x 18 - x 21 ≤ (-58 : ℤ) := by
    have hc := cut_390 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have e4 : x 11 - x 18 ≤ (-176 : ℤ) := by
    have hc := cut_593 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (214 : ℤ) ≤ x 11 ∧ x 11 ≤ (216 : ℤ) := by omega
  have hcases : x 11 = 214 ∨ x 11 = 215 ∨ x 11 = 216 := by omega
  rcases hcases with h11 | h11 | h11
  · exact clash h h0 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_0010 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 129) (h10 : x 10 = 189) (h21 : x 21 = 450) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 10 - x 17 ≤ (-176 : ℤ) := by
    have hc := cut_569 x h
    rw [h0, h1, h2, h3, h7, h10, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 10 ≤ (-189 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (450 : ℤ) := by
    omega
  have e3 : x 17 - x 21 ≤ (-84 : ℤ) := by
    have hc := cut_393 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (365 : ℤ) ≤ x 17 ∧ x 17 ≤ (366 : ℤ) := by omega
  have hcases : x 17 = 365 ∨ x 17 = 366 := by omega
  rcases hcases with h17 | h17
  · exact node_0008 x h h0 h1 h2 h3 h7 h10 h17 h21 h25 h26 h27 h28
  · exact node_0009 x h h0 h1 h2 h3 h7 h10 h17 h21 h25 h26 h27 h28

theorem node_0011 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 7) (h3 : x 3 = 11) (h7 : x 7 = 129) (h10 : x 10 = 190) (h17 : x 17 = 366) (h21 : x 21 = 450) (h25 : x 25 = 571) (h26 : x 26 = 580) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have e0 : x 7 - x 11 ≤ (-85 : ℤ) := by
    have hc := cut_394 x h
    rw [h0, h1, h2, h3, h7, h17, h21, h25, h26, h27, h28] at hc
    omega
  have e1 : x 0 - x 7 ≤ (-129 : ℤ) := by
    omega
  have e2 : x 21 - x 0 ≤ (450 : ℤ) := by
    omega
  have e3 : x 18 - x 21 ≤ (-58 : ℤ) := by
    have hc := cut_390 x h
    rw [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc
    omega
  have e4 : x 11 - x 18 ≤ (-177 : ℤ) := by
    have hc := cut_706 x h
    rw [h0, h1, h2, h3, h7, h10, h17, h21, h25, h26, h27, h28] at hc
    omega
  have hrange : (214 : ℤ) ≤ x 11 ∧ x 11 ≤ (215 : ℤ) := by omega
  have hcases : x 11 = 214 ∨ x 11 = 215 := by omega
  rcases hcases with h11 | h11
  · exact clash h h0 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)
  · exact clash h h1 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.Golomb586Case1Direct
