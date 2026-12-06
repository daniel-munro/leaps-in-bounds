/- Verification-only candidate. Exact integer certificate replayed; Lean compilation required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case3Direct.Cuts03
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case3Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem node_006 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 128) (h9 : x 9 = 171) (h19 : x 19 = 410) (h21 : x 21 = 452) (h11 : x 11 = 212) (h17 : x 17 = 365) : False := by
  exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_007 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 128) (h9 : x 9 = 171) (h19 : x 19 = 410) (h21 : x 21 = 452) (h11 : x 11 = 212) (h17 : x 17 = 366) : False := by
  exact clash h h0 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_008 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 128) (h9 : x 9 = 171) (h19 : x 19 = 410) (h21 : x 21 = 452) (h11 : x 11 = 212) (h17 : x 17 = 367) : False := by
  exact clash h h7 h17 h9 h19 (by decide) (by decide) (by decide) (by decide)

theorem node_005 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 128) (h9 : x 9 = 171) (h19 : x 19 = 410) (h21 : x 21 = 452) (h11 : x 11 = 212) : False := by
  have blo : (365 : ℤ) ≤ x 17 := by
    have hc := cut3_10 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h9, h19, h21, h11] at hc
    omega
  have bhi : x 17 ≤ (367 : ℤ) := by
    have hc := cut3_11 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h9, h19, h21, h11] at hc
    omega
  have hcases : x 17 = 365 ∨ x 17 = 366 ∨ x 17 = 367 := by omega
  rcases hcases with h17 | h17 | h17
  · exact node_006 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h9 h19 h21 h11 h17
  · exact node_007 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h9 h19 h21 h11 h17
  · exact node_008 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h9 h19 h21 h11 h17

theorem node_009 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 128) (h9 : x 9 = 171) (h19 : x 19 = 410) (h21 : x 21 = 452) (h11 : x 11 = 213) : False := by
  exact clash h h9 h19 h11 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_010 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 128) (h9 : x 9 = 171) (h19 : x 19 = 410) (h21 : x 21 = 452) (h11 : x 11 = 214) : False := by
  exact clash h h7 h9 h9 h11 (by decide) (by decide) (by decide) (by decide)

theorem node_004 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 128) (h9 : x 9 = 171) (h19 : x 19 = 410) (h21 : x 21 = 452) : False := by
  have blo : (212 : ℤ) ≤ x 11 := by
    have hc := cut3_8 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h9, h19, h21] at hc
    omega
  have bhi : x 11 ≤ (214 : ℤ) := by
    have hc := cut3_9 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h9, h19, h21] at hc
    omega
  have hcases : x 11 = 212 ∨ x 11 = 213 ∨ x 11 = 214 := by omega
  rcases hcases with h11 | h11 | h11
  · exact node_005 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h9 h19 h21 h11
  · exact node_009 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h9 h19 h21 h11
  · exact node_010 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h9 h19 h21 h11

theorem node_003 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 128) (h9 : x 9 = 171) (h19 : x 19 = 410) : False := by
  have blo : (452 : ℤ) ≤ x 21 := by
    have hc := cut3_6 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h9, h19] at hc
    omega
  have bhi : x 21 ≤ (452 : ℤ) := by
    have hc := cut3_7 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h9, h19] at hc
    omega
  have h21 : x 21 = 452 := by omega
  exact node_004 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h9 h19 h21

theorem node_002 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 128) (h9 : x 9 = 171) : False := by
  have blo : (410 : ℤ) ≤ x 19 := by
    have hc := cut3_4 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h9] at hc
    omega
  have bhi : x 19 ≤ (410 : ℤ) := by
    have hc := cut3_5 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h9] at hc
    omega
  have h19 : x 19 = 410 := by omega
  exact node_003 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h9 h19

theorem node_001 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 128) : False := by
  have blo : (171 : ℤ) ≤ x 9 := by
    have hc := cut3_2 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc
    omega
  have bhi : x 9 ≤ (171 : ℤ) := by
    have hc := cut3_3 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc
    omega
  have h9 : x 9 = 171 := by omega
  exact node_002 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h9

theorem node_016 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 172) (h19 : x 19 = 409) (h11 : x 11 = 213) (h17 : x 17 = 365) : False := by
  exact clash h h0 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_017 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 172) (h19 : x 19 = 409) (h11 : x 11 = 213) (h17 : x 17 = 366) : False := by
  exact clash h h7 h17 h9 h19 (by decide) (by decide) (by decide) (by decide)

theorem node_015 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 172) (h19 : x 19 = 409) (h11 : x 11 = 213) : False := by
  have blo : (365 : ℤ) ≤ x 17 := by
    have hc := cut3_20 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9, h19, h11] at hc
    omega
  have bhi : x 17 ≤ (366 : ℤ) := by
    have hc := cut3_21 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9, h19, h11] at hc
    omega
  have hcases : x 17 = 365 ∨ x 17 = 366 := by omega
  rcases hcases with h17 | h17
  · exact node_016 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17
  · exact node_017 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17

theorem node_018 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 172) (h19 : x 19 = 409) (h11 : x 11 = 214) : False := by
  exact clash h h9 h19 h11 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_019 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 172) (h19 : x 19 = 409) (h11 : x 11 = 215) : False := by
  exact clash h h7 h9 h9 h11 (by decide) (by decide) (by decide) (by decide)

theorem node_014 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 172) (h19 : x 19 = 409) : False := by
  have blo : (213 : ℤ) ≤ x 11 := by
    have hc := cut3_18 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9, h19] at hc
    omega
  have bhi : x 11 ≤ (215 : ℤ) := by
    have hc := cut3_19 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9, h19] at hc
    omega
  have hcases : x 11 = 213 ∨ x 11 = 214 ∨ x 11 = 215 := by omega
  rcases hcases with h11 | h11 | h11
  · exact node_015 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11
  · exact node_018 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11
  · exact node_019 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11

theorem node_020 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 172) (h19 : x 19 = 410) : False := by
  exact clash h h2 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_013 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 172) : False := by
  have blo : (409 : ℤ) ≤ x 19 := by
    have hc := cut3_16 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have bhi : x 19 ≤ (410 : ℤ) := by
    have hc := cut3_17 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have hcases : x 19 = 409 ∨ x 19 = 410 := by omega
  rcases hcases with h19 | h19
  · exact node_014 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_020 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_022 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 173) (h19 : x 19 = 410) : False := by
  exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_023 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 173) (h19 : x 19 = 411) : False := by
  exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_021 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 173) : False := by
  have blo : (410 : ℤ) ≤ x 19 := by
    have hc := cut3_22 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have bhi : x 19 ≤ (411 : ℤ) := by
    have hc := cut3_17 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have hcases : x 19 = 410 ∨ x 19 = 411 := by omega
  rcases hcases with h19 | h19
  · exact node_022 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_023 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_025 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 174) (h19 : x 19 = 411) : False := by
  exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_026 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 174) (h19 : x 19 = 412) : False := by
  exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_024 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 174) : False := by
  have blo : (411 : ℤ) ≤ x 19 := by
    have hc := cut3_23 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have bhi : x 19 ≤ (412 : ℤ) := by
    have hc := cut3_17 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have hcases : x 19 = 411 ∨ x 19 = 412 := by omega
  rcases hcases with h19 | h19
  · exact node_025 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_026 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_027 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) (h9 : x 9 = 175) : False := by
  have blo : (414 : ℤ) ≤ x 19 := by
    have hc := cut3_23 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have bhi : x 19 ≤ (413 : ℤ) := by
    have hc := cut3_24 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  omega

theorem node_012 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 451) : False := by
  have blo : (172 : ℤ) ≤ x 9 := by
    have hc := cut3_14 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21] at hc
    omega
  have bhi : x 9 ≤ (175 : ℤ) := by
    have hc := cut3_15 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21] at hc
    omega
  have hcases : x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 := by omega
  rcases hcases with h9 | h9 | h9 | h9
  · exact node_013 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9
  · exact node_021 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9
  · exact node_024 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9
  · exact node_027 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9

theorem node_033 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 409) (h11 : x 11 = 212) (h17 : x 17 = 364) (h18 : x 18 = 388) : False := by
  exact clash h h11 h19 h18 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_036 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 409) (h11 : x 11 = 212) (h17 : x 17 = 364) (h18 : x 18 = 389) (h10 : x 10 = 185) (h14 : x 14 = 287) : False := by
  exact clash h h10 h14 h14 h18 (by decide) (by decide) (by decide) (by decide)

theorem node_037 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 409) (h11 : x 11 = 212) (h17 : x 17 = 364) (h18 : x 18 = 389) (h10 : x 10 = 185) (h14 : x 14 = 288) : False := by
  exact clash h h11 h14 h14 h17 (by decide) (by decide) (by decide) (by decide)

theorem node_038 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 409) (h11 : x 11 = 212) (h17 : x 17 = 364) (h18 : x 18 = 389) (h10 : x 10 = 185) (h14 : x 14 = 289) : False := by
  exact clash h h0 h14 h14 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_039 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 409) (h11 : x 11 = 212) (h17 : x 17 = 364) (h18 : x 18 = 389) (h10 : x 10 = 185) (h14 : x 14 = 290) : False := by
  exact clash h h3 h9 h7 h14 (by decide) (by decide) (by decide) (by decide)

theorem node_040 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 409) (h11 : x 11 = 212) (h17 : x 17 = 364) (h18 : x 18 = 389) (h10 : x 10 = 185) (h14 : x 14 = 291) : False := by
  exact clash h h3 h14 h9 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_041 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 409) (h11 : x 11 = 212) (h17 : x 17 = 364) (h18 : x 18 = 389) (h10 : x 10 = 185) (h14 : x 14 = 292) : False := by
  exact clash h h1 h14 h14 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_042 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 409) (h11 : x 11 = 212) (h17 : x 17 = 364) (h18 : x 18 = 389) (h10 : x 10 = 185) (h14 : x 14 = 293) : False := by
  exact clash h h1 h14 h14 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_035 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 409) (h11 : x 11 = 212) (h17 : x 17 = 364) (h18 : x 18 = 389) (h10 : x 10 = 185) : False := by
  have blo : (287 : ℤ) ≤ x 14 := by
    have hc := cut3_33 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9, h19, h11, h10] at hc
    omega
  have bhi : x 14 ≤ (293 : ℤ) := by
    have hc := cut3_34 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9, h19, h11, h10] at hc
    omega
  have hcases : x 14 = 287 ∨ x 14 = 288 ∨ x 14 = 289 ∨ x 14 = 290 ∨ x 14 = 291 ∨ x 14 = 292 ∨ x 14 = 293 := by omega
  rcases hcases with h14 | h14 | h14 | h14 | h14 | h14 | h14
  · exact node_036 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17 h18 h10 h14
  · exact node_037 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17 h18 h10 h14
  · exact node_038 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17 h18 h10 h14
  · exact node_039 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17 h18 h10 h14
  · exact node_040 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17 h18 h10 h14
  · exact node_041 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17 h18 h10 h14
  · exact node_042 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17 h18 h10 h14

theorem node_043 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 409) (h11 : x 11 = 212) (h17 : x 17 = 364) (h18 : x 18 = 389) (h10 : x 10 = 186) : False := by
  exact clash h h3 h19 h10 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_044 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 409) (h11 : x 11 = 212) (h17 : x 17 = 364) (h18 : x 18 = 389) (h10 : x 10 = 187) : False := by
  exact clash h h3 h10 h10 h17 (by decide) (by decide) (by decide) (by decide)

theorem node_045 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 409) (h11 : x 11 = 212) (h17 : x 17 = 364) (h18 : x 18 = 389) (h10 : x 10 = 188) : False := by
  exact clash h h3 h18 h10 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_034 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 409) (h11 : x 11 = 212) (h17 : x 17 = 364) (h18 : x 18 = 389) : False := by
  have blo : (185 : ℤ) ≤ x 10 := by
    have hc := cut3_31 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9, h19, h11] at hc
    omega
  have bhi : x 10 ≤ (188 : ℤ) := by
    have hc := cut3_32 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9, h19, h11, h18] at hc
    omega
  have hcases : x 10 = 185 ∨ x 10 = 186 ∨ x 10 = 187 ∨ x 10 = 188 := by omega
  rcases hcases with h10 | h10 | h10 | h10
  · exact node_035 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17 h18 h10
  · exact node_043 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17 h18 h10
  · exact node_044 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17 h18 h10
  · exact node_045 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17 h18 h10

theorem node_046 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 409) (h11 : x 11 = 212) (h17 : x 17 = 364) (h18 : x 18 = 390) : False := by
  exact clash h h9 h18 h17 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_047 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 409) (h11 : x 11 = 212) (h17 : x 17 = 364) (h18 : x 18 = 391) : False := by
  exact clash h h18 h25 h19 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_032 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 409) (h11 : x 11 = 212) (h17 : x 17 = 364) : False := by
  have blo : (388 : ℤ) ≤ x 18 := by
    have hc := cut3_29 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9, h19, h11, h17] at hc
    omega
  have bhi : x 18 ≤ (391 : ℤ) := by
    have hc := cut3_30 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9, h19, h11, h17] at hc
    omega
  have hcases : x 18 = 388 ∨ x 18 = 389 ∨ x 18 = 390 ∨ x 18 = 391 := by omega
  rcases hcases with h18 | h18 | h18 | h18
  · exact node_033 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17 h18
  · exact node_034 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17 h18
  · exact node_046 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17 h18
  · exact node_047 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17 h18

theorem node_048 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 409) (h11 : x 11 = 212) (h17 : x 17 = 365) : False := by
  exact clash h h3 h17 h11 h25 (by decide) (by decide) (by decide) (by decide)

theorem node_049 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 409) (h11 : x 11 = 212) (h17 : x 17 = 366) : False := by
  exact clash h h0 h17 h11 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_050 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 409) (h11 : x 11 = 212) (h17 : x 17 = 367) : False := by
  exact clash h h7 h17 h9 h19 (by decide) (by decide) (by decide) (by decide)

theorem node_031 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 409) (h11 : x 11 = 212) : False := by
  have blo : (364 : ℤ) ≤ x 17 := by
    have hc := cut3_27 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9, h19, h11] at hc
    omega
  have bhi : x 17 ≤ (367 : ℤ) := by
    have hc := cut3_28 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9, h19, h11] at hc
    omega
  have hcases : x 17 = 364 ∨ x 17 = 365 ∨ x 17 = 366 ∨ x 17 = 367 := by omega
  rcases hcases with h17 | h17 | h17 | h17
  · exact node_032 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17
  · exact node_048 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17
  · exact node_049 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17
  · exact node_050 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17

theorem node_051 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 409) (h11 : x 11 = 213) : False := by
  exact clash h h7 h9 h9 h11 (by decide) (by decide) (by decide) (by decide)

theorem node_052 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 409) (h11 : x 11 = 214) : False := by
  exact clash h h9 h19 h11 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_054 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 409) (h11 : x 11 = 215) (h17 : x 17 = 367) : False := by
  exact clash h h7 h17 h9 h19 (by decide) (by decide) (by decide) (by decide)

theorem node_055 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 409) (h11 : x 11 = 215) (h17 : x 17 = 368) : False := by
  exact clash h h0 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_056 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 409) (h11 : x 11 = 215) (h17 : x 17 = 369) : False := by
  exact clash h h1 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_053 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 409) (h11 : x 11 = 215) : False := by
  have blo : (367 : ℤ) ≤ x 17 := by
    have hc := cut3_35 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9, h19, h11] at hc
    omega
  have bhi : x 17 ≤ (369 : ℤ) := by
    have hc := cut3_36 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9, h19] at hc
    omega
  have hcases : x 17 = 367 ∨ x 17 = 368 ∨ x 17 = 369 := by omega
  rcases hcases with h17 | h17 | h17
  · exact node_054 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17
  · exact node_055 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17
  · exact node_056 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17

theorem node_030 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 409) : False := by
  have blo : (212 : ℤ) ≤ x 11 := by
    have hc := cut3_25 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9, h19] at hc
    omega
  have bhi : x 11 ≤ (215 : ℤ) := by
    have hc := cut3_26 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9, h19] at hc
    omega
  have hcases : x 11 = 212 ∨ x 11 = 213 ∨ x 11 = 214 ∨ x 11 = 215 := by omega
  rcases hcases with h11 | h11 | h11 | h11
  · exact node_031 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11
  · exact node_051 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11
  · exact node_052 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11
  · exact node_053 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11

theorem node_057 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) (h19 : x 19 = 410) : False := by
  exact clash h h7 h19 h9 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_029 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 171) : False := by
  have blo : (409 : ℤ) ≤ x 19 := by
    have hc := cut3_16 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have bhi : x 19 ≤ (410 : ℤ) := by
    have hc := cut3_17 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have hcases : x 19 = 409 ∨ x 19 = 410 := by omega
  rcases hcases with h19 | h19
  · exact node_030 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_057 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_059 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 172) (h19 : x 19 = 409) : False := by
  exact clash h h7 h19 h9 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_060 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 172) (h19 : x 19 = 410) : False := by
  exact clash h h2 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_061 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 172) (h19 : x 19 = 411) : False := by
  exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_058 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 172) : False := by
  have blo : (409 : ℤ) ≤ x 19 := by
    have hc := cut3_16 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have bhi : x 19 ≤ (411 : ℤ) := by
    have hc := cut3_17 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have hcases : x 19 = 409 ∨ x 19 = 410 ∨ x 19 = 411 := by omega
  rcases hcases with h19 | h19 | h19
  · exact node_059 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_060 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_061 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_063 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 173) (h19 : x 19 = 410) : False := by
  exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_064 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 173) (h19 : x 19 = 411) : False := by
  exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_065 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 173) (h19 : x 19 = 412) : False := by
  exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_062 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 173) : False := by
  have blo : (410 : ℤ) ≤ x 19 := by
    have hc := cut3_37 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have bhi : x 19 ≤ (412 : ℤ) := by
    have hc := cut3_17 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have hcases : x 19 = 410 ∨ x 19 = 411 ∨ x 19 = 412 := by omega
  rcases hcases with h19 | h19 | h19
  · exact node_063 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_064 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_065 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_067 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 174) (h19 : x 19 = 411) : False := by
  exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_068 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 174) (h19 : x 19 = 412) : False := by
  exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_069 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 174) (h19 : x 19 = 413) : False := by
  exact clash h h2 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_066 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 174) : False := by
  have blo : (411 : ℤ) ≤ x 19 := by
    have hc := cut3_22 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have bhi : x 19 ≤ (413 : ℤ) := by
    have hc := cut3_17 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have hcases : x 19 = 411 ∨ x 19 = 412 ∨ x 19 = 413 := by omega
  rcases hcases with h19 | h19 | h19
  · exact node_067 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_068 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_069 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_071 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 175) (h19 : x 19 = 413) : False := by
  exact clash h h3 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_072 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 175) (h19 : x 19 = 414) : False := by
  exact clash h h2 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_070 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) (h9 : x 9 = 175) : False := by
  have blo : (413 : ℤ) ≤ x 19 := by
    have hc := cut3_38 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have bhi : x 19 ≤ (414 : ℤ) := by
    have hc := cut3_39 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have hcases : x 19 = 413 ∨ x 19 = 414 := by omega
  rcases hcases with h19 | h19
  · exact node_071 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_072 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_028 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 452) : False := by
  have blo : (171 : ℤ) ≤ x 9 := by
    have hc := cut3_14 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21] at hc
    omega
  have bhi : x 9 ≤ (175 : ℤ) := by
    have hc := cut3_15 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21] at hc
    omega
  have hcases : x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9
  · exact node_029 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9
  · exact node_058 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9
  · exact node_062 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9
  · exact node_066 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9
  · exact node_070 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9

theorem node_073 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) (h21 : x 21 = 453) : False := by
  exact clash h h2 h21 h7 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_011 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 129) : False := by
  have blo : (451 : ℤ) ≤ x 21 := by
    have hc := cut3_12 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc
    omega
  have bhi : x 21 ≤ (453 : ℤ) := by
    have hc := cut3_13 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc
    omega
  have hcases : x 21 = 451 ∨ x 21 = 452 ∨ x 21 = 453 := by omega
  rcases hcases with h21 | h21 | h21
  · exact node_012 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_028 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_073 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21

theorem node_077 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 450) (h9 : x 9 = 173) (h19 : x 19 = 409) : False := by
  exact clash h h2 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_076 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 450) (h9 : x 9 = 173) : False := by
  have blo : (409 : ℤ) ≤ x 19 := by
    have hc := cut3_44 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have bhi : x 19 ≤ (409 : ℤ) := by
    have hc := cut3_45 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have h19 : x 19 = 409 := by omega
  exact node_077 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_079 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 450) (h9 : x 9 = 174) (h19 : x 19 = 409) : False := by
  exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_080 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 450) (h9 : x 9 = 174) (h19 : x 19 = 410) : False := by
  exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_078 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 450) (h9 : x 9 = 174) : False := by
  have blo : (409 : ℤ) ≤ x 19 := by
    have hc := cut3_46 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have bhi : x 19 ≤ (410 : ℤ) := by
    have hc := cut3_47 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have hcases : x 19 = 409 ∨ x 19 = 410 := by omega
  rcases hcases with h19 | h19
  · exact node_079 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_080 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_082 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 450) (h9 : x 9 = 175) (h19 : x 19 = 411) : False := by
  exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_081 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 450) (h9 : x 9 = 175) : False := by
  have blo : (411 : ℤ) ≤ x 19 := by
    have hc := cut3_48 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have bhi : x 19 ≤ (411 : ℤ) := by
    have hc := cut3_49 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have h19 : x 19 = 411 := by omega
  exact node_082 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_075 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 450) : False := by
  have blo : (173 : ℤ) ≤ x 9 := by
    have hc := cut3_42 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21] at hc
    omega
  have bhi : x 9 ≤ (175 : ℤ) := by
    have hc := cut3_43 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21] at hc
    omega
  have hcases : x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 := by omega
  rcases hcases with h9 | h9 | h9
  · exact node_076 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9
  · exact node_078 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9
  · exact node_081 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9

theorem node_086 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 451) (h9 : x 9 = 172) (h19 : x 19 = 408) (h11 : x 11 = 214) : False := by
  exact clash h h7 h9 h9 h11 (by decide) (by decide) (by decide) (by decide)

theorem node_087 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 451) (h9 : x 9 = 172) (h19 : x 19 = 408) (h11 : x 11 = 215) : False := by
  exact clash h h9 h19 h11 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_089 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 451) (h9 : x 9 = 172) (h19 : x 19 = 408) (h11 : x 11 = 216) (h17 : x 17 = 366) : False := by
  exact clash h h7 h17 h9 h19 (by decide) (by decide) (by decide) (by decide)

theorem node_090 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 451) (h9 : x 9 = 172) (h19 : x 19 = 408) (h11 : x 11 = 216) (h17 : x 17 = 367) : False := by
  exact clash h h0 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_088 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 451) (h9 : x 9 = 172) (h19 : x 19 = 408) (h11 : x 11 = 216) : False := by
  have blo : (366 : ℤ) ≤ x 17 := by
    have hc := cut3_56 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9, h19, h11] at hc
    omega
  have bhi : x 17 ≤ (367 : ℤ) := by
    have hc := cut3_57 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9, h19] at hc
    omega
  have hcases : x 17 = 366 ∨ x 17 = 367 := by omega
  rcases hcases with h17 | h17
  · exact node_089 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17
  · exact node_090 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17

theorem node_092 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 451) (h9 : x 9 = 172) (h19 : x 19 = 408) (h11 : x 11 = 217) (h17 : x 17 = 367) : False := by
  exact clash h h1 h17 h11 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_091 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 451) (h9 : x 9 = 172) (h19 : x 19 = 408) (h11 : x 11 = 217) : False := by
  have blo : (367 : ℤ) ≤ x 17 := by
    have hc := cut3_56 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9, h19, h11] at hc
    omega
  have bhi : x 17 ≤ (367 : ℤ) := by
    have hc := cut3_57 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9, h19] at hc
    omega
  have h17 : x 17 = 367 := by omega
  exact node_092 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11 h17

theorem node_085 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 451) (h9 : x 9 = 172) (h19 : x 19 = 408) : False := by
  have blo : (214 : ℤ) ≤ x 11 := by
    have hc := cut3_54 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9, h19] at hc
    omega
  have bhi : x 11 ≤ (217 : ℤ) := by
    have hc := cut3_55 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9, h19] at hc
    omega
  have hcases : x 11 = 214 ∨ x 11 = 215 ∨ x 11 = 216 ∨ x 11 = 217 := by omega
  rcases hcases with h11 | h11 | h11 | h11
  · exact node_086 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11
  · exact node_087 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11
  · exact node_088 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11
  · exact node_091 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19 h11

theorem node_093 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 451) (h9 : x 9 = 172) (h19 : x 19 = 409) : False := by
  exact clash h h7 h19 h9 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_084 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 451) (h9 : x 9 = 172) : False := by
  have blo : (408 : ℤ) ≤ x 19 := by
    have hc := cut3_52 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have bhi : x 19 ≤ (409 : ℤ) := by
    have hc := cut3_53 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have hcases : x 19 = 408 ∨ x 19 = 409 := by omega
  rcases hcases with h19 | h19
  · exact node_085 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_093 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_095 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 451) (h9 : x 9 = 173) (h19 : x 19 = 408) : False := by
  exact clash h h7 h19 h9 h21 (by decide) (by decide) (by decide) (by decide)

theorem node_096 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 451) (h9 : x 9 = 173) (h19 : x 19 = 409) : False := by
  exact clash h h2 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_097 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 451) (h9 : x 9 = 173) (h19 : x 19 = 410) : False := by
  exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_094 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 451) (h9 : x 9 = 173) : False := by
  have blo : (408 : ℤ) ≤ x 19 := by
    have hc := cut3_58 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have bhi : x 19 ≤ (410 : ℤ) := by
    have hc := cut3_59 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have hcases : x 19 = 408 ∨ x 19 = 409 ∨ x 19 = 410 := by omega
  rcases hcases with h19 | h19 | h19
  · exact node_095 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_096 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_097 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_099 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 451) (h9 : x 9 = 174) (h19 : x 19 = 409) : False := by
  exact clash h h0 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_100 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 451) (h9 : x 9 = 174) (h19 : x 19 = 410) : False := by
  exact clash h h1 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_101 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 451) (h9 : x 9 = 174) (h19 : x 19 = 411) : False := by
  exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_098 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 451) (h9 : x 9 = 174) : False := by
  have blo : (409 : ℤ) ≤ x 19 := by
    have hc := cut3_58 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have bhi : x 19 ≤ (411 : ℤ) := by
    have hc := cut3_59 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have hcases : x 19 = 409 ∨ x 19 = 410 ∨ x 19 = 411 := by omega
  rcases hcases with h19 | h19 | h19
  · exact node_099 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_100 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_101 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_103 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 451) (h9 : x 9 = 175) (h19 : x 19 = 410) : False := by
  exact clash h h0 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_104 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 451) (h9 : x 9 = 175) (h19 : x 19 = 411) : False := by
  exact clash h h1 h19 h9 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_105 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 451) (h9 : x 9 = 175) (h19 : x 19 = 412) : False := by
  exact clash h h2 h19 h9 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_102 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 451) (h9 : x 9 = 175) : False := by
  have blo : (410 : ℤ) ≤ x 19 := by
    have hc := cut3_60 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have bhi : x 19 ≤ (412 : ℤ) := by
    have hc := cut3_61 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have hcases : x 19 = 410 ∨ x 19 = 411 ∨ x 19 = 412 := by omega
  rcases hcases with h19 | h19 | h19
  · exact node_103 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_104 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19
  · exact node_105 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_107 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 451) (h9 : x 9 = 176) (h19 : x 19 = 412) : False := by
  exact clash h h3 h19 h9 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_106 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 451) (h9 : x 9 = 176) : False := by
  have blo : (412 : ℤ) ≤ x 19 := by
    have hc := cut3_62 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have bhi : x 19 ≤ (412 : ℤ) := by
    have hc := cut3_63 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21, h9] at hc
    omega
  have h19 : x 19 = 412 := by omega
  exact node_107 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9 h19

theorem node_083 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 451) : False := by
  have blo : (172 : ℤ) ≤ x 9 := by
    have hc := cut3_50 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21] at hc
    omega
  have bhi : x 9 ≤ (176 : ℤ) := by
    have hc := cut3_51 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7, h21] at hc
    omega
  have hcases : x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 ∨ x 9 = 176 := by omega
  rcases hcases with h9 | h9 | h9 | h9 | h9
  · exact node_084 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9
  · exact node_094 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9
  · exact node_098 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9
  · exact node_102 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9
  · exact node_106 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21 h9

theorem node_108 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 452) : False := by
  exact clash h h2 h21 h7 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_109 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 453) : False := by
  exact clash h h0 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_110 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) (h21 : x 21 = 454) : False := by
  exact clash h h1 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_074 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 130) : False := by
  have blo : (450 : ℤ) ≤ x 21 := by
    have hc := cut3_40 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc
    omega
  have bhi : x 21 ≤ (454 : ℤ) := by
    have hc := cut3_41 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc
    omega
  have hcases : x 21 = 450 ∨ x 21 = 451 ∨ x 21 = 452 ∨ x 21 = 453 ∨ x 21 = 454 := by omega
  rcases hcases with h21 | h21 | h21 | h21 | h21
  · exact node_075 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_083 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_108 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_109 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_110 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21

theorem node_112 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 131) (h21 : x 21 = 451) : False := by
  exact clash h h2 h21 h7 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_113 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 131) (h21 : x 21 = 452) : False := by
  exact clash h h0 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_114 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 131) (h21 : x 21 = 453) : False := by
  exact clash h h1 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_115 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 131) (h21 : x 21 = 454) : False := by
  exact clash h h0 h21 h7 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_116 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 131) (h21 : x 21 = 455) : False := by
  exact clash h h1 h21 h7 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_111 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 131) : False := by
  have blo : (451 : ℤ) ≤ x 21 := by
    have hc := cut3_64 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc
    omega
  have bhi : x 21 ≤ (455 : ℤ) := by
    have hc := cut3_65 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc
    omega
  have hcases : x 21 = 451 ∨ x 21 = 452 ∨ x 21 = 453 ∨ x 21 = 454 ∨ x 21 = 455 := by omega
  rcases hcases with h21 | h21 | h21 | h21 | h21
  · exact node_112 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_113 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_114 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_115 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_116 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21

theorem node_118 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 452) : False := by
  exact clash h h1 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_119 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 453) : False := by
  exact clash h h0 h21 h7 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_120 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 454) : False := by
  exact clash h h1 h21 h7 h28 (by decide) (by decide) (by decide) (by decide)

theorem node_121 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 455) : False := by
  exact clash h h2 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)

theorem node_122 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) (h21 : x 21 = 456) : False := by
  exact clash h h3 h21 h7 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_117 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 132) : False := by
  have blo : (452 : ℤ) ≤ x 21 := by
    have hc := cut3_66 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc
    omega
  have bhi : x 21 ≤ (456 : ℤ) := by
    have hc := cut3_67 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc
    omega
  have hcases : x 21 = 452 ∨ x 21 = 453 ∨ x 21 = 454 ∨ x 21 = 455 ∨ x 21 = 456 := by omega
  rcases hcases with h21 | h21 | h21 | h21 | h21
  · exact node_118 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_119 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_120 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_121 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21
  · exact node_122 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21

theorem node_124 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 133) (h21 : x 21 = 455) : False := by
  exact clash h h3 h21 h7 h26 (by decide) (by decide) (by decide) (by decide)

theorem node_123 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) (h7 : x 7 = 133) : False := by
  have blo : (455 : ℤ) ≤ x 21 := by
    have hc := cut3_68 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc
    omega
  have bhi : x 21 ≤ (455 : ℤ) := by
    have hc := cut3_69 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28, h7] at hc
    omega
  have h21 : x 21 = 455 := by omega
  exact node_124 x h h0 h1 h2 h3 h25 h26 h27 h28 h7 h21

theorem node_000 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have blo : (128 : ℤ) ≤ x 7 := by
    have hc := cut3_0 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28] at hc
    omega
  have bhi : x 7 ≤ (133 : ℤ) := by
    have hc := cut3_1 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28] at hc
    omega
  have hcases : x 7 = 128 ∨ x 7 = 129 ∨ x 7 = 130 ∨ x 7 = 131 ∨ x 7 = 132 ∨ x 7 = 133 := by omega
  rcases hcases with h7 | h7 | h7 | h7 | h7 | h7
  · exact node_001 x h h0 h1 h2 h3 h25 h26 h27 h28 h7
  · exact node_011 x h h0 h1 h2 h3 h25 h26 h27 h28 h7
  · exact node_074 x h h0 h1 h2 h3 h25 h26 h27 h28 h7
  · exact node_111 x h h0 h1 h2 h3 h25 h26 h27 h28 h7
  · exact node_117 x h h0 h1 h2 h3 h25 h26 h27 h28 h7
  · exact node_123 x h h0 h1 h2 h3 h25 h26 h27 h28 h7

theorem exclude_forward (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h25 : x 25 = 567) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  exact node_000 x h h0 h1 h2 h3 h25 h26 h27 h28

theorem exclude_reverse (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 2) (h2 : x 2 = 7) (h3 : x 3 = 18) (h25 : x 25 = 575) (h26 : x 26 = 581) (h27 : x 27 = 584) (h28 : x 28 = 585) : False := by
  apply exclude_forward (mirror x) (mirror_valid x h)
  · change 585 - x 28 = 0
    omega
  · change 585 - x 27 = 1
    omega
  · change 585 - x 26 = 4
    omega
  · change 585 - x 25 = 10
    omega
  · change 585 - x 3 = 567
    omega
  · change 585 - x 2 = 578
    omega
  · change 585 - x 1 = 583
    omega
  · change 585 - x 0 = 585
    omega

theorem exclude_case3_0 {s : Finset ℕ} (hs : s.card = 29) (hg : Golomb.IsGolomb s)
    (ha1 : s.orderEmbOfFin hs 1 - s.orderEmbOfFin hs 0 = 1)
    (ha2 : s.orderEmbOfFin hs 2 - s.orderEmbOfFin hs 0 = 4)
    (ha3 : s.orderEmbOfFin hs 3 - s.orderEmbOfFin hs 0 = 10)
    (ha25 : s.orderEmbOfFin hs 25 - s.orderEmbOfFin hs 0 = 567)
    (ha26 : s.orderEmbOfFin hs 26 - s.orderEmbOfFin hs 0 = 578)
    (ha27 : s.orderEmbOfFin hs 27 - s.orderEmbOfFin hs 0 = 583)
    (ha28 : s.orderEmbOfFin hs 28 - s.orderEmbOfFin hs 0 = 585)
    : False := by
  let a := s.orderEmbOfFin hs
  let x : Coord := fun i => (a i : ℤ) - (a 0 : ℤ)
  have h : Valid x := valid_of_ruler hs hg ha28
  have h0 := h.first
  have h28 := h.last
  have h1 : x 1 = 1 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 1)
    change a 1 - a 0 = 1 at ha1
    dsimp [x]
    omega
  have h2 : x 2 = 4 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 2)
    change a 2 - a 0 = 4 at ha2
    dsimp [x]
    omega
  have h3 : x 3 = 10 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 3)
    change a 3 - a 0 = 10 at ha3
    dsimp [x]
    omega
  have h25 : x 25 = 567 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 25)
    change a 25 - a 0 = 567 at ha25
    dsimp [x]
    omega
  have h26 : x 26 = 578 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 26)
    change a 26 - a 0 = 578 at ha26
    dsimp [x]
    omega
  have h27 : x 27 = 583 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 27)
    change a 27 - a 0 = 583 at ha27
    dsimp [x]
    omega
  exact exclude_forward x h h0 h1 h2 h3 h25 h26 h27 h28

theorem exclude_case3_1 {s : Finset ℕ} (hs : s.card = 29) (hg : Golomb.IsGolomb s)
    (ha1 : s.orderEmbOfFin hs 1 - s.orderEmbOfFin hs 0 = 2)
    (ha2 : s.orderEmbOfFin hs 2 - s.orderEmbOfFin hs 0 = 7)
    (ha3 : s.orderEmbOfFin hs 3 - s.orderEmbOfFin hs 0 = 18)
    (ha25 : s.orderEmbOfFin hs 25 - s.orderEmbOfFin hs 0 = 575)
    (ha26 : s.orderEmbOfFin hs 26 - s.orderEmbOfFin hs 0 = 581)
    (ha27 : s.orderEmbOfFin hs 27 - s.orderEmbOfFin hs 0 = 584)
    (ha28 : s.orderEmbOfFin hs 28 - s.orderEmbOfFin hs 0 = 585)
    : False := by
  let a := s.orderEmbOfFin hs
  let x : Coord := fun i => (a i : ℤ) - (a 0 : ℤ)
  have h : Valid x := valid_of_ruler hs hg ha28
  have h0 := h.first
  have h28 := h.last
  have h1 : x 1 = 2 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 1)
    change a 1 - a 0 = 2 at ha1
    dsimp [x]
    omega
  have h2 : x 2 = 7 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 2)
    change a 2 - a 0 = 7 at ha2
    dsimp [x]
    omega
  have h3 : x 3 = 18 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 3)
    change a 3 - a 0 = 18 at ha3
    dsimp [x]
    omega
  have h25 : x 25 = 575 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 25)
    change a 25 - a 0 = 575 at ha25
    dsimp [x]
    omega
  have h26 : x 26 = 581 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 26)
    change a 26 - a 0 = 581 at ha26
    dsimp [x]
    omega
  have h27 : x 27 = 584 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 27)
    change a 27 - a 0 = 584 at ha27
    dsimp [x]
    omega
  exact exclude_reverse x h h0 h1 h2 h3 h25 h26 h27 h28

end LeapsInBounds.Proofs.Golomb586Case3Direct

#print axioms LeapsInBounds.Proofs.Golomb586Case3Direct.exclude_case3_0
#print axioms LeapsInBounds.Proofs.Golomb586Case3Direct.exclude_case3_1
