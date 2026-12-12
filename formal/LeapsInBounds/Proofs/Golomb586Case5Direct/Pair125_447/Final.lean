/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts000
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts002
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts004
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts006
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts007
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts025
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts028
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts041
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts045
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts048
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts063
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts064
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair125_447.Replay000
import Mathlib.Tactic.FinCases

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem close_125_447 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h7 : x 7 = 125) (h21 : x 21 = 447) (h25 : x 25 = 570) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have hf : Fits x dom_125_447_0000 := by
    refine ⟨by decide, ?_⟩
    intro i
    fin_cases i
    · change x 0 ∈ ([0] : List ℤ)
      simp [h0]
    · change x 1 ∈ ([1] : List ℤ)
      simp [h1]
    · change x 2 ∈ ([4] : List ℤ)
      simp [h2]
    · change x 3 ∈ ([10] : List ℤ)
      simp [h3]
    · have blo : (29 : ℤ) ≤ x 4 := by
        have hc := cut5_0112 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 4 ≤ (33 : ℤ) := by
        have hc := cut5_0831 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 4 ∈ ([29, 30, 31, 32, 33] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (67 : ℤ) ≤ x 5 := by
        have hc := cut5_0905 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 5 ≤ (70 : ℤ) := by
        have hc := cut5_0561 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 5 ∈ ([67, 68, 69, 70] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (99 : ℤ) ≤ x 6 := by
        have hc := cut5_0118 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 6 ≤ (102 : ℤ) := by
        have hc := cut5_0170 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 6 ∈ ([99, 100, 101, 102] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 7 ∈ ([125] : List ℤ)
      simp [h7]
    · have blo : (144 : ℤ) ≤ x 8 := by
        have hc := cut5_0834 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 8 ≤ (152 : ℤ) := by
        have hc := cut5_0013 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 8 ∈ ([144, 145, 146, 147, 148, 149, 150, 151, 152] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (169 : ℤ) ≤ x 9 := by
        have hc := cut5_0316 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 9 ≤ (171 : ℤ) := by
        have hc := cut5_0728 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 9 ∈ ([169, 170, 171] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (186 : ℤ) ≤ x 10 := by
        have hc := cut5_0131 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 10 ≤ (187 : ℤ) := by
        have hc := cut5_0091 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 10 ∈ ([186, 187] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (210 : ℤ) ≤ x 11 := by
        have hc := cut5_0096 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 11 ≤ (213 : ℤ) := by
        have hc := cut5_0172 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 11 ∈ ([210, 211, 212, 213] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (236 : ℤ) ≤ x 12 := by
        have hc := cut5_0129 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 12 ≤ (243 : ℤ) := by
        have hc := cut5_0518 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 12 ∈ ([236, 237, 238, 239, 240, 241, 242, 243] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (259 : ℤ) ≤ x 13 := by
        have hc := cut5_0095 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 13 ≤ (268 : ℤ) := by
        have hc := cut5_1279 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 13 ∈ ([259, 260, 261, 262, 263, 264, 265, 266, 267, 268] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (283 : ℤ) ≤ x 14 := by
        have hc := cut5_0729 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 14 ≤ (289 : ℤ) := by
        have hc := cut5_0713 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 14 ∈ ([283, 284, 285, 286, 287, 288, 289] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (307 : ℤ) ≤ x 15 := by
        have hc := cut5_0509 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 15 ≤ (316 : ℤ) := by
        have hc := cut5_0090 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 15 ∈ ([307, 308, 309, 310, 311, 312, 313, 314, 315, 316] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (332 : ℤ) ≤ x 16 := by
        have hc := cut5_0507 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 16 ≤ (338 : ℤ) := by
        have hc := cut5_0093 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 16 ∈ ([332, 333, 334, 335, 336, 337, 338] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (363 : ℤ) ≤ x 17 := by
        have hc := cut5_0132 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 17 ≤ (363 : ℤ) := by
        have hc := cut5_0152 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 17 ∈ ([363] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (388 : ℤ) ≤ x 18 := by
        have hc := cut5_0097 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 18 ≤ (391 : ℤ) := by
        have hc := cut5_0173 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 18 ∈ ([388, 389, 390, 391] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (410 : ℤ) ≤ x 19 := by
        have hc := cut5_0130 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 19 ≤ (412 : ℤ) := by
        have hc := cut5_0133 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 19 ∈ ([410, 411, 412] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (428 : ℤ) ≤ x 20 := by
        have hc := cut5_0839 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 20 ≤ (436 : ℤ) := by
        have hc := cut5_0010 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 20 ∈ ([428, 429, 430, 431, 432, 433, 434, 435, 436] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 21 ∈ ([447] : List ℤ)
      simp [h21]
    · have blo : (477 : ℤ) ≤ x 22 := by
        have hc := cut5_0089 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 22 ≤ (480 : ℤ) := by
        have hc := cut5_0481 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 22 ∈ ([477, 478, 479, 480] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (502 : ℤ) ≤ x 23 := by
        have hc := cut5_0707 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 23 ≤ (506 : ℤ) := by
        have hc := cut5_0049 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 23 ∈ ([502, 503, 504, 505, 506] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (544 : ℤ) ≤ x 24 := by
        have hc := cut5_0978 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 24 ≤ (547 : ℤ) := by
        have hc := cut5_1292 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 24 ∈ ([544, 545, 546, 547] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 25 ∈ ([570] : List ℤ)
      simp [h25]
    · change x 26 ∈ ([578] : List ℤ)
      simp [h26]
    · change x 27 ∈ ([583] : List ℤ)
      simp [h27]
    · change x 28 ∈ ([585] : List ℤ)
      simp [h28]
  exact replay_125_447_0000 x h hf

end LeapsInBounds.Proofs.Golomb586Case5Direct
