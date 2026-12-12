/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts000
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts002
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts025
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts027
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts028
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts041
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts045
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts046
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts052
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts063
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts064
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts069
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts076
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair127_446.Replay000
import Mathlib.Tactic.FinCases

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem close_127_446 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h7 : x 7 = 127) (h21 : x 21 = 446) (h25 : x 25 = 570) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have hf : Fits x dom_127_446_0000 := by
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
    · have blo : (28 : ℤ) ≤ x 4 := by
        have hc := cut5_0929 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 4 ≤ (33 : ℤ) := by
        have hc := cut5_0590 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 4 ∈ ([28, 29, 30, 31, 32, 33] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (66 : ℤ) ≤ x 5 := by
        have hc := cut5_0906 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 5 ≤ (74 : ℤ) := by
        have hc := cut5_0591 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 5 ∈ ([66, 67, 68, 69, 70, 71, 72, 73, 74] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (100 : ℤ) ≤ x 6 := by
        have hc := cut5_0180 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 6 ≤ (102 : ℤ) := by
        have hc := cut5_0577 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 6 ∈ ([100, 101, 102] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 7 ∈ ([127] : List ℤ)
      simp [h7]
    · have blo : (145 : ℤ) ≤ x 8 := by
        have hc := cut5_0576 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 8 ≤ (153 : ℤ) := by
        have hc := cut5_0013 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 8 ∈ ([145, 146, 147, 148, 149, 150, 151, 152, 153] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (171 : ℤ) ≤ x 9 := by
        have hc := cut5_0443 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 9 ≤ (174 : ℤ) := by
        have hc := cut5_1556 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 9 ∈ ([171, 172, 173, 174] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (186 : ℤ) ≤ x 10 := by
        have hc := cut5_1296 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 10 ≤ (187 : ℤ) := by
        have hc := cut5_0529 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 10 ∈ ([186, 187] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (212 : ℤ) ≤ x 11 := by
        have hc := cut5_0537 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 11 ≤ (213 : ℤ) := by
        have hc := cut5_0584 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 11 ∈ ([212, 213] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (235 : ℤ) ≤ x 12 := by
        have hc := cut5_0559 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 12 ≤ (244 : ℤ) := by
        have hc := cut5_1520 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 12 ∈ ([235, 236, 237, 238, 239, 240, 241, 242, 243, 244] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (261 : ℤ) ≤ x 13 := by
        have hc := cut5_0533 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 13 ≤ (267 : ℤ) := by
        have hc := cut5_0513 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 13 ∈ ([261, 262, 263, 264, 265, 266, 267] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (284 : ℤ) ≤ x 14 := by
        have hc := cut5_0531 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 14 ≤ (289 : ℤ) := by
        have hc := cut5_0583 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 14 ∈ ([284, 285, 286, 287, 288, 289] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (307 : ℤ) ≤ x 15 := by
        have hc := cut5_1382 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 15 ≤ (316 : ℤ) := by
        have hc := cut5_0579 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 15 ∈ ([307, 308, 309, 310, 311, 312, 313, 314, 315, 316] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (332 : ℤ) ≤ x 16 := by
        have hc := cut5_1518 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 16 ≤ (339 : ℤ) := by
        have hc := cut5_0274 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 16 ∈ ([332, 333, 334, 335, 336, 337, 338, 339] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (362 : ℤ) ≤ x 17 := by
        have hc := cut5_0550 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 17 ≤ (363 : ℤ) := by
        have hc := cut5_0560 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 17 ∈ ([362, 363] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (390 : ℤ) ≤ x 18 := by
        have hc := cut5_0538 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 18 ≤ (391 : ℤ) := by
        have hc := cut5_1261 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 18 ∈ ([390, 391] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (409 : ℤ) ≤ x 19 := by
        have hc := cut5_0548 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 19 ≤ (413 : ℤ) := by
        have hc := cut5_1515 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 19 ∈ ([409, 410, 411, 412, 413] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (427 : ℤ) ≤ x 20 := by
        have hc := cut5_0459 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 20 ≤ (435 : ℤ) := by
        have hc := cut5_0010 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 20 ∈ ([427, 428, 429, 430, 431, 432, 433, 434, 435] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 21 ∈ ([446] : List ℤ)
      simp [h21]
    · have blo : (476 : ℤ) ≤ x 22 := by
        have hc := cut5_0540 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 22 ≤ (479 : ℤ) := by
        have hc := cut5_1040 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 22 ∈ ([476, 477, 478, 479] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (501 : ℤ) ≤ x 23 := by
        have hc := cut5_0823 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 23 ≤ (510 : ℤ) := by
        have hc := cut5_0056 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 23 ∈ ([501, 502, 503, 504, 505, 506, 507, 508, 509, 510] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (541 : ℤ) ≤ x 24 := by
        have hc := cut5_0220 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 24 ≤ (547 : ℤ) := by
        have hc := cut5_0055 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 24 ∈ ([541, 542, 543, 544, 545, 546, 547] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 25 ∈ ([570] : List ℤ)
      simp [h25]
    · change x 26 ∈ ([578] : List ℤ)
      simp [h26]
    · change x 27 ∈ ([583] : List ℤ)
      simp [h27]
    · change x 28 ∈ ([585] : List ℤ)
      simp [h28]
  exact replay_127_446_0000 x h hf

end LeapsInBounds.Proofs.Golomb586Case5Direct
