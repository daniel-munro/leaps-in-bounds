/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts002
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts003
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts004
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts006
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts010
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts032
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts034
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts038
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts040
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts043
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts049
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts053
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts066
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts069
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair131_461.Replay000
import Mathlib.Tactic.FinCases

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem close_131_461 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h7 : x 7 = 131) (h21 : x 21 = 461) (h25 : x 25 = 570) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have hf : Fits x dom_131_461_0000 := by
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
    · have blo : (30 : ℤ) ≤ x 4 := by
        have hc := cut5_1388 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 4 ≤ (36 : ℤ) := by
        have hc := cut5_1151 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 4 ∈ ([30, 31, 32, 33, 34, 35, 36] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (72 : ℤ) ≤ x 5 := by
        have hc := cut5_0703 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 5 ≤ (76 : ℤ) := by
        have hc := cut5_0203 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 5 ∈ ([72, 73, 74, 75, 76] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (97 : ℤ) ≤ x 6 := by
        have hc := cut5_0120 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 6 ≤ (107 : ℤ) := by
        have hc := cut5_0305 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 6 ∈ ([97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 7 ∈ ([131] : List ℤ)
      simp [h7]
    · have blo : (144 : ℤ) ≤ x 8 := by
        have hc := cut5_1390 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 8 ≤ (153 : ℤ) := by
        have hc := cut5_0224 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 8 ∈ ([144, 145, 146, 147, 148, 149, 150, 151, 152, 153] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (164 : ℤ) ≤ x 9 := by
        have hc := cut5_0082 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 9 ≤ (169 : ℤ) := by
        have hc := cut5_0642 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 9 ∈ ([164, 165, 166, 167, 168, 169] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (187 : ℤ) ≤ x 10 := by
        have hc := cut5_0806 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 10 ≤ (194 : ℤ) := by
        have hc := cut5_0673 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 10 ∈ ([187, 188, 189, 190, 191, 192, 193, 194] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (215 : ℤ) ≤ x 11 := by
        have hc := cut5_0769 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 11 ≤ (217 : ℤ) := by
        have hc := cut5_0644 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 11 ∈ ([215, 216, 217] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (239 : ℤ) ≤ x 12 := by
        have hc := cut5_0659 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 12 ≤ (251 : ℤ) := by
        have hc := cut5_0202 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 12 ∈ ([239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (264 : ℤ) ≤ x 13 := by
        have hc := cut5_0646 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 13 ≤ (276 : ℤ) := by
        have hc := cut5_0602 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 13 ∈ ([264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (291 : ℤ) ≤ x 14 := by
        have hc := cut5_0645 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 14 ≤ (300 : ℤ) := by
        have hc := cut5_0628 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 14 ∈ ([291, 292, 293, 294, 295, 296, 297, 298, 299, 300] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (309 : ℤ) ≤ x 15 := by
        have hc := cut5_0989 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 15 ≤ (325 : ℤ) := by
        have hc := cut5_1141 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 15 ∈ ([309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (335 : ℤ) ≤ x 16 := by
        have hc := cut5_0057 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 16 ≤ (344 : ℤ) := by
        have hc := cut5_0641 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 16 ∈ ([335, 336, 337, 338, 339, 340, 341, 342, 343, 344] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (365 : ℤ) ≤ x 17 := by
        have hc := cut5_0686 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 17 ≤ (374 : ℤ) := by
        have hc := cut5_1324 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 17 ∈ ([365, 366, 367, 368, 369, 370, 371, 372, 373, 374] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (391 : ℤ) ≤ x 18 := by
        have hc := cut5_0617 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 18 ≤ (394 : ℤ) := by
        have hc := cut5_0643 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 18 ∈ ([391, 392, 393, 394] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (411 : ℤ) ≤ x 19 := by
        have hc := cut5_0701 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 19 ≤ (416 : ℤ) := by
        have hc := cut5_0671 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 19 ∈ ([411, 412, 413, 414, 415, 416] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (428 : ℤ) ≤ x 20 := by
        have hc := cut5_1083 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 20 ≤ (437 : ℤ) := by
        have hc := cut5_0647 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 20 ∈ ([428, 429, 430, 431, 432, 433, 434, 435, 436, 437] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 21 ∈ ([461] : List ℤ)
      simp [h21]
    · have blo : (476 : ℤ) ≤ x 22 := by
        have hc := cut5_0620 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 22 ≤ (486 : ℤ) := by
        have hc := cut5_0662 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 22 ∈ ([476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (510 : ℤ) ≤ x 23 := by
        have hc := cut5_0079 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 23 ≤ (514 : ℤ) := by
        have hc := cut5_0864 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 23 ∈ ([510, 511, 512, 513, 514] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (546 : ℤ) ≤ x 24 := by
        have hc := cut5_0684 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 24 ≤ (552 : ℤ) := by
        have hc := cut5_1079 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 24 ∈ ([546, 547, 548, 549, 550, 551, 552] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 25 ∈ ([570] : List ℤ)
      simp [h25]
    · change x 26 ∈ ([578] : List ℤ)
      simp [h26]
    · change x 27 ∈ ([583] : List ℤ)
      simp [h27]
    · change x 28 ∈ ([585] : List ℤ)
      simp [h28]
  exact replay_131_461_0000 x h hf

end LeapsInBounds.Proofs.Golomb586Case5Direct
