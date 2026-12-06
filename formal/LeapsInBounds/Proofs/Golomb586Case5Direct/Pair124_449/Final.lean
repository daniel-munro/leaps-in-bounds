/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts000
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts006
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts007
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts020
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts025
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts037
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts041
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts042
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts045
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts050
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts051
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts052
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts063
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts064
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts070
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair124_449.Replay000
import Mathlib.Tactic.FinCases

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem close_124_449 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h7 : x 7 = 124) (h21 : x 21 = 449) (h25 : x 25 = 570) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have hf : Fits x dom_124_449_0000 := by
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
    · have blo : (26 : ℤ) ≤ x 4 := by
        have hc := cut5_1217 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 4 ≤ (36 : ℤ) := by
        have hc := cut5_0833 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 4 ∈ ([26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (63 : ℤ) ≤ x 5 := by
        have hc := cut5_0904 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 5 ≤ (76 : ℤ) := by
        have hc := cut5_1011 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 5 ∈ ([63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (98 : ℤ) ≤ x 6 := by
        have hc := cut5_0406 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 6 ≤ (105 : ℤ) := by
        have hc := cut5_0182 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 6 ∈ ([98, 99, 100, 101, 102, 103, 104, 105] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 7 ∈ ([124] : List ℤ)
      simp [h7]
    · have blo : (143 : ℤ) ≤ x 8 := by
        have hc := cut5_1102 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 8 ≤ (155 : ℤ) := by
        have hc := cut5_0012 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 8 ∈ ([143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (167 : ℤ) ≤ x 9 := by
        have hc := cut5_0318 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 9 ≤ (172 : ℤ) := by
        have hc := cut5_0734 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 9 ∈ ([167, 168, 169, 170, 171, 172] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (185 : ℤ) ≤ x 10 := by
        have hc := cut5_0137 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 10 ≤ (190 : ℤ) := by
        have hc := cut5_0832 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 10 ∈ ([185, 186, 187, 188, 189, 190] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (207 : ℤ) ≤ x 11 := by
        have hc := cut5_1036 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 11 ≤ (216 : ℤ) := by
        have hc := cut5_0183 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 11 ∈ ([207, 208, 209, 210, 211, 212, 213, 214, 215, 216] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (235 : ℤ) ≤ x 12 := by
        have hc := cut5_0136 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 12 ≤ (249 : ℤ) := by
        have hc := cut5_0519 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 12 ∈ ([235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (257 : ℤ) ≤ x 13 := by
        have hc := cut5_0156 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 13 ≤ (272 : ℤ) := by
        have hc := cut5_1280 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 13 ∈ ([257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (281 : ℤ) ≤ x 14 := by
        have hc := cut5_0740 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 14 ≤ (292 : ℤ) := by
        have hc := cut5_0741 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 14 ∈ ([281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (304 : ℤ) ≤ x 15 := by
        have hc := cut5_1405 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 15 ≤ (319 : ℤ) := by
        have hc := cut5_0742 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 15 ∈ ([304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (328 : ℤ) ≤ x 16 := by
        have hc := cut5_1265 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 16 ≤ (344 : ℤ) := by
        have hc := cut5_0841 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 16 ∈ ([328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (362 : ℤ) ≤ x 17 := by
        have hc := cut5_0138 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 17 ≤ (366 : ℤ) := by
        have hc := cut5_0153 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 17 ∈ ([362, 363, 364, 365, 366] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (386 : ℤ) ≤ x 18 := by
        have hc := cut5_1206 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 18 ≤ (395 : ℤ) := by
        have hc := cut5_0190 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 18 ∈ ([386, 387, 388, 389, 390, 391, 392, 393, 394, 395] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (410 : ℤ) ≤ x 19 := by
        have hc := cut5_0732 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 19 ≤ (415 : ℤ) := by
        have hc := cut5_0140 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 19 ∈ ([410, 411, 412, 413, 414, 415] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (426 : ℤ) ≤ x 20 := by
        have hc := cut5_0840 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 20 ≤ (438 : ℤ) := by
        have hc := cut5_0010 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 20 ∈ ([426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 21 ∈ ([449] : List ℤ)
      simp [h21]
    · have blo : (474 : ℤ) ≤ x 22 := by
        have hc := cut5_0126 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 22 ≤ (484 : ℤ) := by
        have hc := cut5_1042 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 22 ∈ ([474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (502 : ℤ) ≤ x 23 := by
        have hc := cut5_0705 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 23 ≤ (515 : ℤ) := by
        have hc := cut5_0850 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 23 ∈ ([502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (541 : ℤ) ≤ x 24 := by
        have hc := cut5_1145 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 24 ≤ (550 : ℤ) := by
        have hc := cut5_1293 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 24 ∈ ([541, 542, 543, 544, 545, 546, 547, 548, 549, 550] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 25 ∈ ([570] : List ℤ)
      simp [h25]
    · change x 26 ∈ ([578] : List ℤ)
      simp [h26]
    · change x 27 ∈ ([583] : List ℤ)
      simp [h27]
    · change x 28 ∈ ([585] : List ℤ)
      simp [h28]
  exact replay_124_449_0000 x h hf

end LeapsInBounds.Proofs.Golomb586Case5Direct
