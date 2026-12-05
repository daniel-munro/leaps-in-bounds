/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts002
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts007
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts012
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts037
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts038
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts041
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts042
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts051
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts059
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair123_452.Replay000
import Mathlib.Tactic.FinCases

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem close_123_452 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h7 : x 7 = 123) (h21 : x 21 = 452) (h25 : x 25 = 570) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have hf : Fits x dom_123_452_0011 := by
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
    · have blo : (27 : ℤ) ≤ x 4 := by
        have hc := cut5_0109 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 4 ≤ (37 : ℤ) := by
        have hc := cut5_1146 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 4 ∈ ([27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (63 : ℤ) ≤ x 5 := by
        have hc := cut5_0708 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 5 ≤ (75 : ℤ) := by
        have hc := cut5_0848 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 5 ∈ ([63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (97 : ℤ) ≤ x 6 := by
        have hc := cut5_0119 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 6 ≤ (107 : ℤ) := by
        have hc := cut5_0301 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 6 ∈ ([97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 7 ∈ ([123] : List ℤ)
      simp [h7]
    · have blo : (142 : ℤ) ≤ x 8 := by
        have hc := cut5_1089 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 8 ≤ (155 : ℤ) := by
        have hc := cut5_0222 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 8 ∈ ([142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (164 : ℤ) ≤ x 9 := by
        have hc := cut5_0318 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 9 ≤ (171 : ℤ) := by
        have hc := cut5_0734 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 9 ∈ ([164, 165, 166, 167, 168, 169, 170, 171] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (185 : ℤ) ≤ x 10 := by
        have hc := cut5_0737 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 10 ≤ (193 : ℤ) := by
        have hc := cut5_0242 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 10 ∈ ([185, 186, 187, 188, 189, 190, 191, 192, 193] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (206 : ℤ) ≤ x 11 := by
        have hc := cut5_1034 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 11 ≤ (218 : ℤ) := by
        have hc := cut5_0739 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 11 ∈ ([206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (235 : ℤ) ≤ x 12 := by
        have hc := cut5_0735 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 12 ≤ (250 : ℤ) := by
        have hc := cut5_0844 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 12 ∈ ([235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (256 : ℤ) ≤ x 13 := by
        have hc := cut5_0310 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 13 ≤ (275 : ℤ) := by
        have hc := cut5_0059 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 13 ∈ ([256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (281 : ℤ) ≤ x 14 := by
        have hc := cut5_0307 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 14 ≤ (294 : ℤ) := by
        have hc := cut5_0741 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 14 ∈ ([281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (304 : ℤ) ≤ x 15 := by
        have hc := cut5_0598 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 15 ≤ (320 : ℤ) := by
        have hc := cut5_0761 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 15 ∈ ([304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (329 : ℤ) ≤ x 16 := by
        have hc := cut5_1187 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 16 ≤ (345 : ℤ) := by
        have hc := cut5_0767 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 16 ∈ ([329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (362 : ℤ) ≤ x 17 := by
        have hc := cut5_0738 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 17 ≤ (369 : ℤ) := by
        have hc := cut5_0770 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 17 ∈ ([362, 363, 364, 365, 366, 367, 368, 369] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (385 : ℤ) ≤ x 18 := by
        have hc := cut5_1206 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 18 ≤ (395 : ℤ) := by
        have hc := cut5_0835 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 18 ∈ ([385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (410 : ℤ) ≤ x 19 := by
        have hc := cut5_0732 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 19 ≤ (417 : ℤ) := by
        have hc := cut5_0140 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 19 ∈ ([410, 411, 412, 413, 414, 415, 416, 417] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (425 : ℤ) ≤ x 20 := by
        have hc := cut5_0221 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 20 ≤ (438 : ℤ) := by
        have hc := cut5_0743 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 20 ∈ ([425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 21 ∈ ([452] : List ℤ)
      simp [h21]
    · have blo : (473 : ℤ) ≤ x 22 := by
        have hc := cut5_0721 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 22 ≤ (486 : ℤ) := by
        have hc := cut5_0395 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 22 ∈ ([473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (503 : ℤ) ≤ x 23 := by
        have hc := cut5_1183 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 23 ≤ (516 : ℤ) := by
        have hc := cut5_0849 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 23 ∈ ([503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (543 : ℤ) ≤ x 24 := by
        have hc := cut5_1147 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 24 ≤ (553 : ℤ) := by
        have hc := cut5_0188 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 24 ∈ ([543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 25 ∈ ([570] : List ℤ)
      simp [h25]
    · change x 26 ∈ ([578] : List ℤ)
      simp [h26]
    · change x 27 ∈ ([583] : List ℤ)
      simp [h27]
    · change x 28 ∈ ([585] : List ℤ)
      simp [h28]
  exact replay_123_452_0011 x h hf

end LeapsInBounds.Proofs.Golomb586Case5Direct
