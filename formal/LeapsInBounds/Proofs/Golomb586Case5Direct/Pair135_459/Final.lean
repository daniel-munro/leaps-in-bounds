/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts000
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts003
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts010
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts012
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts014
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts020
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts025
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts034
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts042
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts043
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts044
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts045
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts049
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts052
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair135_459.Replay000
import Mathlib.Tactic.FinCases

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem close_135_459 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h7 : x 7 = 135) (h21 : x 21 = 459) (h25 : x 25 = 570) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have hf : Fits x dom_135_459_0014 := by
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
    · have blo : (33 : ℤ) ≤ x 4 := by
        have hc := cut5_0210 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 4 ≤ (41 : ℤ) := by
        have hc := cut5_1148 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 4 ∈ ([33, 34, 35, 36, 37, 38, 39, 40, 41] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (67 : ℤ) ≤ x 5 := by
        have hc := cut5_1098 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 5 ≤ (81 : ℤ) := by
        have hc := cut5_0429 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 5 ∈ ([67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (99 : ℤ) ≤ x 6 := by
        have hc := cut5_0417 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 6 ≤ (108 : ℤ) := by
        have hc := cut5_0061 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 6 ∈ ([99, 100, 101, 102, 103, 104, 105, 106, 107, 108] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 7 ∈ ([135] : List ℤ)
      simp [h7]
    · have blo : (146 : ℤ) ≤ x 8 := by
        have hc := cut5_0000 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 8 ≤ (158 : ℤ) := by
        have hc := cut5_0250 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 8 ∈ ([146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (167 : ℤ) ≤ x 9 := by
        have hc := cut5_0439 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 9 ≤ (173 : ℤ) := by
        have hc := cut5_0615 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 9 ∈ ([167, 168, 169, 170, 171, 172, 173] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (188 : ℤ) ≤ x 10 := by
        have hc := cut5_0879 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 10 ≤ (196 : ℤ) := by
        have hc := cut5_0980 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 10 ∈ ([188, 189, 190, 191, 192, 193, 194, 195, 196] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (216 : ℤ) ≤ x 11 := by
        have hc := cut5_0692 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 11 ≤ (220 : ℤ) := by
        have hc := cut5_0666 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 11 ∈ ([216, 217, 218, 219, 220] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (240 : ℤ) ≤ x 12 := by
        have hc := cut5_0883 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 12 ≤ (255 : ℤ) := by
        have hc := cut5_0843 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 12 ∈ ([240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (264 : ℤ) ≤ x 13 := by
        have hc := cut5_0679 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 13 ≤ (279 : ℤ) := by
        have hc := cut5_0515 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 13 ∈ ([264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (291 : ℤ) ≤ x 14 := by
        have hc := cut5_0616 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 14 ≤ (301 : ℤ) := by
        have hc := cut5_0614 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 14 ∈ ([291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (312 : ℤ) ≤ x 15 := by
        have hc := cut5_0852 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 15 ≤ (325 : ℤ) := by
        have hc := cut5_0622 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 15 ∈ ([312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (332 : ℤ) ≤ x 16 := by
        have hc := cut5_1053 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 16 ≤ (349 : ℤ) := by
        have hc := cut5_0631 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 16 ∈ ([332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (366 : ℤ) ≤ x 17 := by
        have hc := cut5_0875 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 17 ≤ (375 : ℤ) := by
        have hc := cut5_0613 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 17 ∈ ([366, 367, 368, 369, 370, 371, 372, 373, 374, 375] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (392 : ℤ) ≤ x 18 := by
        have hc := cut5_0888 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 18 ≤ (397 : ℤ) := by
        have hc := cut5_0665 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 18 ∈ ([392, 393, 394, 395, 396, 397] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (409 : ℤ) ≤ x 19 := by
        have hc := cut5_0695 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 19 ≤ (415 : ℤ) := by
        have hc := cut5_0610 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 19 ∈ ([409, 410, 411, 412, 413, 414, 415] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (428 : ℤ) ≤ x 20 := by
        have hc := cut5_0002 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 20 ≤ (440 : ℤ) := by
        have hc := cut5_0894 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 20 ∈ ([428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 21 ∈ ([459] : List ℤ)
      simp [h21]
    · have blo : (477 : ℤ) ≤ x 22 := by
        have hc := cut5_0339 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 22 ≤ (486 : ℤ) := by
        have hc := cut5_0294 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 22 ∈ ([477, 478, 479, 480, 481, 482, 483, 484, 485, 486] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (505 : ℤ) ≤ x 23 := by
        have hc := cut5_1129 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 23 ≤ (520 : ℤ) := by
        have hc := cut5_0900 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 23 ∈ ([505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (546 : ℤ) ≤ x 24 := by
        have hc := cut5_0890 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 24 ≤ (556 : ℤ) := by
        have hc := cut5_0994 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 24 ∈ ([546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 25 ∈ ([570] : List ℤ)
      simp [h25]
    · change x 26 ∈ ([578] : List ℤ)
      simp [h26]
    · change x 27 ∈ ([583] : List ℤ)
      simp [h27]
    · change x 28 ∈ ([585] : List ℤ)
      simp [h28]
  exact replay_135_459_0014 x h hf

end LeapsInBounds.Proofs.Golomb586Case5Direct
