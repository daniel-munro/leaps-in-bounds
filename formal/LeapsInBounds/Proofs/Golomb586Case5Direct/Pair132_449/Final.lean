/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts012
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts014
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts023
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts027
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts045
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts049
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts051
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts052
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts053
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts058
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts063
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts067
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts068
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts069
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts070
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts071
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts078
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair132_449.Replay000
import Mathlib.Tactic.FinCases

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem close_132_449 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h7 : x 7 = 132) (h21 : x 21 = 449) (h25 : x 25 = 570) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have hf : Fits x dom_132_449_0000 := by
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
        have hc := cut5_1597 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 4 ≤ (40 : ℤ) := by
        have hc := cut5_0915 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 4 ∈ ([28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (67 : ℤ) ≤ x 5 := by
        have hc := cut5_0903 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 5 ≤ (80 : ℤ) := by
        have hc := cut5_1500 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 5 ∈ ([67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (100 : ℤ) ≤ x 6 := by
        have hc := cut5_0985 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 6 ≤ (108 : ℤ) := by
        have hc := cut5_0275 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 6 ∈ ([100, 101, 102, 103, 104, 105, 106, 107, 108] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 7 ∈ ([132] : List ℤ)
      simp [h7]
    · have blo : (148 : ℤ) ≤ x 8 := by
        have hc := cut5_1435 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 8 ≤ (157 : ℤ) := by
        have hc := cut5_0912 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 8 ∈ ([148, 149, 150, 151, 152, 153, 154, 155, 156, 157] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (172 : ℤ) ≤ x 9 := by
        have hc := cut5_0447 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 9 ≤ (178 : ℤ) := by
        have hc := cut5_0281 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 9 ∈ ([172, 173, 174, 175, 176, 177, 178] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (187 : ℤ) ≤ x 10 := by
        have hc := cut5_1386 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 10 ≤ (195 : ℤ) := by
        have hc := cut5_0587 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 10 ∈ ([187, 188, 189, 190, 191, 192, 193, 194, 195] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (211 : ℤ) ≤ x 11 := by
        have hc := cut5_1274 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 11 ≤ (221 : ℤ) := by
        have hc := cut5_1410 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 11 ∈ ([211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (238 : ℤ) ≤ x 12 := by
        have hc := cut5_1051 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 12 ≤ (249 : ℤ) := by
        have hc := cut5_0464 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 12 ∈ ([238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (260 : ℤ) ≤ x 13 := by
        have hc := cut5_0468 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 13 ≤ (274 : ℤ) := by
        have hc := cut5_1349 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 13 ∈ ([260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (284 : ℤ) ≤ x 14 := by
        have hc := cut5_1360 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 14 ≤ (297 : ℤ) := by
        have hc := cut5_1406 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 14 ∈ ([284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (307 : ℤ) ≤ x 15 := by
        have hc := cut5_1482 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 15 ≤ (321 : ℤ) := by
        have hc := cut5_0586 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 15 ∈ ([307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (333 : ℤ) ≤ x 16 := by
        have hc := cut5_1023 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 16 ≤ (344 : ℤ) := by
        have hc := cut5_1174 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 16 ∈ ([333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (360 : ℤ) ≤ x 17 := by
        have hc := cut5_1407 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 17 ≤ (371 : ℤ) := by
        have hc := cut5_0426 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 17 ∈ ([360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (385 : ℤ) ≤ x 18 := by
        have hc := cut5_0257 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 18 ≤ (395 : ℤ) := by
        have hc := cut5_1436 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 18 ∈ ([385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (406 : ℤ) ≤ x 19 := by
        have hc := cut5_0544 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 19 ≤ (413 : ℤ) := by
        have hc := cut5_0282 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 19 ∈ ([406, 407, 408, 409, 410, 411, 412, 413] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (426 : ℤ) ≤ x 20 := by
        have hc := cut5_0918 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 20 ≤ (437 : ℤ) := by
        have hc := cut5_1260 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 20 ∈ ([426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 21 ∈ ([449] : List ℤ)
      simp [h21]
    · have blo : (475 : ℤ) ≤ x 22 := by
        have hc := cut5_1376 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 22 ≤ (484 : ℤ) := by
        have hc := cut5_0185 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 22 ∈ ([475, 476, 477, 478, 479, 480, 481, 482, 483, 484] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (501 : ℤ) ≤ x 23 := by
        have hc := cut5_1599 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 23 ≤ (515 : ℤ) := by
        have hc := cut5_1064 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 23 ∈ ([501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (540 : ℤ) ≤ x 24 := by
        have hc := cut5_0914 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 24 ≤ (552 : ℤ) := by
        have hc := cut5_1576 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 24 ∈ ([540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 25 ∈ ([570] : List ℤ)
      simp [h25]
    · change x 26 ∈ ([578] : List ℤ)
      simp [h26]
    · change x 27 ∈ ([583] : List ℤ)
      simp [h27]
    · change x 28 ∈ ([585] : List ℤ)
      simp [h28]
  exact replay_132_449_0000 x h hf

end LeapsInBounds.Proofs.Golomb586Case5Direct
