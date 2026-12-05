/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts006
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts023
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts034
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts035
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts037
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts038
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts040
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts050
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts051
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts058
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts064
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts069
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts073
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts076
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair131_460.Replay003
import Mathlib.Tactic.FinCases

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem close_131_460 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h7 : x 7 = 131) (h21 : x 21 = 460) (h25 : x 25 = 570) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have hf : Fits x dom_131_460_0118 := by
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
        have hc := cut5_0694 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 4 ≤ (39 : ℤ) := by
        have hc := cut5_1152 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 4 ∈ ([29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (64 : ℤ) ≤ x 5 := by
        have hc := cut5_1537 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 5 ≤ (80 : ℤ) := by
        have hc := cut5_0431 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 5 ∈ ([64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (97 : ℤ) ≤ x 6 := by
        have hc := cut5_0120 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 6 ≤ (110 : ℤ) := by
        have hc := cut5_0300 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 6 ∈ ([97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 7 ∈ ([131] : List ℤ)
      simp [h7]
    · have blo : (143 : ℤ) ≤ x 8 := by
        have hc := cut5_1479 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 8 ≤ (156 : ℤ) := by
        have hc := cut5_0224 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 8 ∈ ([143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (164 : ℤ) ≤ x 9 := by
        have hc := cut5_0359 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 9 ≤ (173 : ℤ) := by
        have hc := cut5_0308 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 9 ∈ ([164, 165, 166, 167, 168, 169, 170, 171, 172, 173] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (184 : ℤ) ≤ x 10 := by
        have hc := cut5_1004 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 10 ≤ (196 : ℤ) := by
        have hc := cut5_1090 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 10 ∈ ([184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (213 : ℤ) ≤ x 11 := by
        have hc := cut5_0769 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 11 ≤ (220 : ℤ) := by
        have hc := cut5_0755 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 11 ∈ ([213, 214, 215, 216, 217, 218, 219, 220] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (235 : ℤ) ≤ x 12 := by
        have hc := cut5_0601 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 12 ≤ (254 : ℤ) := by
        have hc := cut5_1396 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 12 ∈ ([235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (263 : ℤ) ≤ x 13 := by
        have hc := cut5_0760 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 13 ≤ (278 : ℤ) := by
        have hc := cut5_0473 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 13 ∈ ([263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (286 : ℤ) ≤ x 14 := by
        have hc := cut5_0757 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 14 ≤ (302 : ℤ) := by
        have hc := cut5_0718 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 14 ∈ ([286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (307 : ℤ) ≤ x 15 := by
        have hc := cut5_1284 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 15 ≤ (327 : ℤ) := by
        have hc := cut5_1143 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 15 ∈ ([307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (330 : ℤ) ≤ x 16 := by
        have hc := cut5_1179 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 16 ≤ (349 : ℤ) := by
        have hc := cut5_1029 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 16 ∈ ([330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (362 : ℤ) ≤ x 17 := by
        have hc := cut5_0686 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 17 ≤ (376 : ℤ) := by
        have hc := cut5_0107 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 17 ∈ ([362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (388 : ℤ) ≤ x 18 := by
        have hc := cut5_0237 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 18 ≤ (397 : ℤ) := by
        have hc := cut5_0754 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 18 ∈ ([388, 389, 390, 391, 392, 393, 394, 395, 396, 397] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (409 : ℤ) ≤ x 19 := by
        have hc := cut5_0700 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 19 ≤ (420 : ℤ) := by
        have hc := cut5_0127 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 19 ∈ ([409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (426 : ℤ) ≤ x 20 := by
        have hc := cut5_1083 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 20 ≤ (438 : ℤ) := by
        have hc := cut5_0762 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 20 ∈ ([426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 21 ∈ ([460] : List ℤ)
      simp [h21]
    · have blo : (474 : ℤ) ≤ x 22 := by
        have hc := cut5_0812 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 22 ≤ (488 : ℤ) := by
        have hc := cut5_0122 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 22 ∈ ([474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (505 : ℤ) ≤ x 23 := by
        have hc := cut5_1086 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 23 ≤ (519 : ℤ) := by
        have hc := cut5_0433 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 23 ∈ ([505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (544 : ℤ) ≤ x 24 := by
        have hc := cut5_0805 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 24 ≤ (554 : ℤ) := by
        have hc := cut5_1218 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 24 ∈ ([544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 25 ∈ ([570] : List ℤ)
      simp [h25]
    · change x 26 ∈ ([578] : List ℤ)
      simp [h26]
    · change x 27 ∈ ([583] : List ℤ)
      simp [h27]
    · change x 28 ∈ ([585] : List ℤ)
      simp [h28]
  exact replay_131_460_0118 x h hf

end LeapsInBounds.Proofs.Golomb586Case5Direct
