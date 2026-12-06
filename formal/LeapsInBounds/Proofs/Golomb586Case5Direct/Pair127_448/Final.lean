/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts000
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts002
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts004
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts012
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts020
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts027
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts028
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts041
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts046
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts048
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts049
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts058
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts065
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts067
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts068
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts071
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts073
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts076
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts078
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair127_448.Replay002
import Mathlib.Tactic.FinCases

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem close_127_448 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h7 : x 7 = 127) (h21 : x 21 = 448) (h25 : x 25 = 570) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have hf : Fits x dom_127_448_0065 := by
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
    · have blo : (25 : ℤ) ≤ x 4 := by
        have hc := cut5_1439 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 4 ≤ (40 : ℤ) := by
        have hc := cut5_0233 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 4 ∈ ([25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (64 : ℤ) ≤ x 5 := by
        have hc := cut5_0347 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 5 ≤ (79 : ℤ) := by
        have hc := cut5_1561 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 5 ∈ ([64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (99 : ℤ) ≤ x 6 := by
        have hc := cut5_0405 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 6 ≤ (108 : ℤ) := by
        have hc := cut5_0181 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 6 ∈ ([99, 100, 101, 102, 103, 104, 105, 106, 107, 108] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 7 ∈ ([127] : List ℤ)
      simp [h7]
    · have blo : (144 : ℤ) ≤ x 8 := by
        have hc := cut5_1102 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 8 ≤ (158 : ℤ) := by
        have hc := cut5_1354 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 8 ∈ ([144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (169 : ℤ) ≤ x 9 := by
        have hc := cut5_0356 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 9 ≤ (177 : ℤ) := by
        have hc := cut5_0564 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 9 ∈ ([169, 170, 171, 172, 173, 174, 175, 176, 177] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (183 : ℤ) ≤ x 10 := by
        have hc := cut5_1366 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 10 ≤ (194 : ℤ) := by
        have hc := cut5_0241 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 10 ∈ ([183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (207 : ℤ) ≤ x 11 := by
        have hc := cut5_0424 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 11 ≤ (220 : ℤ) := by
        have hc := cut5_0172 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 11 ∈ ([207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (233 : ℤ) ≤ x 12 := by
        have hc := cut5_0404 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 12 ≤ (252 : ℤ) := by
        have hc := cut5_0382 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 12 ∈ ([233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (256 : ℤ) ≤ x 13 := by
        have hc := cut5_0523 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 13 ≤ (273 : ℤ) := by
        have hc := cut5_1350 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 13 ∈ ([256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (280 : ℤ) ≤ x 14 := by
        have hc := cut5_1584 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 14 ≤ (299 : ℤ) := by
        have hc := cut5_1464 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 14 ∈ ([280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (304 : ℤ) ≤ x 15 := by
        have hc := cut5_1302 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 15 ≤ (320 : ℤ) := by
        have hc := cut5_0827 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 15 ∈ ([304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (327 : ℤ) ≤ x 16 := by
        have hc := cut5_0374 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 16 ≤ (346 : ℤ) := by
        have hc := cut5_0986 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 16 ∈ ([327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (357 : ℤ) ≤ x 17 := by
        have hc := cut5_0550 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 17 ≤ (370 : ℤ) := by
        have hc := cut5_0334 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 17 ∈ ([357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (384 : ℤ) ≤ x 18 := by
        have hc := cut5_0260 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 18 ≤ (396 : ℤ) := by
        have hc := cut5_0053 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 18 ∈ ([384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (407 : ℤ) ≤ x 19 := by
        have hc := cut5_0548 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 19 ≤ (416 : ℤ) := by
        have hc := cut5_0017 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 19 ∈ ([407, 408, 409, 410, 411, 412, 413, 414, 415, 416] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (423 : ℤ) ≤ x 20 := by
        have hc := cut5_1534 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 20 ≤ (437 : ℤ) := by
        have hc := cut5_0010 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 20 ∈ ([423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 21 ∈ ([448] : List ℤ)
      simp [h21]
    · have blo : (472 : ℤ) ≤ x 22 := by
        have hc := cut5_0098 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 22 ≤ (485 : ℤ) := by
        have hc := cut5_1103 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 22 ∈ ([472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (500 : ℤ) ≤ x 23 := by
        have hc := cut5_1164 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 23 ≤ (518 : ℤ) := by
        have hc := cut5_0968 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 23 ∈ ([500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (538 : ℤ) ≤ x 24 := by
        have hc := cut5_1316 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 24 ≤ (552 : ℤ) := by
        have hc := cut5_0935 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 24 ∈ ([538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 25 ∈ ([570] : List ℤ)
      simp [h25]
    · change x 26 ∈ ([578] : List ℤ)
      simp [h26]
    · change x 27 ∈ ([583] : List ℤ)
      simp [h27]
    · change x 28 ∈ ([585] : List ℤ)
      simp [h28]
  exact replay_127_448_0065 x h hf

end LeapsInBounds.Proofs.Golomb586Case5Direct
