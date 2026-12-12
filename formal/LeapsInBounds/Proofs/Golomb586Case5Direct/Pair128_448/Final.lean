/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts000
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts002
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts014
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts020
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts023
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts027
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts041
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts046
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts052
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts060
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts065
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts068
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts071
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts072
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts073
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts080
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair128_448.Replay002
import Mathlib.Tactic.FinCases

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem close_128_448 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h7 : x 7 = 128) (h21 : x 21 = 448) (h25 : x 25 = 570) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have hf : Fits x dom_128_448_0069 := by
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
      have bhi : x 4 ≤ (41 : ℤ) := by
        have hc := cut5_0457 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 4 ∈ ([25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (64 : ℤ) ≤ x 5 := by
        have hc := cut5_0347 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 5 ≤ (80 : ℤ) := by
        have hc := cut5_1628 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 5 ∈ ([64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (99 : ℤ) ≤ x 6 := by
        have hc := cut5_0405 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 6 ≤ (109 : ℤ) := by
        have hc := cut5_0179 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 6 ∈ ([99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 7 ∈ ([128] : List ℤ)
      simp [h7]
    · have blo : (145 : ℤ) ≤ x 8 := by
        have hc := cut5_1107 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 8 ≤ (159 : ℤ) := by
        have hc := cut5_0469 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 8 ∈ ([145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (169 : ℤ) ≤ x 9 := by
        have hc := cut5_1466 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 9 ≤ (178 : ℤ) := by
        have hc := cut5_0042 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 9 ∈ ([169, 170, 171, 172, 173, 174, 175, 176, 177, 178] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (183 : ℤ) ≤ x 10 := by
        have hc := cut5_1604 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 10 ≤ (195 : ℤ) := by
        have hc := cut5_0829 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 10 ∈ ([183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (207 : ℤ) ≤ x 11 := by
        have hc := cut5_1608 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 11 ≤ (222 : ℤ) := by
        have hc := cut5_0530 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 11 ∈ ([207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (234 : ℤ) ≤ x 12 := by
        have hc := cut5_0363 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 12 ≤ (252 : ℤ) := by
        have hc := cut5_1614 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 12 ∈ ([234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (257 : ℤ) ≤ x 13 := by
        have hc := cut5_1361 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 13 ≤ (274 : ℤ) := by
        have hc := cut5_1505 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 13 ∈ ([257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (280 : ℤ) ≤ x 14 := by
        have hc := cut5_0931 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 14 ≤ (299 : ℤ) := by
        have hc := cut5_1050 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 14 ∈ ([280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (304 : ℤ) ≤ x 15 := by
        have hc := cut5_1302 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 15 ≤ (321 : ℤ) := by
        have hc := cut5_0528 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 15 ∈ ([304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (328 : ℤ) ≤ x 16 := by
        have hc := cut5_0374 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 16 ≤ (346 : ℤ) := by
        have hc := cut5_1114 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 16 ∈ ([328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (355 : ℤ) ≤ x 17 := by
        have hc := cut5_0550 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 17 ≤ (372 : ℤ) := by
        have hc := cut5_0191 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 17 ∈ ([355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (383 : ℤ) ≤ x 18 := by
        have hc := cut5_0260 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 18 ≤ (396 : ℤ) := by
        have hc := cut5_1441 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 18 ∈ ([383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (406 : ℤ) ≤ x 19 := by
        have hc := cut5_0548 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 19 ≤ (415 : ℤ) := by
        have hc := cut5_1200 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 19 ∈ ([406, 407, 408, 409, 410, 411, 412, 413, 414, 415] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (423 : ℤ) ≤ x 20 := by
        have hc := cut5_1318 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 20 ≤ (437 : ℤ) := by
        have hc := cut5_0010 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 20 ∈ ([423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 21 ∈ ([448] : List ℤ)
      simp [h21]
    · have blo : (472 : ℤ) ≤ x 22 := by
        have hc := cut5_0444 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 22 ≤ (485 : ℤ) := by
        have hc := cut5_1103 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 22 ∈ ([472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (499 : ℤ) ≤ x 23 := by
        have hc := cut5_0297 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 23 ≤ (518 : ℤ) := by
        have hc := cut5_1472 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 23 ∈ ([499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (538 : ℤ) ≤ x 24 := by
        have hc := cut5_1548 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 24 ≤ (553 : ℤ) := by
        have hc := cut5_1134 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 24 ∈ ([538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 25 ∈ ([570] : List ℤ)
      simp [h25]
    · change x 26 ∈ ([578] : List ℤ)
      simp [h26]
    · change x 27 ∈ ([583] : List ℤ)
      simp [h27]
    · change x 28 ∈ ([585] : List ℤ)
      simp [h28]
  exact replay_128_448_0069 x h hf

end LeapsInBounds.Proofs.Golomb586Case5Direct
