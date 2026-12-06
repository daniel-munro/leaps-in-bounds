/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts000
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts006
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts007
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts010
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts014
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts031
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts032
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts038
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts039
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts040
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts049
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts058
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts059
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts066
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts068
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair132_460.Replay003
import Mathlib.Tactic.FinCases

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem close_132_460 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h7 : x 7 = 132) (h21 : x 21 = 460) (h25 : x 25 = 570) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have hf : Fits x dom_132_460_0096 := by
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
        have hc := cut5_0609 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 4 ≤ (41 : ℤ) := by
        have hc := cut5_1152 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 4 ∈ ([29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (63 : ℤ) ≤ x 5 := by
        have hc := cut5_1639 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 5 ≤ (81 : ℤ) := by
        have hc := cut5_0345 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 5 ∈ ([63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (97 : ℤ) ≤ x 6 := by
        have hc := cut5_0120 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 6 ≤ (111 : ℤ) := by
        have hc := cut5_0299 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 6 ∈ ([97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 7 ∈ ([132] : List ℤ)
      simp [h7]
    · have blo : (143 : ℤ) ≤ x 8 := by
        have hc := cut5_0000 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 8 ≤ (159 : ℤ) := by
        have hc := cut5_0224 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 8 ∈ ([143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (164 : ℤ) ≤ x 9 := by
        have hc := cut5_0296 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 9 ≤ (175 : ℤ) := by
        have hc := cut5_0309 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 9 ∈ ([164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (184 : ℤ) ≤ x 10 := by
        have hc := cut5_1163 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 10 ≤ (198 : ℤ) := by
        have hc := cut5_0634 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 10 ∈ ([184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (211 : ℤ) ≤ x 11 := by
        have hc := cut5_0769 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 11 ≤ (223 : ℤ) := by
        have hc := cut5_0670 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 11 ∈ ([211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (234 : ℤ) ≤ x 12 := by
        have hc := cut5_1332 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 12 ≤ (256 : ℤ) := by
        have hc := cut5_1586 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 12 ∈ ([234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (262 : ℤ) ≤ x 13 := by
        have hc := cut5_0646 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 13 ≤ (279 : ℤ) := by
        have hc := cut5_0991 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 13 ∈ ([262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (284 : ℤ) ≤ x 14 := by
        have hc := cut5_0675 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 14 ≤ (303 : ℤ) := by
        have hc := cut5_0627 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 14 ∈ ([284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (307 : ℤ) ≤ x 15 := by
        have hc := cut5_1161 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 15 ≤ (327 : ℤ) := by
        have hc := cut5_1365 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 15 ∈ ([307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (330 : ℤ) ≤ x 16 := by
        have hc := cut5_1182 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 16 ≤ (350 : ℤ) := by
        have hc := cut5_0633 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 16 ∈ ([330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (360 : ℤ) ≤ x 17 := by
        have hc := cut5_0785 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 17 ≤ (377 : ℤ) := by
        have hc := cut5_0214 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 17 ∈ ([360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (387 : ℤ) ≤ x 18 := by
        have hc := cut5_0237 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 18 ≤ (400 : ℤ) := by
        have hc := cut5_0669 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 18 ∈ ([387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (408 : ℤ) ≤ x 19 := by
        have hc := cut5_0811 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 19 ≤ (420 : ℤ) := by
        have hc := cut5_0206 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 19 ∈ ([408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (424 : ℤ) ≤ x 20 := by
        have hc := cut5_1085 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 20 ≤ (440 : ℤ) := by
        have hc := cut5_0647 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 20 ∈ ([424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 21 ∈ ([460] : List ℤ)
      simp [h21]
    · have blo : (474 : ℤ) ≤ x 22 := by
        have hc := cut5_0158 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 22 ≤ (488 : ℤ) := by
        have hc := cut5_0122 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 22 ∈ ([474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (503 : ℤ) ≤ x 23 := by
        have hc := cut5_1598 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 23 ≤ (521 : ℤ) := by
        have hc := cut5_0435 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 23 ∈ ([503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (543 : ℤ) ≤ x 24 := by
        have hc := cut5_0805 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 24 ≤ (556 : ℤ) := by
        have hc := cut5_0996 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 24 ∈ ([543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 25 ∈ ([570] : List ℤ)
      simp [h25]
    · change x 26 ∈ ([578] : List ℤ)
      simp [h26]
    · change x 27 ∈ ([583] : List ℤ)
      simp [h27]
    · change x 28 ∈ ([585] : List ℤ)
      simp [h28]
  exact replay_132_460_0096 x h hf

end LeapsInBounds.Proofs.Golomb586Case5Direct
