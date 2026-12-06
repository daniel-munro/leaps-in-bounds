/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts000
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts001
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts006
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts012
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts016
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts023
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts025
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts027
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts028
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts046
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts047
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts048
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts058
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts062
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts065
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts068
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts069
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts070
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts078
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts082
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair130_451.Replay011
import Mathlib.Tactic.FinCases

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem close_130_451 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h7 : x 7 = 130) (h21 : x 21 = 451) (h25 : x 25 = 570) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have hf : Fits x dom_130_451_0339 := by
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
        have hc := cut5_1513 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 4 ≤ (46 : ℤ) := by
        have hc := cut5_0249 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 4 ∈ ([25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (64 : ℤ) ≤ x 5 := by
        have hc := cut5_1139 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 5 ≤ (83 : ℤ) := by
        have hc := cut5_1626 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 5 ∈ ([64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (99 : ℤ) ≤ x 6 := by
        have hc := cut5_0121 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 6 ≤ (112 : ℤ) := by
        have hc := cut5_1401 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 6 ∈ ([99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 7 ∈ ([130] : List ℤ)
      simp [h7]
    · have blo : (144 : ℤ) ≤ x 8 := by
        have hc := cut5_1107 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 8 ≤ (161 : ℤ) := by
        have hc := cut5_1313 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 8 ∈ ([144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (168 : ℤ) ≤ x 9 := by
        have hc := cut5_0108 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 9 ≤ (180 : ℤ) := by
        have hc := cut5_0563 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 9 ∈ ([168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (183 : ℤ) ≤ x 10 := by
        have hc := cut5_1649 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 10 ≤ (201 : ℤ) := by
        have hc := cut5_0186 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 10 ∈ ([183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (207 : ℤ) ≤ x 11 := by
        have hc := cut5_1565 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 11 ≤ (230 : ℤ) := by
        have hc := cut5_1379 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 11 ∈ ([207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (234 : ℤ) ≤ x 12 := by
        have hc := cut5_0363 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 12 ≤ (255 : ℤ) := by
        have hc := cut5_1588 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 12 ∈ ([234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (256 : ℤ) ≤ x 13 := by
        have hc := cut5_0322 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 13 ≤ (279 : ℤ) := by
        have hc := cut5_1160 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 13 ∈ ([256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (280 : ℤ) ≤ x 14 := by
        have hc := cut5_1647 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 14 ≤ (303 : ℤ) := by
        have hc := cut5_1651 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 14 ∈ ([280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (303 : ℤ) ≤ x 15 := by
        have hc := cut5_1402 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 15 ≤ (326 : ℤ) := by
        have hc := cut5_0271 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 15 ∈ ([303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (326 : ℤ) ≤ x 16 := by
        have hc := cut5_1648 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 16 ≤ (348 : ℤ) := by
        have hc := cut5_0972 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 16 ∈ ([326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (351 : ℤ) ≤ x 17 := by
        have hc := cut5_0021 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 17 ≤ (376 : ℤ) := by
        have hc := cut5_1499 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 17 ∈ ([351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (380 : ℤ) ≤ x 18 := by
        have hc := cut5_0361 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 18 ≤ (400 : ℤ) := by
        have hc := cut5_1397 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 18 ∈ ([380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (403 : ℤ) ≤ x 19 := by
        have hc := cut5_0555 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 19 ≤ (416 : ℤ) := by
        have hc := cut5_0926 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 19 ∈ ([403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (421 : ℤ) ≤ x 20 := by
        have hc := cut5_1559 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 20 ≤ (440 : ℤ) := by
        have hc := cut5_0010 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 20 ∈ ([421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 21 ∈ ([451] : List ℤ)
      simp [h21]
    · have blo : (471 : ℤ) ≤ x 22 := by
        have hc := cut5_1118 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 22 ≤ (486 : ℤ) := by
        have hc := cut5_0951 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 22 ∈ ([471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (498 : ℤ) ≤ x 23 := by
        have hc := cut5_1575 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 23 ≤ (520 : ℤ) := by
        have hc := cut5_1249 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 23 ∈ ([498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (536 : ℤ) ≤ x 24 := by
        have hc := cut5_0501 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 24 ≤ (558 : ℤ) := by
        have hc := cut5_0462 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 24 ∈ ([536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 25 ∈ ([570] : List ℤ)
      simp [h25]
    · change x 26 ∈ ([578] : List ℤ)
      simp [h26]
    · change x 27 ∈ ([583] : List ℤ)
      simp [h27]
    · change x 28 ∈ ([585] : List ℤ)
      simp [h28]
  exact replay_130_451_0339 x h hf

end LeapsInBounds.Proofs.Golomb586Case5Direct
