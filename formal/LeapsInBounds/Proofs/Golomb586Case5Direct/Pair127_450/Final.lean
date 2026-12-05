/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts000
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts006
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts012
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts020
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts023
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts028
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts036
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts041
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts047
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts048
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts050
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts053
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts058
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts062
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts065
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts066
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts067
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts068
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts071
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts072
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts073
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts082
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair127_450.Replay006
import Mathlib.Tactic.FinCases

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem close_127_450 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h7 : x 7 = 127) (h21 : x 21 = 450) (h25 : x 25 = 570) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have hf : Fits x dom_127_450_0206 := by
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
    · have blo : (24 : ℤ) ≤ x 4 := by
        have hc := cut5_1468 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 4 ≤ (42 : ℤ) := by
        have hc := cut5_0256 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 4 ∈ ([24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (63 : ℤ) ≤ x 5 := by
        have hc := cut5_0348 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 5 ≤ (81 : ℤ) := by
        have hc := cut5_0966 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 5 ∈ ([63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (98 : ℤ) ≤ x 6 := by
        have hc := cut5_0406 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 6 ≤ (110 : ℤ) := by
        have hc := cut5_0187 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 6 ∈ ([98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 7 ∈ ([127] : List ℤ)
      simp [h7]
    · have blo : (143 : ℤ) ≤ x 8 := by
        have hc := cut5_0105 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 8 ≤ (160 : ℤ) := by
        have hc := cut5_1335 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 8 ∈ ([143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (167 : ℤ) ≤ x 9 := by
        have hc := cut5_0357 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 9 ≤ (177 : ℤ) := by
        have hc := cut5_0566 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 9 ∈ ([167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (182 : ℤ) ≤ x 10 := by
        have hc := cut5_1368 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 10 ≤ (196 : ℤ) := by
        have hc := cut5_0242 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 10 ∈ ([182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (206 : ℤ) ≤ x 11 := by
        have hc := cut5_0425 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 11 ≤ (225 : ℤ) := by
        have hc := cut5_0183 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 11 ∈ ([206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (232 : ℤ) ≤ x 12 := by
        have hc := cut5_0365 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 12 ≤ (255 : ℤ) := by
        have hc := cut5_1074 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 12 ∈ ([232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (256 : ℤ) ≤ x 13 := by
        have hc := cut5_1428 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 13 ≤ (276 : ℤ) := by
        have hc := cut5_1258 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 13 ∈ ([256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (279 : ℤ) ≤ x 14 := by
        have hc := cut5_1541 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 14 ≤ (301 : ℤ) := by
        have hc := cut5_1353 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 14 ∈ ([279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (303 : ℤ) ≤ x 15 := by
        have hc := cut5_1303 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 15 ≤ (323 : ℤ) := by
        have hc := cut5_0238 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 15 ∈ ([303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (326 : ℤ) ≤ x 16 := by
        have hc := cut5_1546 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 16 ≤ (348 : ℤ) := by
        have hc := cut5_0367 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 16 ∈ ([326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (354 : ℤ) ≤ x 17 := by
        have hc := cut5_0138 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 17 ≤ (373 : ℤ) := by
        have hc := cut5_1010 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 17 ∈ ([354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (382 : ℤ) ≤ x 18 := by
        have hc := cut5_0228 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 18 ≤ (398 : ℤ) := by
        have hc := cut5_0470 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 18 ∈ ([382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (406 : ℤ) ≤ x 19 := by
        have hc := cut5_0731 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 19 ≤ (417 : ℤ) := by
        have hc := cut5_0018 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 19 ∈ ([406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (421 : ℤ) ≤ x 20 := by
        have hc := cut5_1450 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 20 ≤ (439 : ℤ) := by
        have hc := cut5_0010 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 20 ∈ ([421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 21 ∈ ([450] : List ℤ)
      simp [h21]
    · have blo : (470 : ℤ) ≤ x 22 := by
        have hc := cut5_1456 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 22 ≤ (486 : ℤ) := by
        have hc := cut5_0959 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 22 ∈ ([470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (500 : ℤ) ≤ x 23 := by
        have hc := cut5_1165 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 23 ≤ (520 : ℤ) := by
        have hc := cut5_1645 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 23 ∈ ([500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (537 : ℤ) ≤ x 24 := by
        have hc := cut5_1317 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 24 ≤ (556 : ℤ) := by
        have hc := cut5_0824 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 24 ∈ ([537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 25 ∈ ([570] : List ℤ)
      simp [h25]
    · change x 26 ∈ ([578] : List ℤ)
      simp [h26]
    · change x 27 ∈ ([583] : List ℤ)
      simp [h27]
    · change x 28 ∈ ([585] : List ℤ)
      simp [h28]
  exact replay_127_450_0206 x h hf

end LeapsInBounds.Proofs.Golomb586Case5Direct
