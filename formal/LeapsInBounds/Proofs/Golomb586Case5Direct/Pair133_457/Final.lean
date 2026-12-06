/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts000
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts007
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts020
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts034
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts037
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts039
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts045
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts046
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts047
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts048
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts050
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts064
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts067
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts068
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts072
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts073
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts076
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts078
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts081
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts082
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair133_457.Replay012
import Mathlib.Tactic.FinCases

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem close_133_457 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h7 : x 7 = 133) (h21 : x 21 = 457) (h25 : x 25 = 570) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have hf : Fits x dom_133_457_0354 := by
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
        have hc := cut5_1465 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 4 ≤ (46 : ℤ) := by
        have hc := cut5_0492 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 4 ∈ ([27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (63 : ℤ) ≤ x 5 := by
        have hc := cut5_0901 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 5 ≤ (83 : ℤ) := by
        have hc := cut5_0485 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 5 ∈ ([63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (98 : ℤ) ≤ x 6 := by
        have hc := cut5_0407 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 6 ≤ (113 : ℤ) := by
        have hc := cut5_1523 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 6 ∈ ([98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 7 ∈ ([133] : List ℤ)
      simp [h7]
    · have blo : (144 : ℤ) ≤ x 8 := by
        have hc := cut5_0000 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 8 ≤ (162 : ℤ) := by
        have hc := cut5_1632 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 8 ∈ ([144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (166 : ℤ) ≤ x 9 := by
        have hc := cut5_0004 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 9 ≤ (178 : ℤ) := by
        have hc := cut5_0744 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 9 ∈ ([166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (184 : ℤ) ≤ x 10 := by
        have hc := cut5_1363 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 10 ≤ (202 : ℤ) := by
        have hc := cut5_1116 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 10 ∈ ([184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (208 : ℤ) ≤ x 11 := by
        have hc := cut5_1285 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 11 ≤ (228 : ℤ) := by
        have hc := cut5_0142 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 11 ∈ ([208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (234 : ℤ) ≤ x 12 := by
        have hc := cut5_1127 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 12 ≤ (258 : ℤ) := by
        have hc := cut5_1593 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 12 ∈ ([234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (259 : ℤ) ≤ x 13 := by
        have hc := cut5_0798 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 13 ≤ (280 : ℤ) := by
        have hc := cut5_1552 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 13 ∈ ([259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (281 : ℤ) ≤ x 14 := by
        have hc := cut5_1447 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 14 ≤ (304 : ℤ) := by
        have hc := cut5_1347 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 14 ∈ ([281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (305 : ℤ) ≤ x 15 := by
        have hc := cut5_1572 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 15 ≤ (328 : ℤ) := by
        have hc := cut5_0103 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 15 ∈ ([305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (327 : ℤ) ≤ x 16 := by
        have hc := cut5_0937 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 16 ≤ (352 : ℤ) := by
        have hc := cut5_0373 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 16 ∈ ([327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (356 : ℤ) ≤ x 17 := by
        have hc := cut5_0784 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 17 ≤ (378 : ℤ) := by
        have hc := cut5_0960 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 17 ∈ ([356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (384 : ℤ) ≤ x 18 := by
        have hc := cut5_0236 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 18 ≤ (401 : ℤ) := by
        have hc := cut5_1558 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 18 ∈ ([384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (405 : ℤ) ≤ x 19 := by
        have hc := cut5_0696 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 19 ≤ (418 : ℤ) := by
        have hc := cut5_0009 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 19 ∈ ([405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (423 : ℤ) ≤ x 20 := by
        have hc := cut5_1641 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 20 ≤ (441 : ℤ) := by
        have hc := cut5_1095 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 20 ∈ ([423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 21 ∈ ([457] : List ℤ)
      simp [h21]
    · have blo : (472 : ℤ) ≤ x 22 := by
        have hc := cut5_0166 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 22 ≤ (487 : ℤ) := by
        have hc := cut5_0952 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 22 ∈ ([472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (501 : ℤ) ≤ x 23 := by
        have hc := cut5_1000 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 23 ≤ (522 : ℤ) := by
        have hc := cut5_1016 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 23 ∈ ([501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (540 : ℤ) ≤ x 24 := by
        have hc := cut5_0266 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 24 ≤ (559 : ℤ) := by
        have hc := cut5_0014 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 24 ∈ ([540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 25 ∈ ([570] : List ℤ)
      simp [h25]
    · change x 26 ∈ ([578] : List ℤ)
      simp [h26]
    · change x 27 ∈ ([583] : List ℤ)
      simp [h27]
    · change x 28 ∈ ([585] : List ℤ)
      simp [h28]
  exact replay_133_457_0354 x h hf

end LeapsInBounds.Proofs.Golomb586Case5Direct
