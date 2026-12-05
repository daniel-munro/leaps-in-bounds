/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts000
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts001
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts002
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts011
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts018
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts023
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts027
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts028
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts041
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts047
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts049
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts051
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts053
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts054
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts057
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts058
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts063
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts066
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts070
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts072
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts078
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts082
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair136_454.Replay000
import Mathlib.Tactic.FinCases

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem close_136_454 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h7 : x 7 = 136) (h21 : x 21 = 454) (h25 : x 25 = 570) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have hf : Fits x dom_136_454_0000 := by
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
    · have blo : (32 : ℤ) ≤ x 4 := by
        have hc := cut5_0051 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 4 ≤ (42 : ℤ) := by
        have hc := cut5_1449 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 4 ∈ ([32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (69 : ℤ) ≤ x 5 := by
        have hc := cut5_0955 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 5 ≤ (82 : ℤ) := by
        have hc := cut5_0488 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 5 ∈ ([69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (100 : ℤ) ≤ x 6 := by
        have hc := cut5_0479 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 6 ≤ (108 : ℤ) := by
        have hc := cut5_0276 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 6 ∈ ([100, 101, 102, 103, 104, 105, 106, 107, 108] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 7 ∈ ([136] : List ℤ)
      simp [h7]
    · have blo : (147 : ℤ) ≤ x 8 := by
        have hc := cut5_0000 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 8 ≤ (158 : ℤ) := by
        have hc := cut5_1020 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 8 ∈ ([147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (171 : ℤ) ≤ x 9 := by
        have hc := cut5_1172 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 9 ≤ (177 : ℤ) := by
        have hc := cut5_0035 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 9 ∈ ([171, 172, 173, 174, 175, 176, 177] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (188 : ℤ) ≤ x 10 := by
        have hc := cut5_1440 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 10 ≤ (194 : ℤ) := by
        have hc := cut5_0539 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 10 ∈ ([188, 189, 190, 191, 192, 193, 194] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (214 : ℤ) ≤ x 11 := by
        have hc := cut5_0820 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 11 ≤ (223 : ℤ) := by
        have hc := cut5_0575 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 11 ∈ ([214, 215, 216, 217, 218, 219, 220, 221, 222, 223] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (240 : ℤ) ≤ x 12 := by
        have hc := cut5_1496 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 12 ≤ (251 : ℤ) := by
        have hc := cut5_1072 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 12 ∈ ([240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (263 : ℤ) ≤ x 13 := by
        have hc := cut5_0573 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 13 ≤ (277 : ℤ) := by
        have hc := cut5_1644 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 13 ∈ ([263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (288 : ℤ) ≤ x 14 := by
        have hc := cut5_1457 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 14 ≤ (301 : ℤ) := by
        have hc := cut5_1570 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 14 ∈ ([288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (312 : ℤ) ≤ x 15 := by
        have hc := cut5_1275 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 15 ≤ (321 : ℤ) := by
        have hc := cut5_0535 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 15 ∈ ([312, 313, 314, 315, 316, 317, 318, 319, 320, 321] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (335 : ℤ) ≤ x 16 := by
        have hc := cut5_0463 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 16 ≤ (347 : ℤ) := by
        have hc := cut5_1158 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 16 ∈ ([335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (365 : ℤ) ≤ x 17 := by
        have hc := cut5_1419 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 17 ≤ (372 : ℤ) := by
        have hc := cut5_0542 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 17 ∈ ([365, 366, 367, 368, 369, 370, 371, 372] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (390 : ℤ) ≤ x 18 := by
        have hc := cut5_0574 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 18 ≤ (397 : ℤ) := by
        have hc := cut5_0543 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 18 ∈ ([390, 391, 392, 393, 394, 395, 396, 397] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (407 : ℤ) ≤ x 19 := by
        have hc := cut5_0553 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 19 ≤ (413 : ℤ) := by
        have hc := cut5_0360 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 19 ∈ ([407, 408, 409, 410, 411, 412, 413] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (427 : ℤ) ≤ x 20 := by
        have hc := cut5_0480 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 20 ≤ (438 : ℤ) := by
        have hc := cut5_1452 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 20 ∈ ([427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 21 ∈ ([454] : List ℤ)
      simp [h21]
    · have blo : (476 : ℤ) ≤ x 22 := by
        have hc := cut5_0572 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 22 ≤ (484 : ℤ) := by
        have hc := cut5_0984 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 22 ∈ ([476, 477, 478, 479, 480, 481, 482, 483, 484] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (505 : ℤ) ≤ x 23 := by
        have hc := cut5_1091 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 23 ≤ (518 : ℤ) := by
        have hc := cut5_1336 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 23 ∈ ([505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (544 : ℤ) ≤ x 24 := by
        have hc := cut5_0234 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 24 ≤ (555 : ℤ) := by
        have hc := cut5_1338 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 24 ∈ ([544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 25 ∈ ([570] : List ℤ)
      simp [h25]
    · change x 26 ∈ ([578] : List ℤ)
      simp [h26]
    · change x 27 ∈ ([583] : List ℤ)
      simp [h27]
    · change x 28 ∈ ([585] : List ℤ)
      simp [h28]
  exact replay_136_454_0000 x h hf

end LeapsInBounds.Proofs.Golomb586Case5Direct
