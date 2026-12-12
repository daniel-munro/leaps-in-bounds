/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts000
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts001
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts012
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts013
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts014
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts025
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts027
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts045
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts046
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts048
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts049
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts050
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts053
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts056
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts068
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts069
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts070
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts071
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts074
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts077
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts078
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts080
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair130_447.Replay000
import Mathlib.Tactic.FinCases

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem close_130_447 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h7 : x 7 = 130) (h21 : x 21 = 447) (h25 : x 25 = 570) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have hf : Fits x dom_130_447_0000 := by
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
        have hc := cut5_1600 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 4 ≤ (38 : ℤ) := by
        have hc := cut5_0916 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 4 ∈ ([28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (66 : ℤ) ≤ x 5 := by
        have hc := cut5_0969 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 5 ≤ (78 : ℤ) := by
        have hc := cut5_0933 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 5 ∈ ([66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (100 : ℤ) ≤ x 6 := by
        have hc := cut5_0985 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 6 ≤ (107 : ℤ) := by
        have hc := cut5_0288 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 6 ∈ ([100, 101, 102, 103, 104, 105, 106, 107] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 7 ∈ ([130] : List ℤ)
      simp [h7]
    · have blo : (148 : ℤ) ≤ x 8 := by
        have hc := cut5_1435 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 8 ≤ (157 : ℤ) := by
        have hc := cut5_0913 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 8 ∈ ([148, 149, 150, 151, 152, 153, 154, 155, 156, 157] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (172 : ℤ) ≤ x 9 := by
        have hc := cut5_0448 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 9 ≤ (177 : ℤ) := by
        have hc := cut5_0279 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 9 ∈ ([172, 173, 174, 175, 176, 177] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (187 : ℤ) ≤ x 10 := by
        have hc := cut5_0032 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 10 ≤ (193 : ℤ) := by
        have hc := cut5_0581 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 10 ∈ ([187, 188, 189, 190, 191, 192, 193] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (210 : ℤ) ≤ x 11 := by
        have hc := cut5_0253 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 11 ≤ (217 : ℤ) := by
        have hc := cut5_1411 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 11 ∈ ([210, 211, 212, 213, 214, 215, 216, 217] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (237 : ℤ) ≤ x 12 := by
        have hc := cut5_1065 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 12 ≤ (246 : ℤ) := by
        have hc := cut5_0517 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 12 ∈ ([237, 238, 239, 240, 241, 242, 243, 244, 245, 246] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (260 : ℤ) ≤ x 13 := by
        have hc := cut5_1491 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 13 ≤ (271 : ℤ) := by
        have hc := cut5_0511 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 13 ∈ ([260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (283 : ℤ) ≤ x 14 := by
        have hc := cut5_1122 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 14 ≤ (294 : ℤ) := by
        have hc := cut5_1416 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 14 ∈ ([283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (307 : ℤ) ≤ x 15 := by
        have hc := cut5_1551 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 15 ≤ (320 : ℤ) := by
        have hc := cut5_0580 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 15 ∈ ([307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (332 : ℤ) ≤ x 16 := by
        have hc := cut5_1398 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 16 ≤ (342 : ℤ) := by
        have hc := cut5_1375 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 16 ∈ ([332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (360 : ℤ) ≤ x 17 := by
        have hc := cut5_1408 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 17 ≤ (368 : ℤ) := by
        have hc := cut5_0498 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 17 ∈ ([360, 361, 362, 363, 364, 365, 366, 367, 368] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (386 : ℤ) ≤ x 18 := by
        have hc := cut5_0258 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 18 ≤ (393 : ℤ) := by
        have hc := cut5_1437 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 18 ∈ ([386, 387, 388, 389, 390, 391, 392, 393] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (406 : ℤ) ≤ x 19 := by
        have hc := cut5_0545 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 19 ≤ (412 : ℤ) := by
        have hc := cut5_0278 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 19 ∈ ([406, 407, 408, 409, 410, 411, 412] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (427 : ℤ) ≤ x 20 := by
        have hc := cut5_0919 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 20 ≤ (436 : ℤ) := by
        have hc := cut5_0010 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 20 ∈ ([427, 428, 429, 430, 431, 432, 433, 434, 435, 436] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 21 ∈ ([447] : List ℤ)
      simp [h21]
    · have blo : (475 : ℤ) ≤ x 22 := by
        have hc := cut5_1377 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 22 ≤ (483 : ℤ) := by
        have hc := cut5_1009 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 22 ∈ ([475, 476, 477, 478, 479, 480, 481, 482, 483] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (500 : ℤ) ≤ x 23 := by
        have hc := cut5_1509 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 23 ≤ (513 : ℤ) := by
        have hc := cut5_1018 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 23 ∈ ([500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (540 : ℤ) ≤ x 24 := by
        have hc := cut5_0909 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 24 ≤ (550 : ℤ) := by
        have hc := cut5_1577 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 24 ∈ ([540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 25 ∈ ([570] : List ℤ)
      simp [h25]
    · change x 26 ∈ ([578] : List ℤ)
      simp [h26]
    · change x 27 ∈ ([583] : List ℤ)
      simp [h27]
    · change x 28 ∈ ([585] : List ℤ)
      simp [h28]
  exact replay_130_447_0000 x h hf

end LeapsInBounds.Proofs.Golomb586Case5Direct
