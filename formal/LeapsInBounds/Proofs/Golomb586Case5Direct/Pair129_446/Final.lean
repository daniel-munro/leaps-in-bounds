/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts000
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts001
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts002
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts014
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts019
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts023
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts024
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts025
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts027
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts028
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts045
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts046
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts053
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts058
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts062
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts064
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts067
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts070
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts071
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts073
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts080
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair129_446.Replay000
import Mathlib.Tactic.FinCases

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem close_129_446 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h7 : x 7 = 129) (h21 : x 21 = 446) (h25 : x 25 = 570) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have hf : Fits x dom_129_446_0000 := by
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
        have hc := cut5_0384 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 4 ≤ (37 : ℤ) := by
        have hc := cut5_0455 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 4 ∈ ([29, 30, 31, 32, 33, 34, 35, 36, 37] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (66 : ℤ) ≤ x 5 := by
        have hc := cut5_1110 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 5 ≤ (76 : ℤ) := by
        have hc := cut5_1176 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 5 ∈ ([66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (100 : ℤ) ≤ x 6 := by
        have hc := cut5_1175 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 6 ≤ (105 : ℤ) := by
        have hc := cut5_0578 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 6 ∈ ([100, 101, 102, 103, 104, 105] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 7 ∈ ([129] : List ℤ)
      simp [h7]
    · have blo : (148 : ℤ) ≤ x 8 := by
        have hc := cut5_1435 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 8 ≤ (155 : ℤ) := by
        have hc := cut5_0504 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 8 ∈ ([148, 149, 150, 151, 152, 153, 154, 155] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (172 : ℤ) ≤ x 9 := by
        have hc := cut5_1063 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 9 ≤ (176 : ℤ) := by
        have hc := cut5_0932 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 9 ∈ ([172, 173, 174, 175, 176] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (187 : ℤ) ≤ x 10 := by
        have hc := cut5_1612 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 10 ≤ (191 : ℤ) := by
        have hc := cut5_0582 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 10 ∈ ([187, 188, 189, 190, 191] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (211 : ℤ) ≤ x 11 := by
        have hc := cut5_1259 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 11 ≤ (215 : ℤ) := by
        have hc := cut5_1412 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 11 ∈ ([211, 212, 213, 214, 215] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (236 : ℤ) ≤ x 12 := by
        have hc := cut5_1299 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 12 ≤ (245 : ℤ) := by
        have hc := cut5_0917 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 12 ∈ ([236, 237, 238, 239, 240, 241, 242, 243, 244, 245] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (261 : ℤ) ≤ x 13 := by
        have hc := cut5_0037 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 13 ≤ (269 : ℤ) := by
        have hc := cut5_0512 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 13 ∈ ([261, 262, 263, 264, 265, 266, 267, 268, 269] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (285 : ℤ) ≤ x 14 := by
        have hc := cut5_1417 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 14 ≤ (290 : ℤ) := by
        have hc := cut5_1418 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 14 ∈ ([285, 286, 287, 288, 289, 290] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (307 : ℤ) ≤ x 15 := by
        have hc := cut5_1404 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 15 ≤ (317 : ℤ) := by
        have hc := cut5_1421 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 15 ∈ ([307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (332 : ℤ) ≤ x 16 := by
        have hc := cut5_1461 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 16 ≤ (341 : ℤ) := by
        have hc := cut5_1414 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 16 ∈ ([332, 333, 334, 335, 336, 337, 338, 339, 340, 341] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (360 : ℤ) ≤ x 17 := by
        have hc := cut5_1409 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 17 ≤ (367 : ℤ) := by
        have hc := cut5_0499 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 17 ∈ ([360, 361, 362, 363, 364, 365, 366, 367] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (388 : ℤ) ≤ x 18 := by
        have hc := cut5_0536 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 18 ≤ (392 : ℤ) := by
        have hc := cut5_1420 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 18 ∈ ([388, 389, 390, 391, 392] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (407 : ℤ) ≤ x 19 := by
        have hc := cut5_0547 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 19 ≤ (411 : ℤ) := by
        have hc := cut5_1352 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 19 ∈ ([407, 408, 409, 410, 411] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (428 : ℤ) ≤ x 20 := by
        have hc := cut5_0921 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 20 ≤ (435 : ℤ) := by
        have hc := cut5_0010 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 20 ∈ ([428, 429, 430, 431, 432, 433, 434, 435] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 21 ∈ ([446] : List ℤ)
      simp [h21]
    · have blo : (475 : ℤ) ≤ x 22 := by
        have hc := cut5_1415 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 22 ≤ (482 : ℤ) := by
        have hc := cut5_0290 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 22 ∈ ([475, 476, 477, 478, 479, 480, 481, 482] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (500 : ℤ) ≤ x 23 := by
        have hc := cut5_0475 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 23 ≤ (511 : ℤ) := by
        have hc := cut5_0050 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 23 ∈ ([500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (541 : ℤ) ≤ x 24 := by
        have hc := cut5_0911 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 24 ≤ (549 : ℤ) := by
        have hc := cut5_0054 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 24 ∈ ([541, 542, 543, 544, 545, 546, 547, 548, 549] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 25 ∈ ([570] : List ℤ)
      simp [h25]
    · change x 26 ∈ ([578] : List ℤ)
      simp [h26]
    · change x 27 ∈ ([583] : List ℤ)
      simp [h27]
    · change x 28 ∈ ([585] : List ℤ)
      simp [h28]
  exact replay_129_446_0000 x h hf

end LeapsInBounds.Proofs.Golomb586Case5Direct
