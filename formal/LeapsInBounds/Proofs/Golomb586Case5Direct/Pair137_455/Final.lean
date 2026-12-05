/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts000
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts007
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts008
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts009
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts015
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts017
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts022
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts026
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts027
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts038
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts040
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts043
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts044
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts048
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts055
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts062
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts066
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts071
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts072
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts075
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts076
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts078
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts079
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair137_455.Replay000
import Mathlib.Tactic.FinCases

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem close_137_455 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h7 : x 7 = 137) (h21 : x 21 = 455) (h25 : x 25 = 570) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have hf : Fits x dom_137_455_0000 := by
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
    · have blo : (35 : ℤ) ≤ x 4 := by
        have hc := cut5_0341 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 4 ≤ (41 : ℤ) := by
        have hc := cut5_0452 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 4 ∈ ([35, 36, 37, 38, 39, 40, 41] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (71 : ℤ) ≤ x 5 := by
        have hc := cut5_0161 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 5 ≤ (81 : ℤ) := by
        have hc := cut5_1585 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 5 ∈ ([71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (101 : ℤ) ≤ x 6 := by
        have hc := cut5_1333 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 6 ≤ (107 : ℤ) := by
        have hc := cut5_0159 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 6 ∈ ([101, 102, 103, 104, 105, 106, 107] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 7 ∈ ([137] : List ℤ)
      simp [h7]
    · have blo : (148 : ℤ) ≤ x 8 := by
        have hc := cut5_0000 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 8 ≤ (157 : ℤ) := by
        have hc := cut5_0454 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 8 ∈ ([148, 149, 150, 151, 152, 153, 154, 155, 156, 157] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (171 : ℤ) ≤ x 9 := by
        have hc := cut5_0973 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 9 ≤ (176 : ℤ) := by
        have hc := cut5_0340 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 9 ∈ ([171, 172, 173, 174, 175, 176] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (190 : ℤ) ≤ x 10 := by
        have hc := cut5_1434 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 10 ≤ (193 : ℤ) := by
        have hc := cut5_0539 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 10 ∈ ([190, 191, 192, 193] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (217 : ℤ) ≤ x 11 := by
        have hc := cut5_0160 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 11 ≤ (222 : ℤ) := by
        have hc := cut5_0807 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 11 ∈ ([217, 218, 219, 220, 221, 222] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (244 : ℤ) ≤ x 12 := by
        have hc := cut5_0882 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 12 ≤ (251 : ℤ) := by
        have hc := cut5_1519 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 12 ∈ ([244, 245, 246, 247, 248, 249, 250, 251] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (266 : ℤ) ≤ x 13 := by
        have hc := cut5_0885 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 13 ≤ (276 : ℤ) := by
        have hc := cut5_1433 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 13 ∈ ([266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (293 : ℤ) ≤ x 14 := by
        have hc := cut5_0871 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 14 ≤ (299 : ℤ) := by
        have hc := cut5_0872 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 14 ∈ ([293, 294, 295, 296, 297, 298, 299] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (315 : ℤ) ≤ x 15 := by
        have hc := cut5_0870 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 15 ≤ (319 : ℤ) := by
        have hc := cut5_0534 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 15 ∈ ([315, 316, 317, 318, 319] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (336 : ℤ) ≤ x 16 := by
        have hc := cut5_1253 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 16 ≤ (347 : ℤ) := by
        have hc := cut5_0808 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 16 ∈ ([336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (368 : ℤ) ≤ x 17 := by
        have hc := cut5_1526 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 17 ≤ (371 : ℤ) := by
        have hc := cut5_0542 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 17 ∈ ([368, 369, 370, 371] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (392 : ℤ) ≤ x 18 := by
        have hc := cut5_0886 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 18 ≤ (396 : ℤ) := by
        have hc := cut5_1560 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 18 ∈ ([392, 393, 394, 395, 396] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (407 : ℤ) ≤ x 19 := by
        have hc := cut5_0553 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 19 ≤ (413 : ℤ) := by
        have hc := cut5_0434 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 19 ∈ ([407, 408, 409, 410, 411, 412, 413] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (428 : ℤ) ≤ x 20 := by
        have hc := cut5_0001 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 20 ≤ (438 : ℤ) := by
        have hc := cut5_1455 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 20 ∈ ([428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 21 ∈ ([455] : List ℤ)
      simp [h21]
    · have blo : (478 : ℤ) ≤ x 22 := by
        have hc := cut5_0522 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 22 ≤ (483 : ℤ) := by
        have hc := cut5_0319 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 22 ∈ ([478, 479, 480, 481, 482, 483] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (507 : ℤ) ≤ x 23 := by
        have hc := cut5_0779 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 23 ≤ (517 : ℤ) := by
        have hc := cut5_0195 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 23 ∈ ([507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (548 : ℤ) ≤ x 24 := by
        have hc := cut5_1108 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 24 ≤ (553 : ℤ) := by
        have hc := cut5_0868 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 24 ∈ ([548, 549, 550, 551, 552, 553] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 25 ∈ ([570] : List ℤ)
      simp [h25]
    · change x 26 ∈ ([578] : List ℤ)
      simp [h26]
    · change x 27 ∈ ([583] : List ℤ)
      simp [h27]
    · change x 28 ∈ ([585] : List ℤ)
      simp [h28]
  exact replay_137_455_0000 x h hf

end LeapsInBounds.Proofs.Golomb586Case5Direct
