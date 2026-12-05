/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts000
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts003
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts010
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts021
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts025
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts029
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts030
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts033
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts034
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts042
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts043
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts044
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Cuts048
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair136_458.Replay000
import Mathlib.Tactic.FinCases

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

theorem close_136_458 (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 10) (h7 : x 7 = 136) (h21 : x 21 = 458) (h25 : x 25 = 570) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have hf : Fits x dom_136_458_0000 := by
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
    · have blo : (36 : ℤ) ≤ x 4 := by
        have hc := cut5_0866 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 4 ≤ (40 : ℤ) := by
        have hc := cut5_0976 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 4 ∈ ([36, 37, 38, 39, 40] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (76 : ℤ) ≤ x 5 := by
        have hc := cut5_0077 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 5 ≤ (79 : ℤ) := by
        have hc := cut5_0898 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 5 ∈ ([76, 77, 78, 79] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (102 : ℤ) ≤ x 6 := by
        have hc := cut5_0867 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 6 ≤ (107 : ℤ) := by
        have hc := cut5_0069 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 6 ∈ ([102, 103, 104, 105, 106, 107] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 7 ∈ ([136] : List ℤ)
      simp [h7]
    · have blo : (147 : ℤ) ≤ x 8 := by
        have hc := cut5_0000 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 8 ≤ (156 : ℤ) := by
        have hc := cut5_0896 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 8 ∈ ([147, 148, 149, 150, 151, 152, 153, 154, 155, 156] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (169 : ℤ) ≤ x 9 := by
        have hc := cut5_0439 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 9 ≤ (172 : ℤ) := by
        have hc := cut5_0201 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 9 ∈ ([169, 170, 171, 172] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (193 : ℤ) ≤ x 10 := by
        have hc := cut5_0878 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 10 ≤ (195 : ℤ) := by
        have hc := cut5_0858 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 10 ∈ ([193, 194, 195] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (219 : ℤ) ≤ x 11 := by
        have hc := cut5_0691 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 11 ≤ (220 : ℤ) := by
        have hc := cut5_0861 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 11 ∈ ([219, 220] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (245 : ℤ) ≤ x 12 := by
        have hc := cut5_0855 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 12 ≤ (252 : ℤ) := by
        have hc := cut5_0516 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 12 ∈ ([245, 246, 247, 248, 249, 250, 251, 252] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (266 : ℤ) ≤ x 13 := by
        have hc := cut5_0678 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 13 ≤ (277 : ℤ) := by
        have hc := cut5_0514 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 13 ∈ ([266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (294 : ℤ) ≤ x 14 := by
        have hc := cut5_0853 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 14 ≤ (300 : ℤ) := by
        have hc := cut5_0200 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 14 ∈ ([294, 295, 296, 297, 298, 299, 300] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (315 : ℤ) ≤ x 15 := by
        have hc := cut5_0595 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 15 ≤ (324 : ℤ) := by
        have hc := cut5_0856 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 15 ∈ ([315, 316, 317, 318, 319, 320, 321, 322, 323, 324] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (337 : ℤ) ≤ x 16 := by
        have hc := cut5_0594 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 16 ≤ (349 : ℤ) := by
        have hc := cut5_0862 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 16 ∈ ([337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (371 : ℤ) ≤ x 17 := by
        have hc := cut5_0876 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 17 ≤ (373 : ℤ) := by
        have hc := cut5_0857 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 17 ∈ ([371, 372, 373] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (394 : ℤ) ≤ x 18 := by
        have hc := cut5_0889 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 18 ≤ (397 : ℤ) := by
        have hc := cut5_0860 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 18 ∈ ([394, 395, 396, 397] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (408 : ℤ) ≤ x 19 := by
        have hc := cut5_0690 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 19 ≤ (412 : ℤ) := by
        have hc := cut5_0854 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 19 ∈ ([408, 409, 410, 411, 412] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (430 : ℤ) ≤ x 20 := by
        have hc := cut5_0002 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 20 ≤ (439 : ℤ) := by
        have hc := cut5_0895 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 20 ∈ ([430, 431, 432, 433, 434, 435, 436, 437, 438, 439] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 21 ∈ ([458] : List ℤ)
      simp [h21]
    · have blo : (480 : ℤ) ≤ x 22 := by
        have hc := cut5_0873 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 22 ≤ (485 : ℤ) := by
        have hc := cut5_0071 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 22 ∈ ([480, 481, 482, 483, 484, 485] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (512 : ℤ) ≤ x 23 := by
        have hc := cut5_0608 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 23 ≤ (515 : ℤ) := by
        have hc := cut5_0212 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 23 ∈ ([512, 513, 514, 515] : List ℤ)
      simp [List.mem_cons] <;> omega
    · have blo : (550 : ℤ) ≤ x 24 := by
        have hc := cut5_0877 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      have bhi : x 24 ≤ (554 : ℤ) := by
        have hc := cut5_0859 x h
        simp only [h0, h1, h2, h3, h7, h21, h25, h26, h27, h28] at hc <;> omega
      change x 24 ∈ ([550, 551, 552, 553, 554] : List ℤ)
      simp [List.mem_cons] <;> omega
    · change x 25 ∈ ([570] : List ℤ)
      simp [h25]
    · change x 26 ∈ ([578] : List ℤ)
      simp [h26]
    · change x 27 ∈ ([583] : List ℤ)
      simp [h27]
    · change x 28 ∈ ([585] : List ℤ)
      simp [h28]
  exact replay_136_458_0000 x h hf

end LeapsInBounds.Proofs.Golomb586Case5Direct
