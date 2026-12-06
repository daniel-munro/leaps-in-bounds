/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case5Direct.DomainCore
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair134_456.Replay001
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair134_456.Replay002
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair134_456.Replay003
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair134_456.Replay004
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair134_456.Replay005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair134_456.Replay006
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair134_456.Replay007
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair134_456.Replay008

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

@[expose] def dom_134_456_0267 : Domains := [[0],
   [1],
   [4],
   [10],
   [27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47],
   [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84],
   [98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113],
   [134],
   [145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162],
   [167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179],
   [184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202],
   [208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229],
   [236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257],
   [260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280],
   [282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304],
   [306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327],
   [329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351],
   [356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377],
   [384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401],
   [404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417],
   [423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440],
   [456],
   [472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486],
   [501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521],
   [540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559],
   [570],
   [578],
   [583],
   [585]]
@[expose] def groups_134_456_0267 : List Group := [⟨5, none, [(67, [5287]), (69, [70823]), (72, [103591])]⟩,
    ⟨8, none, [(147, [255259]), (149, [255260])]⟩,
    ⟨11, none, [(228, [11637])]⟩,
    ⟨12, none, [(248, [251289]), (256, [251290])]⟩,
    ⟨13, none, [(261, [251323]), (263, [251324]), (264, [72941]), (267, [40173]), (268, [7405])]⟩,
    ⟨14, none, [(285, [14809]), (287, [80345]), (289, [14810]), (290, [113113]), (291, [80346]), (292, [47579]), (293, [47580]), (294, [113114]), (295, [244181])]⟩,
    ⟨15, none, [(322, [15605]), (323, [48373]), (326, [81141]), (327, [513724])]⟩,
    ⟨16, none, [(329, [546491]), (332, [114933]), (334, [546490]), (342, [546489])]⟩,
    ⟨17, none, [(356, [247354])]⟩,
    ⟨20, none, [(436, [20729]), (437, [53497]), (440, [86265])]⟩,
    ⟨23, none, [(513, [712441]), (517, [712442])]⟩,
    ⟨24, none, [(555, [812860]), (557, [812859])]⟩]
@[expose] def after_134_456_0267 : Domains := [[0],
   [1],
   [4],
   [10],
   [27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47],
   [64, 65, 66, 68, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84],
   [98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113],
   [134],
   [145, 146, 148, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162],
   [167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179],
   [184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202],
   [208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 229],
   [236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 249, 250, 251, 252, 253, 254, 255, 257],
   [260, 262, 265, 266, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280],
   [282, 283, 284, 286, 288, 296, 297, 298, 299, 300, 301, 302, 303, 304],
   [306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 324, 325],
   [330, 331, 333, 335, 336, 337, 338, 339, 340, 341, 343, 344, 345, 346, 347, 348, 349, 350, 351],
   [357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377],
   [384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401],
   [404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417],
   [423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 438, 439],
   [456],
   [472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486],
   [501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 514, 515, 516, 518, 519, 520, 521],
   [540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 556, 558, 559],
   [570],
   [578],
   [583],
   [585]]

theorem replay_134_456_0267 (x : Coord) (h : Valid x) (hf : Fits x dom_134_456_0267) : False := by
  have hafter : Fits x after_134_456_0267 :=
    applyGroups_sound h hf (by decide : applyGroups dom_134_456_0267 groups_134_456_0267 = some after_134_456_0267)
  have hm := hafter.2 (9 : Fin 29)
  change x 9 ∈ ([167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179] : List ℤ) at hm
  have hc : x 9 = 167 ∨ x 9 = 168 ∨ x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 ∨ x 9 = 176 ∨ x 9 = 177 ∨ x 9 = 178 ∨ x 9 = 179 := by simpa using hm
  rcases hc with hv | hv | hv | hv | hv | hv | hv | hv | hv | hv | hv | hv | hv
  · have hfit : Fits x (domSet after_134_456_0267 9 [167]) := fits_single hafter hv
    have heq : domSet after_134_456_0267 9 [167] = dom_134_456_0037 := by decide
    rw [heq] at hfit
    exact replay_134_456_0037 x h hfit
  · have hfit : Fits x (domSet after_134_456_0267 9 [168]) := fits_single hafter hv
    have heq : domSet after_134_456_0267 9 [168] = dom_134_456_0070 := by decide
    rw [heq] at hfit
    exact replay_134_456_0070 x h hfit
  · have hfit : Fits x (domSet after_134_456_0267 9 [169]) := fits_single hafter hv
    have heq : domSet after_134_456_0267 9 [169] = dom_134_456_0086 := by decide
    rw [heq] at hfit
    exact replay_134_456_0086 x h hfit
  · have hfit : Fits x (domSet after_134_456_0267 9 [170]) := fits_single hafter hv
    have heq : domSet after_134_456_0267 9 [170] = dom_134_456_0104 := by decide
    rw [heq] at hfit
    exact replay_134_456_0104 x h hfit
  · have hfit : Fits x (domSet after_134_456_0267 9 [171]) := fits_single hafter hv
    have heq : domSet after_134_456_0267 9 [171] = dom_134_456_0135 := by decide
    rw [heq] at hfit
    exact replay_134_456_0135 x h hfit
  · have hfit : Fits x (domSet after_134_456_0267 9 [172]) := fits_single hafter hv
    have heq : domSet after_134_456_0267 9 [172] = dom_134_456_0161 := by decide
    rw [heq] at hfit
    exact replay_134_456_0161 x h hfit
  · have hfit : Fits x (domSet after_134_456_0267 9 [173]) := fits_single hafter hv
    have heq : domSet after_134_456_0267 9 [173] = dom_134_456_0175 := by decide
    rw [heq] at hfit
    exact replay_134_456_0175 x h hfit
  · have hfit : Fits x (domSet after_134_456_0267 9 [174]) := fits_single hafter hv
    have heq : domSet after_134_456_0267 9 [174] = dom_134_456_0182 := by decide
    rw [heq] at hfit
    exact replay_134_456_0182 x h hfit
  · have hfit : Fits x (domSet after_134_456_0267 9 [175]) := fits_single hafter hv
    have heq : domSet after_134_456_0267 9 [175] = dom_134_456_0193 := by decide
    rw [heq] at hfit
    exact replay_134_456_0193 x h hfit
  · have hfit : Fits x (domSet after_134_456_0267 9 [176]) := fits_single hafter hv
    have heq : domSet after_134_456_0267 9 [176] = dom_134_456_0202 := by decide
    rw [heq] at hfit
    exact replay_134_456_0202 x h hfit
  · have hfit : Fits x (domSet after_134_456_0267 9 [177]) := fits_single hafter hv
    have heq : domSet after_134_456_0267 9 [177] = dom_134_456_0221 := by decide
    rw [heq] at hfit
    exact replay_134_456_0221 x h hfit
  · have hfit : Fits x (domSet after_134_456_0267 9 [178]) := fits_single hafter hv
    have heq : domSet after_134_456_0267 9 [178] = dom_134_456_0236 := by decide
    rw [heq] at hfit
    exact replay_134_456_0236 x h hfit
  · have hfit : Fits x (domSet after_134_456_0267 9 [179]) := fits_single hafter hv
    have heq : domSet after_134_456_0267 9 [179] = dom_134_456_0266 := by decide
    rw [heq] at hfit
    exact replay_134_456_0266 x h hfit


end LeapsInBounds.Proofs.Golomb586Case5Direct
