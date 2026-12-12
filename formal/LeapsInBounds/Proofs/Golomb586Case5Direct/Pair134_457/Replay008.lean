/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case5Direct.DomainCore
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair134_457.Replay001
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair134_457.Replay002
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair134_457.Replay003
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair134_457.Replay004
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair134_457.Replay005
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair134_457.Replay006
public import LeapsInBounds.Proofs.Golomb586Case5Direct.Pair134_457.Replay007

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

@[expose] def dom_134_457_0240 : Domains := [[0],
   [1],
   [4],
   [10],
   [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46],
   [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83],
   [98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112],
   [134],
   [145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162],
   [167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178],
   [184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201],
   [209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227],
   [236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257],
   [261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280],
   [282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304],
   [307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327],
   [329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351],
   [358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377],
   [385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401],
   [405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418],
   [423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440],
   [457],
   [473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486],
   [502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521],
   [541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559],
   [570],
   [578],
   [583],
   [585]]
@[expose] def groups_134_457_0240 : List Group := [⟨5, none, [(67, [5287]), (69, [70823]), (72, [103591])]⟩,
    ⟨8, none, [(147, [255259]), (149, [255260])]⟩,
    ⟨12, none, [(247, [251289]), (255, [251290])]⟩,
    ⟨13, none, [(262, [251324]), (264, [72941]), (267, [40173]), (268, [7405])]⟩,
    ⟨14, none, [(285, [14809]), (287, [80345]), (289, [14810]), (290, [113113]), (291, [80346]), (292, [47579]), (293, [47580]), (294, [113114])]⟩,
    ⟨15, none, [(323, [15605]), (324, [48373]), (327, [81141])]⟩,
    ⟨16, none, [(329, [546492]), (331, [546491]), (333, [114933]), (336, [546490]), (344, [546489])]⟩,
    ⟨20, none, [(436, [20729]), (437, [53497]), (440, [86265])]⟩,
    ⟨23, none, [(520, [712443]), (521, [712444])]⟩,
    ⟨24, none, [(555, [812860]), (557, [812859])]⟩]
@[expose] def after_134_457_0240 : Domains := [[0],
   [1],
   [4],
   [10],
   [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46],
   [64, 65, 66, 68, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83],
   [98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112],
   [134],
   [145, 146, 148, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162],
   [167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178],
   [184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201],
   [209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227],
   [236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 248, 249, 250, 251, 252, 253, 254, 256, 257],
   [261, 263, 265, 266, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280],
   [282, 283, 284, 286, 288, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304],
   [307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 325, 326],
   [330, 332, 334, 335, 337, 338, 339, 340, 341, 342, 343, 345, 346, 347, 348, 349, 350, 351],
   [358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377],
   [385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401],
   [405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418],
   [423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 438, 439],
   [457],
   [473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486],
   [502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519],
   [541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 556, 558, 559],
   [570],
   [578],
   [583],
   [585]]

theorem replay_134_457_0240 (x : Coord) (h : Valid x) (hf : Fits x dom_134_457_0240) : False := by
  have hafter : Fits x after_134_457_0240 :=
    applyGroups_sound h hf (by decide : applyGroups dom_134_457_0240 groups_134_457_0240 = some after_134_457_0240)
  have hm := hafter.2 (9 : Fin 29)
  change x 9 ∈ ([167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178] : List ℤ) at hm
  have hc : x 9 = 167 ∨ x 9 = 168 ∨ x 9 = 169 ∨ x 9 = 170 ∨ x 9 = 171 ∨ x 9 = 172 ∨ x 9 = 173 ∨ x 9 = 174 ∨ x 9 = 175 ∨ x 9 = 176 ∨ x 9 = 177 ∨ x 9 = 178 := by simpa using hm
  rcases hc with hv | hv | hv | hv | hv | hv | hv | hv | hv | hv | hv | hv
  · have hfit : Fits x (domSet after_134_457_0240 9 [167]) := fits_single hafter hv
    have heq : domSet after_134_457_0240 9 [167] = dom_134_457_0040 := by decide
    rw [heq] at hfit
    exact replay_134_457_0040 x h hfit
  · have hfit : Fits x (domSet after_134_457_0240 9 [168]) := fits_single hafter hv
    have heq : domSet after_134_457_0240 9 [168] = dom_134_457_0066 := by decide
    rw [heq] at hfit
    exact replay_134_457_0066 x h hfit
  · have hfit : Fits x (domSet after_134_457_0240 9 [169]) := fits_single hafter hv
    have heq : domSet after_134_457_0240 9 [169] = dom_134_457_0083 := by decide
    rw [heq] at hfit
    exact replay_134_457_0083 x h hfit
  · have hfit : Fits x (domSet after_134_457_0240 9 [170]) := fits_single hafter hv
    have heq : domSet after_134_457_0240 9 [170] = dom_134_457_0111 := by decide
    rw [heq] at hfit
    exact replay_134_457_0111 x h hfit
  · have hfit : Fits x (domSet after_134_457_0240 9 [171]) := fits_single hafter hv
    have heq : domSet after_134_457_0240 9 [171] = dom_134_457_0131 := by decide
    rw [heq] at hfit
    exact replay_134_457_0131 x h hfit
  · have hfit : Fits x (domSet after_134_457_0240 9 [172]) := fits_single hafter hv
    have heq : domSet after_134_457_0240 9 [172] = dom_134_457_0146 := by decide
    rw [heq] at hfit
    exact replay_134_457_0146 x h hfit
  · have hfit : Fits x (domSet after_134_457_0240 9 [173]) := fits_single hafter hv
    have heq : domSet after_134_457_0240 9 [173] = dom_134_457_0153 := by decide
    rw [heq] at hfit
    exact replay_134_457_0153 x h hfit
  · have hfit : Fits x (domSet after_134_457_0240 9 [174]) := fits_single hafter hv
    have heq : domSet after_134_457_0240 9 [174] = dom_134_457_0175 := by decide
    rw [heq] at hfit
    exact replay_134_457_0175 x h hfit
  · have hfit : Fits x (domSet after_134_457_0240 9 [175]) := fits_single hafter hv
    have heq : domSet after_134_457_0240 9 [175] = dom_134_457_0185 := by decide
    rw [heq] at hfit
    exact replay_134_457_0185 x h hfit
  · have hfit : Fits x (domSet after_134_457_0240 9 [176]) := fits_single hafter hv
    have heq : domSet after_134_457_0240 9 [176] = dom_134_457_0201 := by decide
    rw [heq] at hfit
    exact replay_134_457_0201 x h hfit
  · have hfit : Fits x (domSet after_134_457_0240 9 [177]) := fits_single hafter hv
    have heq : domSet after_134_457_0240 9 [177] = dom_134_457_0217 := by decide
    rw [heq] at hfit
    exact replay_134_457_0217 x h hfit
  · have hfit : Fits x (domSet after_134_457_0240 9 [178]) := fits_single hafter hv
    have heq : domSet after_134_457_0240 9 [178] = dom_134_457_0239 := by decide
    rw [heq] at hfit
    exact replay_134_457_0239 x h hfit


end LeapsInBounds.Proofs.Golomb586Case5Direct
