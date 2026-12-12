/- Verification-only candidate; local Lean compilation and axiom audit required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case5Direct.DomainCore

public section
namespace LeapsInBounds.Proofs.Golomb586Case5Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option linter.unusedVariables false

@[expose] def dom_132_462_0000 : Domains := [[0],
   [1],
   [4],
   [10],
   [31, 32, 33, 34, 35, 36],
   [74, 75],
   [98, 99, 100, 101, 102, 103, 104, 105, 106],
   [132],
   [145, 146, 147, 148, 149, 150, 151, 152, 153],
   [165, 166, 167, 168, 169],
   [190, 191, 192, 193, 194],
   [216, 217],
   [242, 243, 244, 245, 246, 247, 248, 249, 250],
   [265, 266, 267, 268, 269, 270, 271, 272, 273, 274],
   [292, 293, 294, 295, 296, 297, 298, 299],
   [311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323],
   [337, 338, 339, 340, 341, 342, 343, 344],
   [367, 368, 369, 370, 371, 372, 373, 374],
   [392, 393, 394],
   [411, 412, 413, 414, 415],
   [429, 430, 431, 432, 433, 434, 435, 436, 437],
   [462],
   [477, 478, 479, 480, 481, 482, 483, 484, 485, 486],
   [512, 513],
   [547, 548, 549, 550, 551, 552],
   [570],
   [578],
   [583],
   [585]]
@[expose] def cert_132_462_0000 : Cert := (.empty [⟨8, none, [(145, [255259]), (147, [255260])]⟩,
    ⟨12, none, [(248, [251290])]⟩,
    ⟨14, none, [(292, [47579]), (293, [47580]), (294, [113114]), (297, [244181])]⟩,
    ⟨16, none, [(339, [546492]), (340, [114933]), (341, [546491])]⟩,
    ⟨22, none, [(477, [714460])]⟩,
    ⟨4, (some 24), [(35, [90266, 24731, 57499, 24732, 57500, 90267]), (36, [24731, 57499, 24732, 57500, 90267, 123034])]⟩,
    ⟨5, (some 23), [(74, [56508, 89275]), (75, [89275, 122042])]⟩] 5)

theorem replay_132_462_0000 (x : Coord) (h : Valid x) (hf : Fits x dom_132_462_0000) : False := by
  exact checkTree_sound 29 h hf (by decide : checkTree 29 dom_132_462_0000 cert_132_462_0000 = true)


end LeapsInBounds.Proofs.Golomb586Case5Direct
