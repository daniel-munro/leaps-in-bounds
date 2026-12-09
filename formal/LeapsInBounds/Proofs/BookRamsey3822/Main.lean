module

public import LeapsInBounds.Proofs.BookRamsey3822.Split
public import LeapsInBounds.Proofs.BookRamsey3822.LayerB1
public import LeapsInBounds.Proofs.BookRamseyGen.StreamB

/-! # R(B_3, B_8) <= 22

Every degree histogram of a colouring of `K_22` without a red `B_3` and without a blue `B_8` lies in the window
`3, …, 16` and passes the deficit budget and its parity (`windowCheck`, `allE_spec`). The enumeration of these
37794 histograms (`split_ok`) closes each one by the weighted count of red triangles (layer A, `closeA_sound`) or
lists it for the counting certificates; the listed ones are closed by merged Farkas leaves with the two
structural filters (layer B, `noB`; 471 multiplier vectors on 183 row templates).

The weighted triangle count is the technique of tre1d's proofs of `R(B_4, B_9) ≤ 27` and `R(B_3, B_9) ≤ 25`
(leaps-in-bounds pull requests 220 and 223); the counting certificates follow pull request 334 (tre1d,
`R(B_6, B_11) ≤ 35`): degree profiles, vertex states and integer certificates over vertex, pair and triple counts.
The checker and its soundness proof are in `LeapsInBounds.Proofs.BookRamseyGen`. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey3822
open LeapsInBounds.Proofs.BookRamseyGen

/-- `R(B_3, B_8) <= 22`. -/
theorem upper : LeapsInBounds.BookRamsey.UpperBound 3 8 22 :=
  upper_of_split vals psN ks cms 7 bud tabA tabB (by decide +kernel) (by decide) split_ok noB

end LeapsInBounds.Proofs.BookRamsey3822
