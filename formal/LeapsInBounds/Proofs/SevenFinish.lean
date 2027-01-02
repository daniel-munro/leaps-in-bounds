import LeapsInBounds.Proofs.SevenNoFork
import LeapsInBounds.Proofs.SevenForty

namespace LeapsInBounds.Proofs.Seven
open Finset SimpleGraph
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

/- Portions adapted from small-ramsey-lean, commit 8b95565298eb8dc503310ae7ba4ee92bc1373f85.
MIT License

Copyright (c) 2026 Mayank Kejriwal

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

The MIT licence above does not cover the third-party graph files in
witnesses/exoo and witnesses/alphaevolve; see the README.
-/


open GY GY.R37

theorem upper_of_check (check : pool12.all excludes = true) : LeapsInBounds.Ramsey.UpperBound 3 7 23 := by
  intro G
  classical
  by_contra hcon
  have h3 : G.CliqueFree 3 := by
    by_contra h; exact hcon (Or.inl h)
  have h7 : Gᶜ.CliqueFree 7 := by
    by_contra h; exact hcon (Or.inr h)
  have hT : Tri G := fun a b c hab hac hbc =>
    (exists_triangle_iff.2 ⟨a, b, c, hab, hac, hbc⟩) h3
  have hI : IndepLt G (Finset.univ : Finset (Fin 23)) 7 := by
    intro I _ hInd
    by_contra hlt
    obtain ⟨T, hTI, hTc⟩ := Finset.exists_subset_card_eq (show 7 ≤ I.card by omega)
    refine h7 T ⟨?_, hTc⟩
    intro a ha b hb hab
    rw [compl_adj]
    exact ⟨hab, hInd a (hTI (Finset.mem_coe.1 ha)) b (hTI (Finset.mem_coe.1 hb))⟩
  have hS : (Finset.univ : Finset (Fin 23)).card = 23 := by simp
  have hreg := regular forty_edges hT hS hI
  have h8 := eight_dvd hT Finset.univ Fin.val Fin.val_injective
  rw [Finset.sum_congr rfl (fun p hp => twenty_eight check hT hS hI hreg hp),
    Finset.sum_const,smul_eq_mul,hS] at h8
  exact (by decide : ¬ 8 ∣ 23*28) h8

/-- The second hypothesis of RamseyR37 in small-ramsey-lean. -/
def GY.R37.LemmasGY : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Tri G →
    ∀ S : Finset V, S.card = 23 → IndepLt G S 7 → (∀ x ∈ S, dS G S x = 6) →
      ∀ p ∈ S, 4 ≤ ((nonN G S p).filter (fun q => (link G S p q).card = 3)).card

/-- A corollary by nonexistence, not an independent proof of the three lemmas. -/
theorem lemmas_of_upper (h : LeapsInBounds.Ramsey.UpperBound 3 7 23) : GY.R37.LemmasGY := by
  intro V de G da tr S size hi
  have hlt := card_lt_of_ramsey tr h hi
  omega

end LeapsInBounds.Proofs.Seven
