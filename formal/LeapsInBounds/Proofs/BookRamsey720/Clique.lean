module

public import LeapsInBounds.Proofs.BookRamsey720.Classes

@[expose] public section

/-!
# The red graph is free of four-cliques
-/

namespace LeapsInBounds.Proofs.BookRamsey720

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {i j : V}

variable (h : Avoiding 6 19 A)
include h

open LeapsInBounds.Proofs.BookRamseyRow4 in
/-- The four-vertex count from BookRamseyRow4.k4_sum, now with page cap six. -/
theorem no_four {a c d e : V} (hac : A a c = 1) (had : A a d = 1) (hae : A a e = 1)
    (hcd : A c d = 1) (hce : A c e = 1) (hde : A d e = 1) :
    False := by
  have ne : ∀ {u v : V}, A u v = 1 → u ≠ v := fun huv e => by rw [e, h.loopless] at huv; norm_num at huv
  have g0 : ∀ w, 0 ≤ k4g A a c d e w := by
    intro w
    simp only [k4g]
    rcases h.binary a w with e1 | e1 <;> rcases h.binary c w with e2 | e2 <;>
      rcases h.binary d w with e3 | e3 <;> rcases h.binary e w with e4 | e4 <;>
      rw [e1, e2, e3, e4] <;> norm_num
  have hca : A c a = 1 := by rw [h.symm]; exact hac
  have hda : A d a = 1 := by rw [h.symm]; exact had
  have hea : A e a = 1 := by rw [h.symm]; exact hae
  have hdc : A d c = 1 := by rw [h.symm]; exact hcd
  have hec : A e c = 1 := by rw [h.symm]; exact hce
  have hed : A e d = 1 := by rw [h.symm]; exact hde
  have ga : k4g A a c d e a = 1 := by simp only [k4g, h.loopless, hca, hda, hea]; norm_num
  have gc : k4g A a c d e c = 1 := by simp only [k4g, h.loopless, hac, hdc, hec]; norm_num
  have gd : k4g A a c d e d = 1 := by simp only [k4g, h.loopless, had, hcd, hed]; norm_num
  have ge : k4g A a c d e e = 1 := by simp only [k4g, h.loopless, hae, hce, hde]; norm_num
  have ac := ne hac; have ad := ne had; have ae := ne hae; have cd := ne hcd; have ce := ne hce; have de := ne hde
  have four : (4 : ℤ) ≤ ∑ w, k4g A a c d e w := by
    have sub : ({a, c, d, e} : Finset (V)) ⊆ univ := subset_univ _
    have := sum_le_sum_of_subset_of_nonneg sub (fun w _ _ => g0 w)
    rw [sum_insert (by simp [ac, ad, ae]), sum_insert (by simp [cd, ce]), sum_insert (by simp [de]),
      sum_singleton, ga, gc, gd, ge] at this
    linarith
  have expand : ∑ w, k4g A a c d e w = 55 + (cX A a c + cX A a d + cX A a e + cX A c d + cX A c e + cX A d e) -
      (deg A a + deg A c + deg A d + deg A e) := by
    simp only [k4g, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, cX, deg]
    norm_num
  have c1 := h.red_cap a c hac; have c2 := h.red_cap a d had; have c3 := h.red_cap a e hae
  have c4 := h.red_cap c d hcd; have c5 := h.red_cap c e hce; have c6 := h.red_cap d e hde
  rw [common_eq_cX h] at c1 c2 c3 c4 c5 c6
  have := levels h a
  have := levels h c
  have := levels h d
  have := levels h e
  omega

end LeapsInBounds.Proofs.BookRamsey720
