module

public import LeapsInBounds.Proofs.BookRamsey719.Basic
public import LeapsInBounds.Proofs.BookRamseyRooted.Regular

@[expose] public section

/-!
# The two regular cases have irrational eigenvalues
-/

namespace LeapsInBounds.Proofs.BookRamsey719

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o : V}

open LeapsInBounds.BookRamsey LeapsInBounds.Proofs.BookRamseyRooted

private theorem irr (n : ℕ) (ns : ¬ IsSquare n) :
    Irrational (Real.sqrt (((n : ℚ) / 4 : ℚ) : ℝ)) := by
  rw [irrational_sqrt_ratCast_iff_of_nonneg (by positivity)]
  rintro ⟨r, hr⟩
  exact ns (Rat.isSquare_natCast_iff.mp ⟨2*r, by linear_combination 4*hr⟩)

def Nonregular (A : Graph) :=
   (¬ ∀ x, deg A x = 22) ∧ (¬ ∀ x, deg A x = 26)

theorem not_regular (G : SimpleGraph V) [DecidableRel G.Adj] (hr : ¬ HasBook G 7)
    (hb : ¬ HasBook Gᶜ 19) : Nonregular (graphMatrix G) := by
  have h := avoiding_graphMatrix (r:=6) (b:=18) (by decide) (by decide) G hr hb
  have d (x : V) : (G.degree x : ℤ) = deg (graphMatrix G) x := by
    rw [← card_redNeighbors h, degree_eq]
    simp [redNeighbors, graphMatrix_one_iff]
  constructor
  · intro hi
    have reg (x) : G.degree x = 22 := by exact_mod_cast (d x).trans (hi x)
    refine no_regular (l:=6) (u:=11) G hr hb reg (by decide) (by decide) (by decide)
      (by decide) (5/2) (69/4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_
    exact irr 69 (by
      rintro ⟨z, hz⟩
      rcases le_or_gt z 8 with a | a <;> nlinarith)
  · intro hi
    have reg (x) : G.degree x = 26 := by exact_mod_cast (d x).trans (hi x)
    refine no_regular (l:=6) (u:=19) G hr hb reg (by decide) (by decide) (by decide)
      (by decide) (13/2) (197/4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_
    exact irr 197 (by
      rintro ⟨z, hz⟩
      rcases le_or_gt z 14 with a | a <;> nlinarith)
end LeapsInBounds.Proofs.BookRamsey719
