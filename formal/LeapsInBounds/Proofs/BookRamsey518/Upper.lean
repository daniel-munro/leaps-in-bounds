module

public import LeapsInBounds.Proofs.BookRamsey518.Girth
public import LeapsInBounds.Proofs.BookRamsey518.Fifth

@[expose] public section

/-!
# An upper bound of 46 for the five-page and eighteen-page books
-/

namespace LeapsInBounds.Proofs.BookRamsey518

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 46
variable {A : V → V → ℤ}


variable (h : Avoiding 4 17 A)
include h

theorem core_impossible {o : V} (hk : deg A o = 18)
    (hm : ∀ i, deg A i ≤ deg A o) (cl : clear A o) : False := by
  classical
  let S := core A o
  let G : Matrix (↥S) (↥S) ℤ :=
    Matrix.of fun i j => if joined A o i j then 1 else 0
  have iff (i j : ↥S) : G i j = 1 ↔ joined A o i j := by simp [G]
  have zero (i j : ↥S) : G i j = 0 ↔ ¬joined A o i j := by simp [G]
  have reg : FourReg G := by
    constructor
    · intro i j
      have e : joined A o i j ↔ joined A o j i := ⟨flip_join h,flip_join h⟩
      simp only [G,Matrix.of_apply,e]
    · intro i
      exact (zero _ _).mpr fun e => join_ne h e rfl
    · intro i j
      by_cases e : joined A o i j
      · exact Or.inr ((iff i j).mpr e)
      · exact Or.inl ((zero i j).mpr e)
    · intro i
      have count := new_card h hk hm cl i.property
      calc
        (∑ j, G i j) = ∑ j ∈ S, if joined A o i j then (1:ℤ) else 0 :=
          S.sum_coe_sort (fun j => if joined A o i j then (1:ℤ) else 0)
        _ = 4 := by rw [sum_boole,show (S.filter (joined A o i)).card = 4 from count]; norm_num
    · intro i j k ij ik
      apply (zero _ _).mpr
      intro jk
      exact no_new_tri h hk hm cl i.property j.property k.property
        ((iff i j).mp ij) jk (flip_join h ((iff i k).mp ik))
    · intro i j k l ij kl ik jk il jl
      exact no_new_sq h hk hm cl i.property k.property j.property l.property
        (fun e => ij (Subtype.ext e)) (fun e => kl (Subtype.ext e))
        ((iff i k).mp ik) (flip_join h ((iff j k).mp jk))
        ((iff j l).mp jl) (flip_join h ((iff i l).mp il))
  obtain ⟨lo,hi⟩ := core_size h hk hm cl
  have pos : S.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 16) lo)
  have : Nonempty (↥S) := ⟨⟨pos.choose,pos.choose_spec⟩⟩
  exact reg.impossible (by simpa only [Fintype.card_coe] using hi)

theorem no_avoiding : False := by
  obtain ⟨v,_,m⟩ := exists_max_image univ (deg A) univ_nonempty
  have mx (i : V) := m i (mem_univ i)
  have hi := max_degree h v mx
  have lo := max_lower h v mx
  have ex : deg A v ≠ 19 := fun hv => out19 h hv mx
  have bd (i : V) : deg A i ≤ 18 := by have := mx i; omega
  obtain ⟨o,hk,cl⟩ := clean_root h bd
  exact core_impossible h hk (fun i => (bd i).trans_eq hk.symm) cl

omit h in
theorem book_ramsey_5_18_upper : LeapsInBounds.BookRamsey.UpperBound 5 18 46 :=
  upperBound_of_no_avoiding (r:=4) (b:=17) (by decide) (by decide) (fun _ => no_avoiding)


end LeapsInBounds.Proofs.BookRamsey518
