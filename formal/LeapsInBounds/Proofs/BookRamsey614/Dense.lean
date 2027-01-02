module

public import LeapsInBounds.Proofs.BookRamsey614.Edges

@[expose] public section

/-!
# Finding a neighbourhood with at most one excess unit
-/

namespace LeapsInBounds.Proofs.BookRamsey614

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {j : V}

/-- At a high vertex with load five or six, count just the sixth unit. -/
def sixth (A : Graph) (i : V) := if loss A i = 0 then max 0 (load A i - 5) else 0
def sixes (A : Graph) := ∑ i, sixth A i

variable (h : Frame A)
include h

theorem Frame.find_high (j : V) :
    (∃ i ∈ N A j, loss A i = 0) ∨ 18 - loss A j ≤ load A j := by
  by_cases q : ∃ i ∈ N A j, loss A i = 0
  · exact Or.inl q
  push Not at q
  right
  rw [← h.size]
  have t : (∑ _i ∈ N A j, (1:ℤ)) ≤ load A j := by
    refine sum_le_sum fun i hi => ?_
    have := q i hi
    have := h.small i
    omega
  simpa using t

theorem Frame.find_five (j : V) :
    (∃ i ∈ N A j, loss A i = 0 ∧ load A i ≤ 5) ∨
     18 - loss A j ≤ load A j + sixes A := by
  by_cases q : ∃ i ∈ N A j, loss A i = 0 ∧ load A i ≤ 5
  · exact Or.inl q
  push Not at q
  right
  rw [← h.size]
  have t : (∑ _i ∈ N A j, (1:ℤ)) ≤ ∑ i ∈ N A j, (loss A i + sixth A i) := by
    refine sum_le_sum fun i hi => ?_
    have b := h.small i
    specialize q i hi
    unfold sixth
    split_ifs <;> omega
  have e : (∑ i ∈ N A j, sixth A i) ≤ sixes A := by
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => ?_
    unfold sixth; split <;> omega
  rw [sum_add_distrib] at t
  simpa [load] using t.trans (add_le_add le_rfl e)

theorem Frame.highTotal (dense : ∀ i, loss A i = 0 → 5 ≤ load A i) :
    total A = 14 := by
  have s := h.limits
  have p := h.even_total
  have u := h.mass_le
  have hi : 12 < total A := by
    by_contra! a
    have f (i : V) : 10 - (12-total A) * loss A i ≤ 2 * load A i := by
      have b := h.small i
      by_cases e : loss A i = 0
      · have v := dense _ e
        rw [e];linarith
      have d := h.lowLoad i (by omega)
      have z : 1 ≤ loss A i := by omega
      nlinarith
    have q := sum_le_sum (s:=univ) (fun i _ => f i)
    simp only [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      show (∑ i, loss A i) = total A from rfl] at q
    norm_num at q
    nlinarith [s.2.2,s.1]
  by_contra e
  have ht : total A = 16 := by omega
  have bound (i : V) : 6 + 2 * loss A i ≤ load A i := by
    rcases h.find_high i with ⟨v,hv,a⟩|q
    · have t := h.nextLoad a (h.ok.symm v i |>.trans (mem_N.mp hv))
      have m := h.high a
      have l := h.toll v
      omega
    have := h.maxLoss i
    omega
  have w := sum_le_sum (s:=univ) (fun i _ => bound i)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    show (∑ i, loss A i) = total A from rfl] at w
  omega

theorem Frame.fourLoad (ht : total A = 14) (j : V) :
    4 + 2 * loss A j ≤ load A j := by
  rcases h.find_high j with ⟨i,hi,a⟩|e
  · have t := h.nextLoad a (mem_N.mp (h.flip hi))
    have m := h.high a
    omega
  have := h.maxLoss j
  omega

theorem Frame.fiveLoad (ht : total A = 14) (j : V)
    (e : 5 + 2 * loss A j > load A j) :
    18 - loss A j ≤ load A j + sixes A := by
  rcases h.find_five j with ⟨i,hi,a,b⟩|t
  · have u := h.high a
    have v := h.nextLoad a (mem_N.mp (h.flip hi))
    omega
  exact t

theorem Frame.lowExtra (dense : ∀ i, loss A i = 0 → 5 ≤ load A i) :
    extra A ≤ 3 := by
  have ht := h.highTotal dense
  have u := h.mass_le
  by_contra! z
  have p (i : V) :
      5 + loss A i + excess A i + sixth A i ≤ load A i := by
    have v := h.fourLoad ht i
    have q := h.small i
    by_cases b : loss A i = 0
    · have w := dense _ b
      rw [excess,sixth,ite_eq_left b]
      omega
    rw [excess,sixth,ite_eq_right b]
    omega
  have r : sixes A ≤ 7 := by
    have w := sum_le_sum (s:=univ) (fun i _ => p i)
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at w
    unfold extra sixes total at *
    omega
  have q (i : V) :
      5 + 2 * loss A i - excess A i + sixth A i ≤ load A i := by
    have c := h.small i
    by_cases b : loss A i = 0
    · have d := p i
      unfold excess at *
      omega
    have g := h.fourLoad ht i
    have f := h.fiveLoad ht i
    rw [excess,sixth,ite_eq_right b]
    omega
  have r' : sixes A ≤ 1 := by
    have w := sum_le_sum (s:=univ) (fun i _ => q i)
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at w
    unfold extra sixes total at *
    omega
  have s (i : V) : 5 + 2 * loss A i ≤ load A i := by
    have c := h.maxLoss i
    have f := h.fiveLoad ht i
    omega
  have w := sum_le_sum (s:=univ) (fun i _ => s i)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at w
  unfold total at *
  omega

theorem Frame.light (dense : ∀ i, loss A i = 0 → 5 ≤ load A i) :
    ∃ o, loss A o = 0 ∧ (∑ j ∈ N A o, excess A j) ≤ 1 := by
  have ht := h.highTotal dense
  have s := h.lowExtra dense
  by_contra! z
  have e (i : V) : 2 - 2 * loss A i ≤ ∑ j ∈ N A i, excess A j := by
    by_cases q : loss A i = 0
    · have t := z i q
      omega
    have u := h.small i
    exact le_trans (by omega : 2 - 2 * loss A i ≤ 0)
      (sum_nonneg fun _ _ => le_max_left _ _)
  have bound : (∑ i, ∑ j ∈ N A i, excess A j) ≤ 16 * extra A := by
    simp only [h.weights]
    rw [sum_comm,extra,mul_sum]
    apply sum_le_sum
    intro j _
    rw [← sum_mul,sum_congr rfl (fun i _ => h.ok.symm i j),row]
    by_cases b : 2 ≤ loss A j
    · exact mul_le_mul_of_nonneg_right (by unfold loss at b; omega) (le_max_left _ _)
    rw [excess,max_eq_left (by omega)]; simp
  have w := (sum_le_sum (s:=univ) (fun i _ => e i)).trans bound
  simp only [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at w
  unfold total at ht
  omega
end LeapsInBounds.Proofs.BookRamsey614
