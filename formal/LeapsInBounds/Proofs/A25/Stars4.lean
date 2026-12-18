import LeapsInBounds.Proofs.A25.Result
namespace A25
open Finset
set_option maxHeartbeats 3000000
variable {m : ℕ} {x : Code m} {i j : Fin m}

def shell (x : Code m) (i : Fin m) (r : ℤ) := univ.filter fun j => D x i j = r
def vec (x : Code m) (T : Finset (Fin m)) (a : J) := ∑ i ∈ T, X x i a

lemma shell_card (x : Code m) (i : Fin m) (r : ℤ) :
    ((shell x i r).card : ℤ) = deg x r i := (deg_count x r i).symm
lemma Xpm (x : Code m) (i : Fin m) (a : J) : X x i a = 1 ∨ X x i a = -1 := by
  unfold X; cases x i a <;> decide
lemma Xsq (x : Code m) (i : Fin m) (a : J) : X x i a ^ 2 = 1 := by
  rcases Xpm x i a with q|q <;> rw [q] <;> decide
lemma dotMax (g : Good x) (ne : i ≠ j) : dot x i j ≤ 1 := by
  rw [dot_dist]; have := (g i j ne).1; omega
lemma rowVec (x : Code m) (i : Fin m) (T : Finset (Fin m)) :
    ∑ a, X x i a * vec x T a = ∑ j ∈ T, dot x i j := by
  simp only [vec,mul_sum,dot]; rw [sum_comm]
lemma crossVec (x : Code m) (S T : Finset (Fin m)) :
    ∑ a, vec x S a * vec x T a = ∑ i ∈ S, ∑ j ∈ T, dot x i j := by
  simp only [vec,sum_mul]; rw [sum_comm]; exact sum_congr rfl (fun i _ => rowVec x i T)
lemma vecBound (g : Good x) (T : Finset (Fin m)) :
    ∑ a, vec x T a ^ 2 ≤ (T.card:ℤ)^2 + 24*T.card := by
  simp only [sq,crossVec]
  have row (i : Fin m) (hi : i ∈ T) : ∑ j ∈ T, dot x i j ≤ (T.card:ℤ)+24 := by
    have p (j : Fin m) (_ : j ∈ T) : dot x i j ≤ 1 + if i=j then 24 else 0 := by
      split
      · subst j; rw [dot_dist,Dself]; decide
      · rename_i ne; simpa using dotMax g ne
    simpa [sum_add_distrib,hi] using sum_le_sum p
  exact (sum_le_sum row).trans (by simp; nlinarith)
lemma crossBound (g : Good x) (S T : Finset (Fin m)) (dis : Disjoint S T) :
    ∑ a, vec x S a * vec x T a ≤ (S.card:ℤ)*T.card := by
  rw [crossVec]
  have p (i : Fin m) (hi : i ∈ S) (j : Fin m) (hj : j ∈ T) : dot x i j ≤ 1 :=
    dotMax g (by rintro rfl; exact disjoint_left.mp dis hi hj)
  simpa using sum_le_sum (fun i hi => sum_le_sum (p i hi))
lemma vecParity (x : Code m) (T : Finset (Fin m)) (a : J) :
    vec x T a % 2 = (T.card:ℤ) % 2 := by
  have h : vec x T a = (T.card:ℤ) - 2 * ∑ i ∈ T, bit (x i a) := by
    simp [vec,X,sg,sum_sub_distrib,← mul_sum]
  omega

lemma starSOS (g : Good x) (i : Fin m) (T : Finset (Fin m))
    (sub : T ⊆ shell x i 18) (b : ℤ) (odd : (b+T.card)%2=1) :
    25 ≤ ∑ a, (b*X x i a + vec x T a)^2 ∧
    ∑ a, (b*X x i a + vec x T a)^2 ≤ 25*b^2-22*b*T.card+(T.card:ℤ)^2+24*T.card := by
  constructor
  · have f (a : J) : 1 ≤ (b*X x i a + vec x T a)^2 := by
      apply sq_ge_one_of_odd; have := vecParity x T a
      rcases Xpm x i a with h|h <;> rw [h] <;> omega
    simpa using sum_le_sum (s:=univ) (fun a _ => f a)
  have e (a : J) : (b*X x i a + vec x T a)^2 = b^2 + 2*b*(X x i a * vec x T a) + vec x T a ^ 2 := by
    rw [add_sq,mul_pow,Xsq]; ring
  have t : ∑ j ∈ T, dot x i j = (T.card:ℤ)*(-11) := by
    have v (j : Fin m) (hj : j ∈ T) : dot x i j = -11 := by
      rw [dot_dist,(mem_filter.mp (sub hj)).2]; decide
    rw [sum_congr rfl v]; simp
  simp only [e,sum_add_distrib,← mul_sum,rowVec,t,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  nlinarith [vecBound g T]

theorem cap18 (g : Good x) (i : Fin m) : deg x 18 i ≤ 5 := by
  by_contra bad
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show 6 ≤ (shell x i 18).card by have := shell_card x i 18; omega)
  have h := starSOS g i T sub 3 (by rw [sz]; decide)
  rw [sz] at h; omega

def Y (x : Code m) (i : Fin m) := vec x (shell x i 18)
theorem sat18 (g : Good x) (h : deg x 18 i = 5) (a : J) :
    Y x i a = -X x i a ∨ Y x i a = -3 * X x i a := by
  let T := shell x i 18
  have n : (T.card:ℤ) = 5 := (shell_card x i 18).trans h
  have upper := (starSOS g i T (Subset.refl _) 2 (by omega)).2
  rw [n] at upper
  let f (b : J) := (2*X x i b + vec x T b)^2 - 1
  have nn (b : J) (_ : b ∈ univ) : 0 ≤ f b := by
    apply sub_nonneg.mpr; apply sq_ge_one_of_odd; have := vecParity x T b; omega
  have tot : ∑ b, f b ≤ 0 := by simp only [f,sum_sub_distrib]; simp; omega
  have ha := (single_le_sum nn (mem_univ a)).trans tot
  change vec x T a = _ ∨ vec x T a = _
  unfold f at ha
  have p := vecParity x T a
  have w : -1 ≤ 2*X x i a + vec x T a ∧ 2*X x i a + vec x T a ≤ 1 := by
    constructor <;> nlinarith
  rcases Xpm x i a with q|q <;> omega
end A25
