import LeapsInBounds.Proofs.A25.Residual4
namespace A25
open Finset
set_option maxHeartbeats 4000000
variable {x : Code 55}

lemma sumV (x : Code 55) : ∑ i, V x i ≤ A x := by
  unfold V A; rw [sum_comm]; simp only [← mul_sum]; apply sum_le_sum; intro a _
  have h := a_small55 x a
  change -orient x a * s x a ≤ s x a ^ 2
  rcases opm x a with q|q <;> rw [q] <;> nlinarith [sq_nonneg (s x a-1),sq_nonneg (s x a+1)]
lemma sumF (_g : Good x) : 880 ≤ ∑ i, F x i := by
  have e : ∑ i, H x i = A x := by
    unfold H A; rw [sum_comm]; simp only [← sum_mul,sq,s]
  simp only [F,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,e]
  have := sumV x; omega
lemma Vsq (x : Code 55) : ∑ i, V x i ^ 2 = ∑ a, ∑ b, t x a b * (orient x a * orient x b) := by
  simp only [V,sq,sum_mul_sum]
  rw [sum_comm]; apply sum_congr rfl; intro a _; rw [sum_comm]
  apply sum_congr rfl; intro b _; unfold t; rw [sum_mul]; apply sum_congr rfl; intro i _; ring
lemma Wbound (g : Good x) : ∑ i, W x i ^ 2 ≤ 830+(B x-300)+2*A x := by
  have l (a b : J) : t x a b * (orient x a * orient x b) ≤ |err x a b| - 1 + (if a=b then 56 else 0) := by
    have p := le_abs_self (err x a b); have q := neg_le_abs (err x a b)
    unfold err at *; by_cases h : a=b
    · subst b; rcases opm x a with ha|ha <;> simp only [ha] at p q ⊢ <;> omega
    rcases opm x a with ha|ha <;> rcases opm x b with hb|hb <;> simp only [ha,hb,ite_eq_right h] at p q ⊢ <;> omega
  have u := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => l a b))
  rw [← Vsq] at u
  simp only [sum_add_distrib,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at u
  simp only [W,add_sq,mul_one,one_pow,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  have := errTotal g; have := sumV x; omega

def T18 (x : Code 55) (i : R) := shell x i 18
def d (x : Code 55) (i : R) := deg x 18 i
lemma dcard (x : Code 55) (i : R) : ((T18 x i).card:ℤ) = d x i := shell_card _ _ _
lemma swapShell (x : Code 55) (f : R → ℤ) : ∑ i, ∑ j ∈ T18 x i, f j = ∑ i, d x i * f i := by
  simp only [T18,shell,sum_filter,d,deg,sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _; rw [Esymm]; simp [E,ite_mul]
lemma YY (g : Good x) (i : R) (a b : J) :
    |Y x i a * Y x i b - d x i * (X x i a * X x i b)| ≤ 4 + pen x i := by
  have h (z : J) : -deg x 18 i ≤ Y x i z ∧ Y x i z ≤ deg x 18 i := by
    have l := sum_le_sum (s:=shell x i 18) (fun j _ => show -1 ≤ X x j z by have := Xpm x j z; omega)
    have u := sum_le_sum (s:=shell x i 18) (fun j _ => show X x j z ≤ 1 by have := Xpm x j z; omega)
    simp only [sum_const,nsmul_eq_mul,shell_card,mul_one,mul_neg] at l u; exact ⟨l,u⟩
  have z := cap18 g i; have nn := deg_nn x 18 i
  unfold d pen
  by_cases f : deg x 18 i = 5
  · rw [f,ite_eq_left (by decide)]
    rcases sat18 g f a with p|p <;> rcases sat18 g f b with q|q <;> rw [p,q] <;>
      rcases Xpm x i a with u|u <;> rcases Xpm x i b with v|v <;> rw [u,v] <;> decide
  have p : |Y x i a * Y x i b| ≤ deg x 18 i * deg x 18 i := by
    rw [abs_mul]; exact mul_le_mul (abs_le.mpr (h a)) (abs_le.mpr (h b)) (abs_nonneg _) nn
  have q : |deg x 18 i * (X x i a * X x i b)| = deg x 18 i := by
    rcases Xpm x i a with u|u <;> rcases Xpm x i b with v|v <;> simp [u,v,abs_of_nonneg nn]
  apply (abs_sub _ _).trans; rw [q]
  rcases (show deg x 18 i = 0 ∨ deg x 18 i = 1 ∨ deg x 18 i = 2 ∨ deg x 18 i = 3 ∨ deg x 18 i = 4 by omega) with l|l|l|l|l <;> rw [l] at p ⊢ <;> split_ifs <;> omega

def off (T : Finset R) (f : R → R → ℤ) := (∑ j ∈ T, ∑ k ∈ T, f j k) - ∑ j ∈ T, f j j
lemma offMono (T : Finset R) {f h : R → R → ℤ} (q : ∀ j ∈ T, ∀ k ∈ T, j ≠ k → f j k ≤ h j k) :
    off T f ≤ off T h := by
  unfold off; rw [← sum_sub_distrib,← sum_sub_distrib]; apply sum_le_sum; intro j hj
  rw [← sum_erase_eq_sub hj,← sum_erase_eq_sub hj]; apply sum_le_sum; intro k hk
  exact q j hj k (mem_of_mem_erase hk) (Ne.symm (mem_erase.mp hk).1)
lemma corrOff (x : Code 55) (i : R) : off (T18 x i) (corr x) =
    ∑ a, ∑ b, err x a b * (Y x i a * Y x i b - ∑ j ∈ T18 x i, X x j a * X x j b) := by
  have w (T : Finset R) (f : R → J → J → ℤ) :
      (∑ j ∈ T, ∑ a, ∑ b, f j a b) = ∑ a, ∑ b, ∑ j ∈ T, f j a b := by
    rw [sum_comm]; apply sum_congr rfl; intro a _; rw [sum_comm]
  unfold off corr
  simp only [w,← mul_sum,← sum_sub_distrib,← mul_sub,← sum_mul]
  rfl
lemma globalCorr (g : Good x) : ∑ i, off (T18 x i) (corr x) ≤ (B x-300)*(220+∑ i, pen x i) := by
  have localB (a b : J) : ∑ i, err x a b * (Y x i a * Y x i b - ∑ j ∈ T18 x i, X x j a * X x j b) ≤
      |err x a b| * (220+∑ i, pen x i) := by
    rw [← mul_sum,sum_sub_distrib,swapShell,← sum_sub_distrib,mul_sum]
    have p (i : R) : err x a b * (Y x i a * Y x i b - d x i * (X x i a * X x i b)) ≤
        |err x a b| * (4+pen x i) := by
      apply (le_abs_self _).trans; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (YY g i a b) (abs_nonneg _)
    have l := sum_le_sum (s:=univ) (fun i _ => p i)
    rw [← mul_sum,← mul_sum,sum_add_distrib] at l
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at l
    rw [← mul_sum]; exact l
  simp_rw [corrOff]; rw [sum_comm];
  have hi := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => localB a b))
  simp only [← sum_mul] at hi
  apply le_trans _ (hi.trans (mul_le_mul_of_nonneg_right (errTotal g) (by
    have : 0 ≤ ∑ i, pen x i := by apply sum_nonneg; intro i _; unfold pen; split_ifs <;> decide
    omega)))
  apply sum_le_sum; intro a _; rw [sum_comm]
end A25