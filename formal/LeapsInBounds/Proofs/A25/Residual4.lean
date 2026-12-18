import LeapsInBounds.Proofs.A25.Budget4
namespace A25
open Finset
set_option maxHeartbeats 4000000
variable {m : ℕ} {x : Code m} {i j k : Fin m}

lemma dotRev (x : Code m) (i j : Fin m) : dot x i j = dot x j i := by
  rw [dot_dist,dot_dist,Dsymm]
lemma sumDot (x : Code m) (i : Fin m) : ∑ j, dot x i j = H x i := by
  unfold H s dot; simp only [mul_sum]; rw [sum_comm]

def G2 (x : Code m) (i j : Fin m) := ∑ v, dot x i v * dot x j v
lemma twoStep (g : Good x) (ij : D x i j = 18) (ik : D x i k = 18) (ne : j ≠ k) :
    88-(m:ℤ)+H x j+H x k ≤ G2 x j k - 56*dot x j k := by
  have ji : j ≠ i := by rintro rfl; rw [Dself] at ij; omega
  have ki : k ≠ i := by rintro rfl; rw [Dself] at ik; omega
  have l (v : Fin m) : dot x j v + dot x k v - 1 + (if v=i then 144 else 0) +
      (if v=j then 24*(dot x j k-1) else 0) + (if v=k then 24*(dot x j k-1) else 0) ≤
       dot x j v * dot x k v := by
    by_cases a : v=i
    · subst v; rw [dotRev x j i,dotRev x k i,dot_dist x i j,dot_dist x i k,ij,ik]
      simp [Ne.symm ji,Ne.symm ki]
    by_cases b : v=j
    · subst v; rw [dotRev x k j,dot_dist x j j,Dself]; simp [a,ne]; omega
    by_cases c : v=k
    · subst v; rw [dot_dist x k k,Dself]; simp [a,b]; omega
    simp only [a,b,c,ite_false,add_zero]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (dotMax g (Ne.symm b)))
      (sub_nonpos.mpr (dotMax g (Ne.symm c)))]
  have r := sum_le_sum (s:=univ) (fun v _ => l v)
  simp only [sum_add_distrib,sum_sub_distrib,sumDot,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq',mem_univ,ite_true,mul_one] at r
  have := dotMax g ne; unfold G2; omega

lemma gramFlip (x : Code m) (i j : Fin m) :
    ∑ a, ∑ b, t x a b * (X x i a * X x j b) = G2 x i j := by
  simp only [t,sum_mul]; rw [sum_comm (s:=univ) (t:=univ) (f:=fun a b => ∑ v, X x v a * X x v b * (X x i a * X x j b))]
  simp_rw [show ∀ b, (∑ a, ∑ v, X x v a * X x v b * (X x i a * X x j b)) =
      ∑ v, ∑ a, X x v a * X x v b * (X x i a * X x j b) from fun _ => sum_comm]
  rw [sum_comm]; apply sum_congr rfl; intro v _
  unfold dot; rw [sum_mul_sum,sum_comm (s:=univ) (t:=univ) (f:=fun a b => X x i a * X x v a * (X x j b * X x v b))]
  apply sum_congr rfl; intro b _; apply sum_congr rfl; intro a _; ring

def orient (x : Code 55) (a : J) : ℤ := if ones x a % 2 = 0 then 1 else -1
def err (x : Code 55) (a b : J) : ℤ := t x a b + orient x a * orient x b - (if a=b then 56 else 0)
def V (x : Code 55) (i : R) := ∑ a, (-orient x a) * X x i a
def W (x : Code 55) (i : R) := V x i + 1
def corr (x : Code 55) (i j : R) := ∑ a, ∑ b, err x a b * (X x i a * X x j b)
lemma opm (x : Code 55) (a : J) : orient x a = 1 ∨ orient x a = -1 := by unfold orient; split <;> simp
lemma errBound (x : Code 55) (a b : J) :
    2*|err x a b| ≤ (t x a b)^2 - 1 - (if a=b then 3024 else 0) := by
  by_cases h : a=b
  · subst b; rcases opm x a with e|e <;> norm_num [err,e,tdiag]
  have p : (t x a b + orient x a*orient x b)%4 = 0 := by
    rw [t_eq]; unfold orient; split_ifs <;> omega
  unfold err; rw [ite_eq_right h,ite_eq_right h,sub_zero,sub_zero]
  rcases opm x a with ha|ha <;> rcases opm x b with hb|hb <;> rw [ha,hb] at p ⊢ <;>
    rcases (show t x a b ≤ -3 ∨ t x a b = -1 ∨ t x a b = 1 ∨ t x a b ≥ 3 by omega) with v|v|v|v <;>
    first | (rw [abs_of_nonneg (by omega)]; first | omega | nlinarith) | (rw [abs_of_nonpos (by omega)]; first | omega | nlinarith)
lemma errTotal {x : Code 55} (g : Good x) : ∑ a, ∑ b, |err x a b| ≤ B x-300 := by
  have r := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => errBound x a b))
  simp only [← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq,mem_univ,ite_true,Nat.cast_ofNat] at r
  have e := energy_eq g; unfold energy at e; omega
lemma corrEq (x : Code 55) (i j : R) :
    corr x i j = G2 x i j + V x i * V x j - 56 * dot x i j := by
  have z : ∑ a, ∑ b, orient x a * orient x b * (X x i a * X x j b) = V x i * V x j := by
    unfold V; rw [sum_mul_sum]; apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; ring
  unfold corr err
  simp only [sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,gramFlip,z,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,← mul_sum,dot]
lemma align (x : Code 55) (i : R) : 2*(H x i-V x i) ≤ A x-25 := by
  have q (a : J) : 2*(X x i a*s x a - (-orient x a)*X x i a) ≤ s x a^2-1 := by
    have h : (s x a + orient x a)%4 = 0 := by rw [s_eq]; unfold orient; split <;> omega
    rcases opm x a with e|e <;> rw [e] at h ⊢ <;> rcases Xpm x i a with f|f <;> rw [f] <;>
      rcases (show s x a ≤ -3 ∨ s x a = -1 ∨ s x a = 1 ∨ 3 ≤ s x a by omega) with v|v|v|v <;>
      first | omega | nlinarith
  have h := sum_le_sum (s:=univ) (fun a _ => q a)
  simp only [← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  exact h
def F (x : Code 55) (i : R) := 16 + H x i - V x i
lemma step55 {x : Code 55} (g : Good x) {i j k : R} (a : D x i j = 18) (b : D x i k = 18) (ne : j ≠ k) :
    F x j + F x k + W x j * W x k ≤ corr x j k := by
  rw [corrEq]; unfold W F; have u := twoStep g a b ne; norm_num at u; nlinarith only [u]
end A25