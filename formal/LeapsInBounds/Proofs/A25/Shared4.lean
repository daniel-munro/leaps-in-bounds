import LeapsInBounds.Proofs.A25.Pair4
namespace A25
open Finset
set_option maxHeartbeats 3000000
variable {m : ℕ} {x : Code m} {i j : Fin m}

lemma bucket (g : Good x) (S : Finset J) (c : S.card = 3) (T : Finset (Fin m))
    (h : ∀ a ∈ S, ∀ v ∈ T, ∀ w ∈ T, x v a = x w a) : (T.card:ℤ) ≤ 12 := by
  by_contra bad
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < T.card by omega)
  have st (a : J) (ha : a ∈ S) : vec x T a ^ 2 = (T.card:ℤ)^2 := by
    have u : vec x T a = ∑ _v ∈ T, X x w a := sum_congr rfl (fun v hv => by simp [X,h a ha v hv w hw])
    rw [u,sum_const,nsmul_eq_mul,mul_pow,Xsq,mul_one]
  have low := sum_le_sum_of_subset_of_nonneg (f:=fun a => vec x T a ^ 2) (subset_univ S)
    (fun _ _ _ => sq_nonneg _)
  rw [sum_congr rfl st,sum_const,c,nsmul_eq_mul] at low
  norm_num at low; nlinarith [vecBound g T, mul_pos (show (0:ℤ) < T.card by omega) (show 0 < (T.card:ℤ)-12 by omega)]

lemma cost22 (g : Good x) (e : D x i j = 22) : (m:ℤ)-50 ≤ deg x 14 i + deg x 14 j := by
  let S := same x i j
  have c : S.card = 3 := by have := same_card x i j; unfold S; omega
  let T (b : J) := univ.filter fun v => ∀ a ∈ S, (x i a ≠ x v a ↔ a = b)
  have small (b : J) (_ : b ∈ S) : ((T b).card:ℤ) ≤ 12 := by
    apply bucket g S c
    intro a ha v hv w hw
    have u := (mem_filter.mp hv).2 a ha; have p := (mem_filter.mp hw).2 a ha
    cases h : x i a <;> cases l : x v a <;> cases r : x w a <;> simp_all
  have z := sum_le_sum small
  rw [sum_const,c,nsmul_eq_mul] at z
  let F (b : J) (v : Fin m) : ℤ := if v ∈ T b then 1 else 0
  have row (v : Fin m) : (1:ℤ) ≤ (if v=i then 1 else 0)+(if v=j then 1 else 0)+
      E x 14 i v + E x 14 j v + E x 16 i v + E x 16 j v + ∑ b ∈ S, F b v := by
    have nn : 0 ≤ ∑ b ∈ S, F b v := by apply sum_nonneg; intro b _; unfold F; split <;> decide
    by_cases a : v=i ∨ v=j ∨ D x i v = 14 ∨ D x j v = 14 ∨ D x i v = 16 ∨ D x j v = 16
    · unfold E; split_ifs <;> omega
    have p := perimeter x i j v; have := lengths g i v (by tauto); have := lengths g j v (by tauto)
    have dv : D x i v = 12 ∧ D x j v = 12 := by omega
    have f : (S.filter fun b => x i b ≠ x v b).card = 1 := by
      have id := edge_identity x i j v
      have be (a b : Bool) : bit (a ^^ b) = if a ≠ b then 1 else 0 := by cases a <;> cases b <;> decide
      simp only [be,sum_boole] at id; unfold S; omega
    obtain ⟨b,hb⟩ := card_eq_one.mp f
    have bb : b ∈ S := (mem_filter.mp (show b ∈ S.filter (fun k => x i k ≠ x v k) by rw [hb]; simp)).1
    have vb : v ∈ T b := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩; intro k hk
      have t := mem_filter (s:=S) (p:=fun k => x i k ≠ x v k) (a:=k)
      rw [hb,mem_singleton] at t; simpa [hk] using t.symm
    have q := single_le_sum (f:=fun k => F k v) (fun k _ => by unfold F; split <;> decide) bb
    rw [show F b v = 1 by simp [F,vb]] at q
    unfold E; split_ifs <;> omega
  have h := sum_le_sum (s:=univ) (fun v _ => row v)
  have ff : ∑ v, ∑ b ∈ S, F b v = ∑ b ∈ S, ((T b).card:ℤ) := by
    rw [sum_comm]; simp [F]
  simp only [sum_add_distrib,ff,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  have := edge22 g e; unfold deg at *; omega
end A25