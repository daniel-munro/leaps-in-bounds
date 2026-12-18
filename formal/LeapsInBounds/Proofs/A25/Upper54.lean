import LeapsInBounds.Proofs.A25.Paths4
namespace A25
open Finset LeapsInBounds.BinaryCode
set_option maxHeartbeats 4000000
variable {x : Code 55}

lemma normOff (x : Code 55) (T : Finset R) :
    off T (fun j k => F x j + F x k + W x j * W x k) =
      2*((T.card:ℤ)-1)*(∑ j ∈ T, F x j) + (∑ j ∈ T, W x j)^2 - ∑ j ∈ T, W x j^2 := by
  unfold off
  simp only [sq,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul]; ring

lemma centerPath (g : Good x) (i : R) :
    8*(∑ j ∈ T18 x i, F x j) - 5*deficit x i*(A x+7) - (∑ j ∈ T18 x i, W x j^2) ≤
      off (T18 x i) (corr x) := by
  have l := offMono (T18 x i) (f:=fun j k => F x j + F x k + W x j * W x k) (h:=corr x)
    (fun _ hj _ hk ne => step55 g (mem_filter.mp hj).2 (mem_filter.mp hk).2 ne)
  rw [normOff,dcard] at l
  have q := sum_le_sum (s:=T18 x i) (fun j _ => show 2*F x j ≤ A x+7 by unfold F; have := align x j; omega)
  rw [← mul_sum,sum_const,nsmul_eq_mul,dcard] at q
  have v : 2*∑ j ∈ T18 x i, F x j ≤ 5*(A x+7) :=
    q.trans (mul_le_mul_of_nonneg_right (cap18 g i) (by have := limits g; omega))
  have nn : 0 ≤ deficit x i := by unfold deficit; have := cap18 g i; omega
  have t := mul_le_mul_of_nonneg_left v nn
  unfold deficit d at *
  nlinarith only [l,t,sq_nonneg (∑ j ∈ T18 x i, W x j)]

theorem pathInequality (g : Good x) :
    35200 - 9*(A x+7)*(∑ i, deficit x i) - 5*(830+(B x-300)+2*A x) ≤
      (B x-300)*(220+∑ i, pen x i) := by
  have h := (sum_le_sum (s:=univ) (fun i _ => centerPath g i)).trans (globalCorr g)
  rw [sum_sub_distrib,sum_sub_distrib,← sum_mul,← mul_sum,← mul_sum,swapShell,swapShell] at h
  have r (i : R) : 8*5*F x i - 4*(A x+7)*deficit x i - 5*W x i^2 ≤
      8*(d x i * F x i) - d x i * W x i^2 := by
    have a : 2*F x i ≤ A x+7 := by unfold F; have := align x i; omega
    have s : 0 ≤ 5-deg x 18 i := sub_nonneg.mpr (cap18 g i)
    unfold d deficit
    nlinarith only [mul_le_mul_of_nonneg_left a s,mul_nonneg s (sq_nonneg (W x i))]
  have t := sum_le_sum (s:=univ) (fun i _ => r i)
  simp only [sum_sub_distrib,← mul_sum] at t
  nlinarith only [h,t,sumF g,Wbound g]

lemma arithmetic55 (A B S D P n : ℤ)
    (id : 8*S+3*A+B=495) (a : 25 ≤ A) (b : 300 ≤ B) (s : 0 ≤ S)
    (sn : n ≤ 5) (nz : A < 57 → n = 0)
    (dd : 2*D ≤ 6*S + 5*n) (pp : P ≤ 8*S + 8*n)
    (path : 35200-9*(A+7)*D-5*(830+(B-300)+2*A) ≤ (B-300)*(220+P)) : False := by
  have dp : 0 ≤ A+7 := by omega
  have bp : 0 ≤ B-300 := by omega
  by_cases h : A < 57
  · have dn := mul_le_mul_of_nonneg_left (show D ≤ 3*S by have := nz h; omega) dp
    have pn := mul_le_mul_of_nonneg_left (show P ≤ 8*S by have := nz h; omega) bp
    have t : S ≤ 15 := by omega
    have z := mul_le_mul_of_nonneg_left t (sub_nonneg.mpr a)
    nlinarith only [path,dn,pn,id,congrArg (fun y : ℤ => y*S) id,z,t,a,sq_nonneg S]
  have dn := mul_le_mul_of_nonneg_left (show D ≤ 21 by omega) dp
  have pn := mul_le_mul_of_nonneg_left (show P ≤ 64 by omega) bp
  nlinarith only [path,dn,pn,show B ≤ 324 by omega,show A ≤ 65 by omega]

theorem exclude55 : ¬ ∃ x : Code 55, Good x := by
  rintro ⟨x,g⟩
  obtain ⟨id,a,b⟩ := limits g
  obtain ⟨_,sn,nz⟩ := lowHot g
  obtain ⟨dd,pp⟩ := globalBudget g
  exact arithmetic55 _ _ _ _ _ _ id a b (nonnegativeS g) sn (fun h => by rw [nz h]; rfl) dd pp (pathInequality g)

theorem upper54 : UpperBound 25 12 54 := upper55_of_excluded exclude55
end A25
