import LeapsInBounds.Proofs.A25.Match4
namespace A25
open Finset
set_option maxHeartbeats 4000000
variable {x : Code 55} {i j : R}

lemma pairH (x : Code 55) (i j : R) (e : 20 ≤ D x i j) :
    2*(H x i+H x j) ≤ A x-5 ∧ 4*(H x i+H x j) ≤ A x+55 := by
  let F (a : J) := (X x i a+X x j a)*s x a
  have eq : H x i+H x j = ∑ a, F a := by simp [H,F,add_mul,sum_add_distrib]
  have p (a : J) : 2*F a ≤ (s x a)^2-1+4*Z x i j a ∧ 4*F a ≤ (s x a)^2-1+16*Z x i j a := by
    have u := a_small55 x a
    have q (b : ℤ) : 1 ≤ (s x a-2*b)^2 := by apply sq_ge_one_of_odd; rw [s_eq]; omega
    have p1 := q 1; have p2 := q 2; have n1 := q (-1); have n2 := q (-2)
    unfold F X Z; cases x i a <;> cases x j a <;> simp only [sg,bit, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false] <;> constructor <;> nlinarith
  have h := sum_le_sum (s:=univ) (fun a _ => (p a).1)
  have k := sum_le_sum (s:=univ) (fun a _ => (p a).2)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,sizeZ] at h k
  rw [eq]; unfold A; omega

lemma limits (g : Good x) : 8*S x + 3*A x + B x = 495 ∧ 25 ≤ A x ∧ 300 ≤ B x := by
  have h := scoreEq g; norm_num at h
  have z := sum_le_sum (s:=univ) (fun a _ => a_small55 x a)
  exact ⟨h,by simpa [A] using z,(columns55 g).1⟩

lemma projectionCases (g : Good x) (k : ℤ) (hk : k = 0 ∨ k = 4) (bound : 3*A x + 2*k*S x ≤ 195)
    (sgn : k*S x ≤ 0) : ((hot x).card:ℤ) ≤ 5 ∧ A x ≤ 97 := by
  let n : ℤ := (hot x).card
  have lo : 0 ≤ n := by unfold n; omega
  have hi : n ≤ 55 := by have := card_le_univ (hot x); simp at this; unfold n; omega
  have one := hotProjection g 1 (by decide) k hk
  have two := hotProjection g 2 (by decide) k hk
  have three := hotProjection g 3 (by decide) k hk
  have sm : n ≤ 5 := by
    by_contra bad
    rcases (show n ≤ 12 ∨ (13 ≤ n ∧ n ≤ 36) ∨ 37 ≤ n by omega) with l|l|l
    · have := mul_nonneg (show 0 ≤ n-6 by omega) (show 0 ≤ 12-n by omega)
      unfold n at *; nlinarith only [this,one,bound,sgn]
    · have := mul_nonneg (show 0 ≤ n-13 by omega) (show 0 ≤ 36-n by omega)
      unfold n at *; nlinarith only [this,two,bound,sgn,l.2]
    · have := mul_nonneg (show 0 ≤ n-37 by omega) (show 0 ≤ 55-n by omega)
      unfold n at *; nlinarith only [this,three,bound,hi]
  refine ⟨sm,?_⟩
  by_cases z : n = 0
  · unfold n at z; rw [z] at one; norm_num at one; omega
  have := mul_nonneg (show 0 ≤ n-1 by omega) (show 0 ≤ 5-n by omega)
  have pos : 1 ≤ n := by omega
  unfold n at *; nlinarith only [this,one,bound,pos]

lemma nonnegativeS (g : Good x) : 0 ≤ S x := by
  obtain ⟨b,_,l⟩ := limits g
  by_contra bad
  obtain ⟨sz,up⟩ := projectionCases g 4 (by decide) (by omega) (by omega)
  have p (i : R) : -2*flag x i ≤ score x i + score x (mate x i) := by
    have v := scoreLow g i
    rcases matchCases x i with ⟨r,z⟩|e
    · rw [r,solo x z]; unfold flag deficit; have := cap18 g i; have := deg_nn x 14 i; split <;> omega
    have := pairH x i _ e; unfold flag hot; simp only [mem_filter,mem_univ,true_and]; split <;> omega
  have z := sum_le_sum (s:=univ) (fun i _ => p i)
  rw [← mul_sum,flagSum,pairSum g] at z
  have aa : A x ≤ 78 := by unfold S at *; omega
  have q (i : R) : 0 ≤ score x i + score x (mate x i) := by
    rcases matchCases x i with ⟨r,z'⟩|e
    · rw [r,solo x z']; unfold deficit; have := cap18 g i; have := deg_nn x 14 i; omega
    have := pairH x i _ e; have := scoreLow g i; omega
  have w := sum_nonneg (s:=univ) (fun i _ => q i); rw [pairSum g] at w; unfold S at *; omega
lemma lowHot (g : Good x) : A x ≤ 65 ∧ ((hot x).card:ℤ) ≤ 5 ∧ (A x < 57 → (hot x).card = 0) := by
  obtain ⟨b,_,l⟩ := limits g; have := nonnegativeS g
  refine ⟨by omega,(projectionCases g 0 (by decide) (by omega) (by omega)).1,?_⟩
  intro small; rw [card_eq_zero]; apply eq_empty_iff_forall_notMem.mpr
  intro i hi; obtain ⟨e,h⟩ := (mem_filter.mp hi).2; have := pairH x i _ e; omega

lemma pairBudget (g : Good x) (i : R) :
    deficit x i + deficit x (mate x i) ≤ 3*(score x i + score x (mate x i)) + 5*flag x i ∧
    pen x i + pen x (mate x i) ≤ 8*(score x i + score x (mate x i)) + 16*flag x i := by
  have di := cap18 g i; have ni := deg_nn x 18 i; have bi := deg_nn x 14 i
  rcases matchCases x i with ⟨r,z⟩|e
  · rw [r,solo x z]; unfold deficit flag pen; split_ifs <;> omega
  unfold flag hot; simp only [mem_filter,mem_univ,true_and, e, true_and]
  generalize hx : mate x i = j at *
  have dj := cap18 g j; have nj := deg_nn x 18 j; have bj := deg_nn x 14 j
  have hi := pairH x i j e; have up := (lowHot g).1
  have ne : i ≠ j := by rintro rfl; rw [Dself] at e; omega
  have p := isoInfo g e; have q := isoInfo g (i:=j) (j:=i) (by rw [Dsymm]; exact e)
  rw [Dsymm x j i] at q
  unfold deficit
  rcases (show D x i j = 20 ∨ D x i j = 22 ∨ D x i j = 24 by have := lengths g i j ne; omega) with v|v|v
  · obtain ⟨a,b⟩ := p.1 v; obtain ⟨c,d⟩ := q.1 v
    have f := edge20 g v
    have w : deg x 18 i + deg x 18 j ≥ 5 → 26 - 4*(deg x 14 i+deg x 14 j-2) ≤ H x i + H x j := by omega
    have t : deg x 18 i + deg x 18 j = 6 → 54-4*(deg x 14 i+deg x 14 j) ≤ H x i + H x j := by omega
    clear p q f b d
    have u := (edge20 g v).1
    constructor
    · split <;> omega
    · have lp : pen x i + pen x j ≤ 32 ∧ (deg x 18 i + deg x 18 j ≤ 5 → pen x i + pen x j ≤ 16) := by
        unfold pen; split_ifs <;> omega
      split <;> omega
  · have := p.2.1 v; have := q.2.1 v; have := cost22 g v; unfold pen; split_ifs <;> omega
  · have := p.2.2 v; have := q.2.2 v; unfold pen; split_ifs <;> omega

theorem globalBudget (g : Good x) :
    2*(∑ i, deficit x i) ≤ 6*S x + 5*(hot x).card ∧
    ∑ i, pen x i ≤ 8*S x + 8*(hot x).card := by
  have a := sum_le_sum (s:=univ) (fun i _ => (pairBudget g i).1)
  have b := sum_le_sum (s:=univ) (fun i _ => (pairBudget g i).2)
  rw [pairSum g,sum_add_distrib,← mul_sum,← mul_sum,pairSum g,flagSum] at a b
  unfold S; omega
end A25