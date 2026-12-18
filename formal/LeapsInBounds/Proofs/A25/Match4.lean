import LeapsInBounds.Proofs.A25.Shared4
namespace A25
open Finset
set_option maxHeartbeats 4000000
variable {m : ℕ} {x : Code m} {i j : Fin m}
noncomputable def mate (x : Code m) (i : Fin m) := by
  classical
  exact if h : ∃ j, 20 ≤ D x i j then Classical.choose h else i
lemma matchEq (g : Good x) (h : 20 ≤ D x i j) : mate x i = j := by
  classical
  have ex : ∃ k, 20 ≤ D x i k := ⟨j,h⟩
  unfold mate; rw [dite_eq_left ex]
  by_contra bad
  have := perimeter x i (Classical.choose ex) j; have := Classical.choose_spec ex
  have := (g _ _ bad).1; omega
lemma matchCases (x : Code m) (i : Fin m) :
    (mate x i = i ∧ ∀ j, D x i j < 20) ∨ 20 ≤ D x i (mate x i) := by
  classical
  unfold mate; split
  · rename_i h; exact Or.inr (Classical.choose_spec h)
  · rename_i h; push Not at h; exact Or.inl ⟨rfl,h⟩
lemma invM (g : Good x) (i : Fin m) : mate x (mate x i) = i := by
  rcases matchCases x i with h|h
  · rw [h.1,h.1]
  exact matchEq g (by rw [Dsymm]; exact h)
lemma pairSum (g : Good x) (f : Fin m → ℤ) :
    ∑ i, (f i + f (mate x i)) = 2*∑ i, f i := by
  rw [sum_add_distrib,two_mul]; congr 1
  exact Equiv.sum_comp (show Equiv.Perm (Fin m) from ⟨mate x,mate x,invM g,invM g⟩) f

def score (x : Code m) (i : Fin m) := 15 - 3*deg x 18 i + deg x 14 i -
    8*deg x 20 i - 15*deg x 22 i - 24*deg x 24 i
def S (x : Code m) := ∑ i, score x i
def deficit (x : Code m) (i : Fin m) := 5 - deg x 18 i
def pen (x : Code m) (i : Fin m) : ℤ := if deg x 18 i ≤ 1 ∨ deg x 18 i = 5 then 0 else
  if deg x 18 i = 2 then 2 else if deg x 18 i = 3 then 8 else 16
lemma scoreEq (g : Good x) :
    8*S x + 3*A x + B x = (m:ℤ)*(504-9*m) := by
  have u := momentA g; have v := sumAB g
  unfold S score; simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold N at *; nlinarith
lemma isoInfo (g : Good x) (h : 20 ≤ D x i j) :
    (D x i j = 20 → score x i = 7 - 3*deg x 18 i + deg x 14 i ∧
      H x i = (m:ℤ)+8-4*(deg x 14 i+2*deg x 16 i+3*deg x 18 i)) ∧
    (D x i j = 22 → score x i = deg x 14 i ∧ deg x 18 i = 0) ∧
    (D x i j = 24 → score x i = deg x 14 i - 9 ∧ deg x 18 i = 0 ∧ H x i = (m:ℤ)-4*deg x 14 i) := by
  have := farIso g h; have := deg_nn x 20 i; have := deg_nn x 22 i; have := deg_nn x 24 i
  have u := degHere x i j; rw [rowH g]; unfold score; refine ⟨?_,?_,?_⟩ <;> intro e <;> rw [e] at u <;> omega
lemma solo (x : Code m) (h : ∀ j, D x i j < 20) : score x i = 3*deficit x i + deg x 14 i := by
  have z (r : ℤ) (hr : 20 ≤ r) : deg x r i = 0 := by
    apply sum_eq_zero; intro j _; unfold E; have := h j; split <;> omega
  simp only [score,z 20 (by decide),z 22 (by decide),z 24 (by decide),deficit]; ring

abbrev R := Fin 55
noncomputable def hot (x : Code 55) := univ.filter fun i => 20 ≤ D x i (mate x i) ∧ 26 ≤ H x i + H x (mate x i)
noncomputable def flag (x : Code 55) (i : R) : ℤ := if i ∈ hot x then 1 else 0
lemma flagSum (x : Code 55) : ∑ i, flag x i = ((hot x).card:ℤ) := by simp [flag]
lemma hotMate {x : Code 55} (g : Good x) (i : R) : mate x i ∈ hot x ↔ i ∈ hot x := by
  simp [hot,invM g,Dsymm x (mate x i) i,add_comm]

lemma scoreLow {x : Code 55} (g : Good x) (i : R) :
    0 ≤ score x i + score x (mate x i) ∨
      30 - 4*(score x i + score x (mate x i)) ≤ H x i + H x (mate x i) := by
  rcases matchCases x i with ⟨h,z⟩|e
  · rw [h,solo x z]; have := cap18 g i; have := deg_nn x 14 i; unfold deficit; omega
  generalize hx : mate x i = j at *
  have ni : i ≠ j := by rintro rfl; rw [Dself] at e; omega
  have p := isoInfo g e; have q := isoInfo g (i:=j) (j:=i) (by rw [Dsymm]; exact e)
  rw [Dsymm x j i] at q
  have := deg_nn x 14 i; have := deg_nn x 14 j
  rcases (show D x i j = 20 ∨ D x i j = 22 ∨ D x i j = 24 by have := lengths g i j ni; omega) with v|v|v
  · have := edge20 g v; obtain ⟨a,b⟩ := p.1 v; obtain ⟨c,d⟩ := q.1 v; omega
  · have := p.2.1 v; have := q.2.1 v; omega
  · have := p.2.2 v; have := q.2.2 v; omega

lemma hotGram {x : Code 55} (g : Good x) :
    ∑ a, vec x (hot x) a ^ 2 ≤ ((hot x).card:ℤ)*((hot x).card+8:ℤ) := by
  simp only [sq,crossVec]
  have row (i : R) (hi : i ∈ hot x) : ∑ j ∈ hot x, dot x i j ≤ ((hot x).card:ℤ)+8 := by
    have hm := (hotMate g i).mpr hi; have far := (mem_filter.mp hi).2.1
    have u (j : R) (_hj : j ∈ hot x) : dot x i j ≤ 1 + (if j=i then 24 else 0) - (if j=mate x i then 16 else 0) := by
      by_cases a : j=i
      · subst j; have ni : i ≠ mate x i := by intro e; rw [← e,Dself] at far; omega
        simp [dot_dist,Dself,ni]
      by_cases b : j=mate x i
      · subst j; rw [dot_dist]; split_ifs <;> omega
      simp [a,b,dotMax g (Ne.symm a)]
    exact (sum_le_sum u).trans (by simp [sum_add_distrib,sum_sub_distrib,hi,hm]; omega)
  simpa using sum_le_sum row

lemma hotProjection {x : Code 55} (g : Good x) (r : ℤ) (hr : 0 ≤ r) (k : ℤ) (hk : k = 0 ∨ k = 4) :
    26*r*(hot x).card - 2*k*r*S x ≤ r^2*A x + ((hot x).card:ℤ)*((hot x).card+8:ℤ) := by
  let f (i : R) := (if i ∈ hot x then H x i else 0) + k*score x i
  have row (i : R) : 26*flag x i ≤ f i + f (mate x i) := by
    unfold f flag; simp only [hotMate g]; have l := scoreLow g i
    have kl : k*score x i + k*score x (mate x i) = 0 ∨ k*score x i + k*score x (mate x i) = 4*(score x i + score x (mate x i)) := by rcases hk with hk|hk <;> rw [hk] <;> omega
    by_cases h : i ∈ hot x
    · simp only [h,ite_true]; have := (mem_filter.mp h).2.2; omega
    simp only [h,ite_false]; rcases matchCases x i with ⟨id,z⟩|e
    · rw [id,solo x z] at kl ⊢; unfold deficit at kl ⊢; have := cap18 g i; have := deg_nn x 14 i; omega
    have u : H x i + H x (mate x i) < 26 := by simp [hot,e] at h; exact h
    omega
  have b := sum_le_sum (s:=univ) (fun i _ => row i)
  rw [pairSum g,← mul_sum,flagSum] at b
  unfold f at b; rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum] at b
  have eq : ∑ i ∈ hot x, H x i = ∑ a, vec x (hot x) a * s x a := by
    unfold H vec; rw [sum_comm]; simp only [sum_mul]
  rw [eq] at b
  have t := sum_nonneg (s:=univ) (fun a _ => show 0 ≤ vec x (hot x) a ^ 2 -
      2*r*(vec x (hot x) a*s x a) + r^2*s x a^2 by nlinarith only [sq_nonneg (vec x (hot x) a-r*s x a)])
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at t
  unfold S A; nlinarith only [t,hotGram g,mul_le_mul_of_nonneg_left b hr]
end A25