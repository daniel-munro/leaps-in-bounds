module

public import LeapsInBounds.Proofs.BookRamsey614.Nineteen.Cost
public import LeapsInBounds.Proofs.BookRamsey614.Nineteen.Charge

@[expose] public section

/-!
# Local inequalities and missing neighbours
-/

namespace LeapsInBounds.Proofs.BookRamsey614.Nineteen

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {N : ℕ} {s : ℤ}
variable {A : Fin N → Fin N → ℤ}

def miss (A : Fin N → Fin N → ℤ) (o x : Fin N) :=
  5 - ((cdeg A (H A o) x + cdeg A (Q A o) x) + cdeg A (G A o) x)

theorem local_high (p q : ℤ) (hq : 0 ≤ q) (u : p+q ≤ 5) :
    25 ≤ p*p+(p+5)*q + 9*(5-(p+q)) := by
  by_cases e : p ≤ 4
  · nlinarith [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr u)]
  · have : p = 5 := by omega
    have : q = 0 := by omega
    nlinarith

variable (h : Avoiding 5 s A)
include h

theorem cdeg_nn (S : Finset (Fin N)) (i : Fin N) : 0 ≤ cdeg A S i :=
  sum_nonneg fun j _ => BookRamseyRow4.A_nonneg h i j

theorem cdeg_full (o i : Fin N) : cdeg A (redNeighbors A o) i = common A o i := by
  unfold cdeg redNeighbors common
  rw [sum_filter]
  refine sum_congr rfl fun j _ => ?_
  rcases h.binary o j with v|v <;> simp [v,h.symm j i]

theorem lower (o : Fin N) :
    2*(25*((H A o).card:ℤ)-10*(M A o).card) ≤ charge A o + 18*(B A o + 5*(X A o).card) := by
  have eq (x : Fin N) : miss A o x = b A o x + cdeg A (X A o) x := by
    have t := split (A:=A) o (A x)
    have r : cdeg A (G A o) x = cdeg A (L A o) x + cdeg A (M A o) x :=
      sum_union (part A o).2.1
    rw [miss,b,← cdeg_full h,r]
    unfold cdeg
    linarith
  have pos (x : Fin N) (hx : A o x = 1) : 0 ≤ miss A o x := by
    rw [eq]
    exact add_nonneg (sub_nonneg.mpr (h.red_cap _ _ hx)) (cdeg_nn h _ _)
  have cap : (∑ x ∈ X A o, cdeg A (redNeighbors A o) x) ≤ (X A o).card*(5:ℤ) := by
    have v := sum_le_sum (s:=X A o) fun x hx =>
      (cdeg_full h o x).le.trans (h.red_cap _ _ (mem_redNeighbors.mp (mem_sdiff.mp hx).1))
    rwa [sum_const,nsmul_eq_mul] at v
  have tot : (∑ x ∈ redNeighbors A o, miss A o x) = B A o + ∑ x ∈ X A o, cdeg A (redNeighbors A o) x := by
    simp_rw [eq]
    rw [sum_add_distrib,bridge h]
    rfl
  rw [split o (miss A o)] at tot
  have ch (x : Fin N) (hx : x ∈ H A o) : 50 ≤ ph A o x + 18*miss A o x := by
    have t := pos x (mem_H.mp hx).1
    unfold miss at *
    have u := local_high _ _ (cdeg_nn h (G A o) x) (sub_nonneg.mp t)
    dsimp [ph]
    linarith
  have cl (x : Fin N) (hx : x ∈ L A o) : 0 ≤ pl A o x + 18*miss A o x := by
    have t := pos x (mem_L.mp hx).1
    have u : 0 ≤ 9-cdeg A (H A o) x := by
      unfold miss at t
      linarith [cdeg_nn h (G A o) x,cdeg_nn h (Q A o) x]
    have q := mul_nonneg t u
    unfold miss at *
    dsimp [pl]
    linarith
  have cm (x : Fin N) (hx : x ∈ M A o) : -20 ≤ pm A o x + 18*miss A o x := by
    dsimp [pm]
    nlinarith [pos x (mem_M.mp hx).1,BookRamseyRow4.quad_ge (cdeg A (H A o) x) 4]
  have cx : 0 ≤ ∑ x ∈ X A o, miss A o x :=
    sum_nonneg fun x hx => pos x (mem_redNeighbors.mp (mem_sdiff.mp hx).1)
  have cq : 0 ≤ ∑ x ∈ Q A o, miss A o x :=
    sum_nonneg fun x hx => pos x (mem_Q.mp hx).1
  have u := sum_le_sum ch
  have v := sum_le_sum cl
  have w := sum_le_sum cm
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at u v w
  unfold charge
  linarith only [u,v,w,cx,cq,tot,cap]

omit h in
theorem finish {i j m q x b : ℤ} (hj : 0 ≤ j) (hm : 0 ≤ m) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (hb : 0 ≤ b) (sz : i+j+m+q+x=20 ∨ i+j+m+q+x=19)
    (lim : 7*b+6*(j+2*m+4*q+5*x) ≤ 88) :
    upper i (j+m) q + 9*(b+5*x) < 25*i-10*m := by
  have hq' : q ≤ 3 := by omega
  have hx' : x ≤ 2 := by omega
  have rel : b+j+2*m+4*q+5*x ≤ 14 := by omega
  unfold upper
  rcases sz with u|u
  · rw [show i=20-j-m-q-x by omega]
    interval_cases q <;> interval_cases x <;> ring_nf <;> omega
  · rw [show i=19-j-m-q-x by omega]
    interval_cases q <;> interval_cases x <;> ring_nf <;> omega

theorem no_top (o : Fin N) (mx : ∀ x, deg A x ≤ deg A o) (hk : top s A o) : False := by
  have sz := size_eq h o
  have lim := raw h hk mx
  have w := min_loss mx
  have t := finish (by positivity) (by positivity) (by positivity) (by positivity)
    (nonnegB h o) (i:=((H A o).card:ℤ)) (j:=((L A o).card:ℤ)) (m:=((M A o).card:ℤ))
    (q:=((Q A o).card:ℤ)) (x:=((X A o).card:ℤ))
    (by rcases hk with ⟨_,_,e⟩|⟨_,_,e⟩ <;> omega) (by omega)
  have u := path_bound h hk
  rw [G,card_union_of_disjoint (part A o).2.1,Nat.cast_add] at u
  linarith only [u,lower h o,t]

end LeapsInBounds.Proofs.BookRamsey614.Nineteen
