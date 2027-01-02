module

public import LeapsInBounds.Proofs.BookRamsey614.Nineteen.Classes

@[expose] public section

/-!
# One budget covering both possible sizes
-/

namespace LeapsInBounds.Proofs.BookRamsey614.Nineteen

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {N : ℕ} {s : ℤ}
variable {A : Fin N → Fin N → ℤ}

def loss (A : Fin N → Fin N → ℤ) (o : Fin N) := ∑ i ∈ redNeighbors A o, gap A o i
def b (A : Fin N → Fin N → ℤ) (o i : Fin N) := 5 - common A o i
def B (A : Fin N → Fin N → ℤ) (o : Fin N) := ∑ i ∈ redNeighbors A o, b A o i

variable (h : Avoiding 5 s A)
include h

theorem nonnegB (o : Fin N) : 0 ≤ B A o :=
  sum_nonneg fun _ hi => sub_nonneg.mpr (h.red_cap _ _ (mem_redNeighbors.mp hi))

theorem size_eq (o : Fin N) :
    ((H A o).card:ℤ) + (L A o).card + (M A o).card + (Q A o).card + (X A o).card = deg A o := by
  have r := split (A:=A) o (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,card_redNeighbors h] at r
  exact r.symm

variable {o : Fin N} (hk : top s A o) (mx : ∀ x, deg A x ≤ deg A o)
include hk mx

theorem raw : 7*B A o + 6*loss A o ≤ 88 := by
  let w := fun x => BookRamsey614.CutTheory.W (s+1) N (deg A o) 11 (common A o x) (deg A x)
  have z : 0 ≤ ∑ x ∈ redNeighbors A o, w x := by
    have t := BookRamsey614.CutTheory.rooted_row (s+1) (show Avoiding 5 (s+1-1) A by simpa using h) o 11
    unfold redNeighbors
    rw [sum_filter]
    apply t.trans
    refine sum_le_sum fun x _ => ?_
    change A o x * w x ≤ _
    rcases h.binary o x with e|e <;> simp [e]
  have u (x : Fin N) (hx : x ∈ redNeighbors A o) :
      (22-deg A o)*w x ≤ 176 - 2*deg A o*(7*b A o x + 6*gap A o x) := by
    have p : 0 ≤ b A o x := sub_nonneg.mpr (h.red_cap _ _ (mem_redNeighbors.mp hx))
    have g : 0 ≤ gap A o x := sub_nonneg.mpr (mx x)
    have f := mul_nonneg p g
    have r := BookRamseyRow4.quad_ge (b A o x) 0
    unfold w BookRamsey614.CutTheory.W
    unfold gap b at *
    rcases hk with ⟨hn,hs,hd⟩|⟨hn,hs,hd⟩ <;>
      norm_num [show (N:ℤ) = _ from congrArg Nat.cast hn,hs,hd] at f g ⊢ <;> nlinarith
  have r := sum_le_sum u
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_redNeighbors h,← mul_sum,
    sum_add_distrib,← mul_sum,← mul_sum] at r
  unfold B loss
  rcases hk with ⟨_,_,hd⟩|⟨_,_,hd⟩ <;> rw [hd] at r <;> linarith

omit hk h in
theorem min_loss :
    ((L A o).card:ℤ)+2*(M A o).card+4*(Q A o).card+5*(X A o).card ≤ loss A o := by
  have f : (∑ x ∈ H A o, gap A o x) = 0 :=
    sum_eq_zero fun _ hx => (mem_H.mp hx).2
  have l := sum_le_sum (s:=L A o) fun _ hx => (mem_L.mp hx).2.ge
  have m := sum_le_sum (s:=M A o) fun _ hx => (mem_M.mp hx).2.1
  have q := sum_le_sum (s:=Q A o) fun _ hx => (mem_Q.mp hx).2.ge
  have r : (∑ _ ∈ X A o, (5:ℤ)) ≤ ∑ x ∈ X A o, gap A o x := by
    apply sum_le_sum
    intro x hx
    have u : 0 ≤ gap A o x := sub_nonneg.mpr (mx x)
    simp only [X,mem_sdiff,F,mem_union,mem_H,mem_L,mem_M,mem_Q,mem_redNeighbors] at hx
    omega
  simp only [sum_const,nsmul_eq_mul] at l m q r
  rw [loss,split o (gap A o)]
  linarith

end LeapsInBounds.Proofs.BookRamsey614.Nineteen
