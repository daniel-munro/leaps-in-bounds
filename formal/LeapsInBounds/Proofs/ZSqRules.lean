import LeapsInBounds.Proofs.ZSqPay

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

variable {n e : ℕ} {M : Board n} {i k : Fin n}

structure Rule (n e : ℕ) where
  form : Form
  valid : Valid n e form

def lead (n e a b mu : ℕ) (p q : Weights) : Rule n e :=
  ⟨_,begin_form n e a b mu p q⟩

def plus (p : Rule n e) (m : ℕ) (side : Bool) {a : Form} (q : Valid n e a) : Rule n e :=
  if side then ⟨_,add m p.valid (turn q)⟩ else ⟨_,add m p.valid q⟩

def debit (p : Form) (w : Weights) (s : ℕ) : Form :=
  {p with left := fun i => p.left i - (s:ℤ)*w i}

theorem collect {b : ℕ} (wide : width n e b) (p : Rule n e)
    (w : Weights) (cap s : ℕ)
    (covers : ready b (debit p.form w s) = true)
    (budget : p.form.cost < (s:ℤ)*((cap:ℤ)+1)) : Known n e w cap := by
  intro M h
  have x := certified h wide covers
  have c : (s:ℤ)*total M (fun d => (w d:ℤ)) ≤ value M p.form := by
    simp only [debit,value,total,sum_sub_distrib,←mul_sum] at x ⊢
    linarith
  by_contra! y
  have r : (cap:ℤ)+1 ≤ total M (fun d => (w d:ℤ)) := y
  exact (not_le.mpr budget) ((mul_le_mul_of_nonneg_left r
    (Int.natCast_nonneg s)).trans (c.trans (p.valid h)))

theorem exclude {b : ℕ} (wide : width n e b) (p : Rule n e)
    (covers : ready b p.form = true) (budget : p.form.cost < 0) :
    UpperBound n 2 (e-1) := by
  intro M h
  by_contra! bad
  have a : Dense e M := ⟨h,by omega⟩
  exact (not_le.mpr budget) ((certified a wide covers).trans (p.valid a))

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle
