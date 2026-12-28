module
public import LeapsInBounds.Proofs.ThirdBorder

/-!
Relabelling operations for a single pivot and two pivots. An extension
may replace its tail. Its determinant is compared to both the input and
the replacement tail, so the same inequality is available at the next step.
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.Third
open Matrix Finset

set_option maxHeartbeats 1500000

variable {I J : Type}
variable {n : ℝ} {S : Set ℝ} {B : Matrix I I ℝ} {v w : I → ℝ}

def pivot [DecidableEq I] (i : I) : Unit ⊕ {j // j ≠ i} ≃ I :=
  ((Equiv.sumComm _ _).trans (Equiv.optionEquivSumPUnit _).symm).trans
    (Equiv.optionSubtypeNe i)

@[simp] theorem pivot_left [DecidableEq I] (i : I) : pivot i (.inl ()) = i := rfl

@[simp] theorem pivot_right [DecidableEq I] (i : I) (j : {k // k ≠ i}) :
    pivot i (.inr j) = (j : I) := rfl

def duo (I : Type) : Unit ⊕ Unit ⊕ I ≃ Fin 2 ⊕ I where
  toFun
    | .inl _ => .inl 0
    | .inr (.inl _) => .inl 1
    | .inr (.inr i) => .inr i
  invFun
    | .inl i => if i = 0 then .inl () else .inr (.inl ())
    | .inr i => .inr (.inr i)
  left_inv := by rintro (_|(_|i)) <;> rfl
  right_inv := by
    rintro (i|i)
    · fin_cases i <;> rfl
    · rfl

def attach (x : ℝ) (v : I → ℝ) : Unit ⊕ I → ℝ := Sum.elim (fun _ => x) v

theorem duo_relabel (n x : ℝ) (B : Matrix I I ℝ) (v w : I → ℝ) :
    (pair n x B v w).submatrix (duo I) (duo I) =
      border n (border n B w) (attach x v) := by
  ext (i|(_|i)) (j|(_|j)) <;>
    simp [Function.swap,duo,pair,corner,border,attach,twoRows,oneRow]

theorem border_relabel (n : ℝ) (B : Matrix I I ℝ) (v : I → ℝ) (e : J ≃ I) :
    (border n B v).submatrix ((Equiv.refl Unit).sumCongr e) ((Equiv.refl Unit).sumCongr e) =
      border n (B.submatrix e e) (v ∘ e) := by
  ext (i|i) (j|j) <;> simp [Function.swap,border,oneRow]

theorem peel {A : Matrix (Unit ⊕ I) (Unit ⊕ I) ℝ} (h : Good n S A) :
    A = border n (A.submatrix Sum.inr Sum.inr) (fun i => A (.inl ()) (.inr i)) := by
  ext (_|i) (_|j)
  · exact h.diag _
  · rfl
  · simpa [border, oneRow] using h.symm (.inl ()) (.inr i)
  · rfl

theorem peel_pair {A : Matrix (Fin 2 ⊕ I) (Fin 2 ⊕ I) ℝ} (h : Good n S A) :
    A = pair n (A (.inl 0) (.inl 1)) (A.submatrix Sum.inr Sum.inr)
      (fun i => A (.inl 0) (.inr i)) (fun i => A (.inl 1) (.inr i)) := by
  ext (i|i) (j|j)
  · fin_cases i <;> fin_cases j
    · exact h.diag _
    · rfl
    · exact h.symm _ _
    · exact h.diag _
  · fin_cases i <;> rfl
  · fin_cases j
    · simpa [Function.swap,pair,twoRows] using h.symm (.inl 0) (.inr i)
    · simpa [Function.swap,pair,twoRows] using h.symm (.inl 1) (.inr i)
  · rfl

theorem pair_borders {x : ℝ} (h : Good n S (pair n x B v w)) :
    Good n S (border n B v) ∧ Good n S (border n B w) := by
  let f (k : Fin 2) : Unit ⊕ I → Fin 2 ⊕ I := Sum.map (fun _ => k) id
  have inj (k : Fin 2) : Function.Injective (f k) := by
    rintro (a|a) (b|b) <;> simp [f]
  have he : (pair n x B v w).submatrix (f 0) (f 0) = border n B v := by
    ext (i|i) (j|j) <;> simp [Function.swap,pair,f,corner,border,oneRow,twoRows]
  have hf : (pair n x B v w).submatrix (f 1) (f 1) = border n B w := by
    ext (i|i) (j|j) <;> simp [Function.swap,pair,f,corner,border,oneRow,twoRows]
  exact ⟨he ▸ h.sub (inj 0), hf ▸ h.sub (inj 1)⟩

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def Extends (n : ℝ) (S : Set ℝ) (A : Matrix I I ℝ) (r : ℝ) : Prop :=
  ∃ (C : Matrix I I ℝ) (z : I → ℝ), Good n S (border n C z) ∧
    r * A.det ≤ (border n C z).det ∧ r * C.det ≤ (border n C z).det

theorem pull_extension (e : J ≃ I) {r : ℝ} (h : Extends n S B r) :
    Extends n S (B.submatrix e e) r := by
  obtain ⟨C,z,hg,ha,hc⟩ := h
  refine ⟨C.submatrix e e,z ∘ e,?_⟩
  rw [← border_relabel, det_submatrix_equiv_self, det_submatrix_equiv_self,
    det_submatrix_equiv_self]
  exact ⟨hg.sub (Equiv.injective _),ha,hc⟩

theorem det_second (h : B.PosDef) (n : ℝ) (v : I → ℝ) :
    (border n (border n B v) (attach 3 v)).det =
      B.det * ((n-3)*(2*width n B v-(n-3))) := by
  rw [← duo_relabel, det_submatrix_equiv_self, det_clone h]

end LeapsInBounds.Proofs.Third
