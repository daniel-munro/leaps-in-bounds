module
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases

/-!
One and two bordering rows in the Gram determinant problem in order 3 mod 4.
We keep the diagonal parameter fixed when taking a principal submatrix.
The finite set S will consist of the original off-diagonal entries together with 3.
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.Third
open Matrix Finset

set_option maxHeartbeats 1500000

variable {I J : Type}
variable {n : ℝ} {S : Set ℝ} {B : Matrix I I ℝ} {v w : I → ℝ}

def allowed (x : ℝ) : Prop := x = -1 ∨ x = 3 ∨ x ≤ -5 ∨ 5 ≤ x

structure Good (n : ℝ) (S : Set ℝ) (A : Matrix I I ℝ) : Prop where
  pd : A.PosDef
  diag : ∀ i, A i i = n
  entry : ∀ i j, i ≠ j → A i j ∈ S ∧ allowed (A i j)

theorem Good.sub (h : Good n S B) {f : J → I} (hf : Function.Injective f) :
    Good n S (B.submatrix f f) :=
  ⟨h.pd.submatrix hf, fun i => h.diag (f i),
    fun i j hij => h.entry (f i) (f j) (fun he => hij (hf he))⟩

theorem Good.symm (h : Good n S B) (i j : I) : B j i = B i j := by
  simpa using h.pd.isHermitian.apply i j

variable [Fintype I] [DecidableEq I]

def innerB (B : Matrix I I ℝ) (v w : I → ℝ) : ℝ := v ⬝ᵥ (B⁻¹ *ᵥ w)
def width (n : ℝ) (B : Matrix I I ℝ) (v : I → ℝ) : ℝ := n - innerB B v v

theorem innerB_symm (h : B.PosDef) (v w : I → ℝ) : innerB B v w = innerB B w v := by
  simpa [innerB] using h.inv.isHermitian.star_dotProduct_mulVec_comm v w

theorem innerB_nonneg (h : B.PosDef) (v : I → ℝ) : 0 ≤ innerB B v v := by
  simpa [innerB] using h.inv.posSemidef.dotProduct_mulVec_nonneg v

theorem innerB_sub (h : B.PosDef) (v w : I → ℝ) :
    innerB B (v-w) (v-w) = innerB B v v + innerB B w w - 2 * innerB B v w := by
  simp only [innerB, mulVec_sub, sub_dotProduct, dotProduct_sub]
  have e := innerB_symm h v w
  unfold innerB at e
  rw [e]
  ring

theorem innerB_add (h : B.PosDef) (v w : I → ℝ) :
    innerB B (v+w) (v+w) = innerB B v v + innerB B w w + 2 * innerB B v w := by
  simp only [innerB, mulVec_add, add_dotProduct, dotProduct_add]
  have e := innerB_symm h v w
  unfold innerB at e
  rw [e]
  ring

theorem innerB_cauchy (h : Good n S B) (v : I → ℝ) (i : I) :
    (v i)^2 ≤ n * innerB B v v := by
  have p := h.pd.star_dotProduct_mulVec_mul_le (Pi.single i 1) (B⁻¹ *ᵥ v)
  have e : B *ᵥ (B⁻¹ *ᵥ v) = v := by
    rw [mulVec_mulVec, mul_nonsing_inv B (isUnit_iff_ne_zero.mpr h.pd.det_pos.ne'), one_mulVec]
  rw [e] at p
  simpa [innerB, pow_two, mulVec_single, h.diag, dotProduct_comm (B⁻¹ *ᵥ v)] using p

def oneRow (v : I → ℝ) : Matrix Unit I ℝ := of fun _ => v
def border (n : ℝ) (B : Matrix I I ℝ) (v : I → ℝ) : Matrix (Unit ⊕ I) (Unit ⊕ I) ℝ :=
  fromBlocks (of fun _ _ => n) (oneRow v) (oneRow v)ᴴ B

def twoRows (v w : I → ℝ) : Matrix (Fin 2) I ℝ :=
  of fun i => if i = 0 then v else w
def corner (n x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := of fun i j => if i = j then n else x
def pair (n x : ℝ) (B : Matrix I I ℝ) (v w : I → ℝ) :
    Matrix (Fin 2 ⊕ I) (Fin 2 ⊕ I) ℝ :=
  fromBlocks (corner n x) (twoRows v w) (twoRows v w)ᴴ B

theorem prod_entry (C : Matrix J I ℝ) (B : Matrix I I ℝ) (i j : J) :
    (C * B⁻¹ * Cᴴ) i j = innerB B (C i) (C j) := by
  rw [innerB, dotProduct_mulVec, ← mul_apply_eq_vecMul]
  rw [Matrix.mul_apply]
  simp [dotProduct]

theorem det_border (h : B.PosDef) (n : ℝ) (v : I → ℝ) :
    (border n B v).det = B.det * width n B v := by
  let _ := h.isUnit.invertible
  rw [border, det_fromBlocks₂₂, invOf_eq_nonsing_inv, det_unique (n := Unit),
    Matrix.sub_apply, prod_entry]
  rfl

theorem det_pair (h : B.PosDef) (n x : ℝ) (v w : I → ℝ) :
    (pair n x B v w).det =
      B.det * (width n B v * width n B w - (x - innerB B v w)^2) := by
  let _ := h.isUnit.invertible
  rw [pair, det_fromBlocks₂₂, invOf_eq_nonsing_inv, det_fin_two]
  have r0 : twoRows v w 0 = v := rfl
  have r1 : twoRows v w 1 = w := rfl
  simp only [Matrix.sub_apply,prod_entry,corner,r0,r1,of_apply,ite_true,ite_false,
    zero_ne_one, one_ne_zero,width,innerB_symm h w v, sq]

theorem det_clone (h : B.PosDef) (n : ℝ) (v : I → ℝ) :
    (pair n 3 B v v).det = B.det * ((n-3)*(2*width n B v-(n-3))) := by
  rw [det_pair h, width]
  ring

theorem width_pos (h : Good n S (border n B v)) (hb : B.PosDef) : 0 < width n B v := by
  have e := h.pd.det_pos
  rw [det_border hb] at e
  exact pos_of_mul_pos_right e hb.det_pos.le

theorem width_le (h : B.PosDef) (n : ℝ) (v : I → ℝ) : width n B v ≤ n :=
  sub_le_self _ (innerB_nonneg h v)

omit [Fintype I] [DecidableEq I] in
theorem border_tail (h : Good n S (border n B v)) : Good n S B := by
  exact h.sub (f := Sum.inr) Sum.inr_injective

omit [Fintype I] [DecidableEq I] in
theorem border_row (h : Good n S (border n B v)) (i : I) : v i ∈ S ∧ allowed (v i) :=
  h.entry (.inl ()) (.inr i) (by simp)

theorem clone_good (hn : 3 < n) (hs : 3 ∈ S)
    (h : Good n S (border n B v)) (ha : n-3 ≤ width n B v) :
    Good n S (pair n 3 B v v) := by
  have hb := border_tail h
  have eq : corner n 3 - twoRows v v * B⁻¹ * (twoRows v v)ᴴ =
      (n-3) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (width n B v - (n-3)) • vecMulVec (fun _ => (1 : ℝ)) (star (fun _ => (1 : ℝ))) := by
    ext i j
    have e (k : Fin 2) : twoRows v v k = v := by ext; simp [twoRows]
    rw [Matrix.sub_apply, prod_entry, e, e]
    simp [corner, Matrix.one_apply, vecMulVec, width]
    split <;> ring
  have hp : (pair n 3 B v v).PosSemidef := by
    let _ := hb.pd.isUnit.invertible
    rw [pair, hb.pd.fromBlocks₂₂, eq]
    exact (PosSemidef.one.smul (sub_nonneg.mpr hn.le)).add
      ((posSemidef_vecMulVec_self_star _).smul (sub_nonneg.mpr ha))
  refine ⟨hp.posDef_iff_det_ne_zero.mpr ?_, ?_, ?_⟩
  · rw [det_clone hb.pd]
    exact (mul_pos hb.pd.det_pos (mul_pos (by linarith) (by linarith))).ne'
  · rintro (i | i)
    · simp [pair,corner]
    · exact hb.diag i
  · rintro (i | i) (j | j) he
    · have hij : i ≠ j := by simpa using he
      simp only [pair, fromBlocks_apply₁₁, corner, of_apply, ite_eq_right hij]
      exact ⟨hs, Or.inr (Or.inl rfl)⟩
    · simpa [pair,twoRows] using border_row h j
    · simpa [pair,twoRows] using border_row h i
    · exact hb.entry i j (by simpa using he)

end LeapsInBounds.Proofs.Third
