module
public import LeapsInBounds.Proofs.ThirdStructure

/-!
Determinant of an Ehlich block form. Work with the full set of labels,
so unused labels contribute the factor n-3. The product rolls over by
the Weinstein–Aronszajn identity, then a rank-one factor remains.
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.Third
open Matrix Finset

set_option maxHeartbeats 1500000

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℝ} {A : Matrix I I ℝ}

def q (u : ℝ) (a : ℕ) : ℝ := u + 4 * (a:ℝ)
def r (u : ℝ) (a : ℕ) : ℝ := a / q u a
def count (f : I → I) (i : I) : ℕ := #{j | f j = i}
def incidence (f : I → I) : Matrix I I ℝ := of fun i j => if f i = j then 1 else 0
def weight (f : I → I) : Matrix I I ℝ := of fun i j => (if i = f j then 4 else 0) - 1

theorem sum_count (f : I → I) : ∑ i, count f i = Fintype.card I := by
  simp only [count, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

omit [Fintype I] [DecidableEq I] in
theorem qpos {u : ℝ} (hu : 0 < u) (a : ℕ) : 0 < q u a := by
  unfold q
  positivity

theorem det_roll {u : ℝ} (hu : 0 < u) (H W : Matrix I I ℝ) :
    (u • (1 : Matrix I I ℝ) + H * W).det =
      (u • (1 : Matrix I I ℝ) + W * H).det := by
  have ht := det_one_add_mul_comm (u⁻¹ • H) W
  have he := congrArg (fun z : ℝ => u^(Fintype.card I) * z) ht
  simp only [Matrix.smul_mul, Matrix.mul_smul] at he
  rw [← Matrix.det_smul, ← Matrix.det_smul, smul_add, smul_add, smul_inv_smul₀ hu.ne',
    smul_inv_smul₀ hu.ne'] at he
  exact he

theorem weight_entry (f : I → I) (i j : I) :
    (weight f * incidence f) i j = ((if i = j then 4 else 0) - 1) * (count f j : ℝ) := by
  rw [Matrix.mul_apply]
  have eq (k : I) : weight f i k * incidence f k j =
      if f k = j then (if i = j then 4 else 0) - 1 else 0 := by
    by_cases he : f k = j <;> simp [weight,incidence,he]
  simp only [eq,← Finset.sum_filter,sum_const,nsmul_eq_mul,count]
  ring

theorem factor {u : ℝ} (hu : 0 < u) (f : I → I) :
    u • (1 : Matrix I I ℝ) + weight f * incidence f =
      (1 + replicateCol Unit (fun _ => (1:ℝ)) *
        replicateRow Unit (fun i => -r u (count f i))) *
        diagonal (fun i => q u (count f i)) := by
  ext i j
  rw [Matrix.add_apply,weight_entry, Matrix.mul_diagonal, Matrix.add_apply,
    Matrix.smul_apply,Matrix.mul_apply]
  simp [replicateCol,replicateRow, Matrix.one_apply,r]
  have hq := (qpos hu (count f j)).ne'
  by_cases he : i = j
  · subst i
    simp only [ite_true]
    field_simp
    unfold q
    ring
  · simp only [ite_eq_right he]
    field_simp
    ring

theorem det_formula (hn : 3 < n) (h : Pattern n A) :
    ∃ b : I → ℕ, (∑ i, b i) = Fintype.card I ∧
      A.det = (∏ i, q (n-3) (b i)) * (1 - ∑ i, r (n-3) (b i)) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨count f,sum_count f,?_⟩
  have he : A = (n-3) • (1 : Matrix I I ℝ) + incidence f * weight f := by
    ext i j
    rw [hf, Matrix.add_apply, Matrix.smul_apply,Matrix.mul_apply]
    simp [incidence,weight, Matrix.one_apply, ite_mul]
    split_ifs <;> ring
  rw [he, det_roll (sub_pos.mpr hn), factor (sub_pos.mpr hn), det_mul,
    det_diagonal, det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct,sum_neg_distrib,sub_eq_add_neg, mul_comm]

end LeapsInBounds.Proofs.Third
