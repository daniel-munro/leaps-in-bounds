module
public import LeapsInBounds.Proofs.ThirdPivot

/-!
Extending by one row. The gain is at least u + 3u/(u+3m),
where u = n-3 and m is the size before extension. Rather than assuming a
maximizing principal submatrix, compare its border with a recursive extension,
then duplicate the leading row of whichever border has larger determinant.
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.Third
open Matrix Finset

set_option maxHeartbeats 1500000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {n : ℝ} {S : Set ℝ} {B : Matrix I I ℝ} {v : I → ℝ}

def ratio (n : ℝ) (m : ℕ) := n - 3 + 3*(n-3)/(n-3+3*(m : ℝ))

theorem ratio_gt (hn : 11 ≤ n) (m : ℕ) : n - 3 < ratio n m := by
  have h : 0 < n-3 := by linarith
  unfold ratio
  exact lt_add_of_pos_right _ (by positivity)

theorem ratio_le (hn : 11 ≤ n) (m : ℕ) : ratio n m ≤ n := by
  have h : 0 < n-3 := by linarith
  have e : 3*(n-3)/(n-3+3*(m:ℝ)) ≤ 3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  unfold ratio
  linarith

theorem ratio_step (hn : 11 ≤ n) (m : ℕ) {a : ℝ} (h : ratio n m ≤ a) :
    ratio n (m+1) * a ≤ (n-3) * (2*a - (n-3)) := by
  have hp : 0 < n-3 := by linarith
  have e : (2*(n-3) - ratio n (m+1)) * ratio n m = (n-3)^2 := by
    unfold ratio
    push_cast
    field_simp
    ring
  have g := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(n-3) - ratio n (m+1) by
    linarith [ratio_le hn (m+1)])
  linarith

theorem extend_chosen (hn : 11 ≤ n) (hs : 3 ∈ S) (m : ℕ)
    {A : Matrix (Unit ⊕ I) (Unit ⊕ I) ℝ}
    (h : Good n S (border n B v)) (hA : A.det ≤ (border n B v).det)
    (hr : ratio n m * B.det ≤ (border n B v).det) :
    Extends n S A (ratio n (m+1)) := by
  have hb := (border_tail h).pd
  have ha : ratio n m ≤ width n B v := by
    rw [det_border hb, mul_comm B.det] at hr
    exact le_of_mul_le_mul_right hr hb.det_pos
  have hc := clone_good (by linarith : 3 < n) hs h ((ratio_gt hn m).le.trans ha)
  have hg := hc.sub (duo I).injective
  rw [duo_relabel] at hg
  have ht : ratio n (m+1) * (border n B v).det ≤
      (border n (border n B v) (attach 3 v)).det := by
    rw [det_second hb, det_border hb, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ratio_step hn m ha) hb.det_pos.le
  exact ⟨border n B v, attach 3 v, hg,
    (mul_le_mul_of_nonneg_left hA (by linarith [ratio_gt hn (m+1)])).trans ht,ht⟩

theorem extend_cons (hn : 11 ≤ n) (hs : 3 ∈ S) (m : ℕ)
    (h : Good n S (border n B v)) (ih : Extends n S B (ratio n m)) :
    Extends n S (border n B v) (ratio n (m+1)) := by
  obtain ⟨D,w,hg,ha,hd⟩ := ih
  rcases le_total (border n B v).det (border n D w).det with le|le
  · exact extend_chosen hn hs m hg le hd
  · exact extend_chosen hn hs m h le_rfl (ha.trans le)

theorem extend_nil (hn : 11 ≤ n) (h : Good n S B) (hm : Fintype.card I = 0) :
    Extends n S B (ratio n 0) := by
  let _ : IsEmpty I := Fintype.card_eq_zero_iff.mp hm
  let v : I → ℝ := fun _ => 0
  have hr : ratio n 0 = n := by
    simp only [ratio, Nat.cast_zero, mul_zero, add_zero]
    have e : n - 3 ≠ 0 := by linarith
    field_simp
    ring
  have e : border n B v = n • (1 : Matrix (Unit ⊕ I) (Unit ⊕ I) ℝ) := by
    ext (_|i) (_|j)
    · simp [border]
    · exact isEmptyElim j
    · exact isEmptyElim i
    · exact isEmptyElim i
  have hg : Good n S (border n B v) := by
    rw [e]
    refine ⟨PosDef.one.smul (by linarith : 0 < n), fun i => by simp, ?_⟩
    rintro (_|i) (_|j) hij
    · exact (hij rfl).elim
    · exact isEmptyElim j
    · exact isEmptyElim i
    · exact isEmptyElim i
  refine ⟨B,v,hg,?_⟩
  rw [hr, det_border h.pd]
  simp [width,innerB,v,mul_comm]

theorem extend (hn : 11 ≤ n) (hs : 3 ∈ S) (m : ℕ)
    (hm : Fintype.card I = m) (h : Good n S B) : Extends n S B (ratio n m) := by
  induction m generalizing I with
  | zero => exact extend_nil hn h hm
  | succ m ih =>
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
    let e := pivot i
    have hd := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_unit] at hd
    have hl : Fintype.card {j // j ≠ i} = m := by omega
    have hg := h.sub e.injective
    have he : Extends n S (B.submatrix e e) (ratio n (m+1)) := by
      have eq := peel hg
      rw [eq] at hg ⊢
      exact extend_cons hn hs m hg (ih hl (border_tail hg))
    have r := pull_extension e.symm he
    have hback : (B.submatrix e e).submatrix e.symm e.symm = B := by ext; simp
    rw [hback] at r
    exact r

end LeapsInBounds.Proofs.Third
