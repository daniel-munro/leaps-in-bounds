module
public import LeapsInBounds.Proofs.ThirdGrowth

/-!
A quantitative form of the two-row improvement. Either the stronger
row has residual width at least n-5/2 and can be duplicated directly, or
the one-row extension is stronger. Both moves gain at least 8/n³ relatively.
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.Third
open Matrix Finset

set_option maxHeartbeats 1500000

variable {I : Type} [Fintype I] [DecidableEq I] {n x : ℝ} {S : Set ℝ}
variable {B : Matrix I I ℝ} {v w : I → ℝ}

/-- A large entry or a proposed pair of twins with incompatible neighbours. -/
def flaw (x : ℝ) (v w : I → ℝ) : Prop :=
  x ≤ -5 ∨ 5 ≤ x ∨ (x = 3 ∧ ∃ i, (v i - w i)^2 = 16)

theorem cross (hn : 23 ≤ n) (h : Good n S B) (hf : flaw x v w) :
    width n B v + width n B w - 2*(n-3) + 16/n ≤ 2*|x - innerB B v w| := by
  have hp : 0 < n := by linarith
  have hq : 16/n ≤ 4 := (div_le_iff₀ hp).mpr (by linarith)
  unfold width
  rcases hf with hx|hx|⟨hx,i,he⟩
  · have e := innerB_nonneg h.pd (v+w)
    rw [innerB_add h.pd] at e
    linarith [neg_le_abs (x - innerB B v w)]
  · have e := innerB_nonneg h.pd (v-w)
    rw [innerB_sub h.pd] at e
    linarith [le_abs_self (x - innerB B v w)]
  · have e : 16/n ≤ innerB B (v-w) (v-w) := by
      rw [div_le_iff₀ hp, mul_comm, ← he]
      exact innerB_cauchy h (v-w) i
    rw [innerB_sub h.pd] at e
    linarith [le_abs_self (x - innerB B v w)]

theorem high_gain (hn : 23 ≤ n) {a d c : ℝ} (hd : 0 < d) (ha : a ≤ n) (he : d ≤ a)
    (ha' : n-3+1/2 ≤ a) (hc : a+d-2*(n-3)+16/n ≤ 2*|c|) :
    (n^3+8)*(a*d-c^2) ≤ n^3*((n-3)*(2*a-(n-3))) := by
  have hp : 0 < n := by linarith
  have hu : 0 ≤ n-3 := by linarith
  have he' : 1/2 ≤ a - (n-3) := by linarith
  have hp' : 0 ≤ a - (n-3) := by linarith
  have hg : 8/n ≤ (n-3)*(2*a-(n-3)) - (a*d-c^2) := by
    have hb := mul_le_mul_of_nonneg_left hc hp'
    have hj := mul_le_mul_of_nonneg_right he' (show 0 ≤ 16/n by positivity)
    have hh := sq_nonneg (|c| - (a-(n-3)))
    rw [sub_sq,sq_abs] at hh
    have eq : 8/n = 1/2 * (16/n) := by ring
    rw [eq]
    linarith [mul_nonneg hu (sub_nonneg.mpr he)]
  have ht : a*d-c^2 ≤ n^2 := by
    have hm := mul_le_mul ha (he.trans ha) hd.le hp.le
    linarith [sq_nonneg c]
  have hi := mul_le_mul_of_nonneg_left hg (show 0 ≤ n^3 by positivity)
  rw [show n^3*(8/n) = 8*n^2 by field_simp] at hi
  linarith

theorem low_gain (hn : 23 ≤ n) {m : ℕ} (hm : (m:ℝ) ≤ n) :
    (n^3+8)*(n-3+1/2) ≤ n^3 * ratio n m := by
  have hp : 0 < n := by linarith
  have hu : 0 < n-3 := by linarith
  have hb : n-3+2/3 ≤ ratio n m := by
    unfold ratio
    rw [add_le_add_iff_left, le_div_iff₀ (by positivity)]
    linarith
  have hsq : 48 ≤ n^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ n^3 by positivity),
    mul_le_mul_of_nonneg_left hsq hp.le]

def Boost (n : ℝ) (S : Set ℝ) (I : Type) [Fintype I] [DecidableEq I] (d : ℝ) : Prop :=
  ∃ C : Matrix I I ℝ, Good n S C ∧ (n^3+8)*d ≤ n^3*C.det

theorem Boost.sub {J : Type} [Fintype J] [DecidableEq J] {d : ℝ} (h : Boost n S I d)
    (e : J ≃ I) : Boost n S J d := by
  obtain ⟨C,hg,he⟩ := h
  exact ⟨_,hg.sub e.injective,by rw [det_submatrix_equiv_self]; exact he⟩

theorem boost_ordered (hn : 23 ≤ n) (hs : 3 ∈ S) (hm : ((Fintype.card (Unit ⊕ I)):ℝ) ≤ n)
    (hv : Good n S (border n B v)) (hw : Good n S (border n B w)) {c : ℝ}
    (hc : width n B v + width n B w - 2*(n-3) + 16/n ≤ 2*|c|)
    (he : width n B w ≤ width n B v) :
    Boost n S (Fin 2 ⊕ I) (B.det * (width n B v * width n B w - c^2)) := by
  have hb := (border_tail hv).pd
  have hp : 0 < n := by linarith
  rcases le_total (n-3+1/2) (width n B v) with ha|ha
  · have hg := clone_good (by linarith : 3 < n) hs hv (by linarith)
    refine ⟨_,hg,?_⟩
    rw [det_clone hb, mul_left_comm, mul_left_comm (n^3) B.det]
    exact mul_le_mul_of_nonneg_left
      (high_gain hn (width_pos hw hb) (width_le hb _ _) he ha hc) hb.det_pos.le
  · apply Boost.sub (e := (duo I).symm)
    obtain ⟨C,z,hg,hc',_⟩ := extend (by linarith : 11 ≤ n) hs _ rfl hv
    refine ⟨_,hg,?_⟩
    apply le_trans _ (mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ n^3))
    rw [det_border hb, mul_left_comm (n^3+8) B.det, mul_left_comm (ratio n _) B.det,
      mul_left_comm (n^3) B.det]
    apply mul_le_mul_of_nonneg_left _ hb.det_pos.le
    have hk := width_pos hv hb
    have hj := mul_le_mul_of_nonneg_left (he.trans ha) hk.le
    have hf := mul_le_mul_of_nonneg_right (low_gain hn hm) hk.le
    have hi := mul_le_mul_of_nonneg_left
      ((sub_le_self _ (sq_nonneg c)).trans hj) (by positivity : 0 ≤ n^3+8)
    linarith

theorem boost_pair (hn : 23 ≤ n) (hs : 3 ∈ S) (hm : ((Fintype.card (Unit ⊕ I)):ℝ) ≤ n)
    (h : Good n S (pair n x B v w)) (hf : flaw x v w) :
    Boost n S (Fin 2 ⊕ I) (pair n x B v w).det := by
  obtain ⟨hv,hw⟩ := pair_borders h
  have hb := border_tail hv
  have hc := cross hn hb hf
  rw [det_pair hb.pd]
  rcases le_total (width n B w) (width n B v) with e|e
  · exact boost_ordered hn hs hm hv hw hc e
  · rw [mul_comm (width n B v)]
    rw [add_comm (width n B v)] at hc
    exact boost_ordered hn hs hm hw hv hc e

end LeapsInBounds.Proofs.Third
