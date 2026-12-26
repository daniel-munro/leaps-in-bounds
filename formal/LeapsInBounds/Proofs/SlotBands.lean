module
public import LeapsInBounds.Proofs.MapFoldingExtension
public import LeapsInBounds.Proofs.CyclicFold

/-! Arbitrary finite band slot order. Work against the unchanged trusted definitions. -/
@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
open LeapsInBounds.Folding
open LeapsInBounds.Proofs.MapFoldingExtension (cross_cases rankEquiv rankEquiv_lt rankEquiv_cross)

theorem block_lt {p a b x y : ℕ} (hx : x < p) (hy : y < p)
    (h : a < b) : p*a+x < p*b+y := by
  have hb : a+1 ≤ b := by omega
  have hmul := Nat.mul_le_mul_left p hb
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

theorem block_lt_iff {p a b x y : ℕ} (hx : x < p) (hy : y < p)
    (h : a ≠ b) : p*a+x < p*b+y ↔ a < b := by
  refine ⟨fun hh => ?_, block_lt hx hy⟩
  by_contra hn
  have hb : b < a := by omega
  have hh' := block_lt hy hx hb
  omega

theorem block_eq {p a b x y : ℕ} (hx : x < p) (hy : y < p)
    (h : p*a+x = p*b+y) : a = b ∧ x = y := by
  have hbase : a = b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hh | hh
    · have hlt := block_lt hx hy hh; omega
    · have hlt := block_lt hy hx hh; omega
  subst b
  omega

theorem cross_blocks {p a b c d x y z w : ℕ}
    (hx : x < p) (hy : y < p) (hz : z < p) (hw : w < p)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Cross (p*a+x) (p*b+y) (p*c+z) (p*d+w) ↔ Cross a b c d := by
  rw [cross_cases, cross_cases]
  simp only [block_lt_iff hx hy hab, block_lt_iff hy hx (Ne.symm hab),
    block_lt_iff hx hz hac, block_lt_iff hz hx (Ne.symm hac),
    block_lt_iff hx hw had, block_lt_iff hw hx (Ne.symm had),
    block_lt_iff hy hz hbc, block_lt_iff hz hy (Ne.symm hbc),
    block_lt_iff hy hw hbd, block_lt_iff hw hy (Ne.symm hbd),
    block_lt_iff hz hw hcd, block_lt_iff hw hz (Ne.symm hcd)]

theorem cross_nesting {p a b x y z w : ℕ}
    (hx : x < p) (hy : y < p) (hz : z < p) (hw : w < p)
    (hab : a ≠ b) (hxy : x+y+1=p) (hzw : z+w+1=p) :
    ¬ Cross (p*a+x) (p*b+y) (p*a+z) (p*b+w) := by
  rw [cross_cases]
  simp only [block_lt_iff hx hy hab, block_lt_iff hy hx (Ne.symm hab),
    block_lt_iff hx hw hab, block_lt_iff hw hx (Ne.symm hab),
    block_lt_iff hz hy hab, block_lt_iff hy hz (Ne.symm hab),
    block_lt_iff hz hw hab, block_lt_iff hw hz (Ne.symm hab),
    Nat.add_lt_add_iff_left]
  omega

theorem cross_local {p a x y z w : ℕ} :
    Cross (p*a+x) (p*a+y) (p*a+z) (p*a+w) ↔ Cross x y z w := by
  rw [cross_cases, cross_cases]
  simp only [Nat.add_lt_add_iff_left]

theorem reflect_lt {p a b : ℕ} (ha : a<p) (hb : b<p) :
    p-1-a < p-1-b ↔ b<a := by omega

theorem cross_reflect {p x y z w : ℕ}
    (hx : x<p) (hy : y<p) (hz : z<p) (hw : w<p) :
    Cross (p-1-x) (p-1-y) (p-1-z) (p-1-w) ↔ Cross x y z w := by
  rw [cross_cases, cross_cases]
  simp only [reflect_lt hx hy, reflect_lt hy hx, reflect_lt hx hz, reflect_lt hz hx,
    reflect_lt hx hw, reflect_lt hw hx, reflect_lt hy hz, reflect_lt hz hy,
    reflect_lt hy hw, reflect_lt hw hy, reflect_lt hz hw,reflect_lt hw hz]
  tauto

theorem cross_two_local {p a b x y z w : ℕ}
    (hx : x < p) (hy : y < p) (hz : z < p) (hw : w < p)
    (hab : a ≠ b) :
    ¬ Cross (p*a+x) (p*a+y) (p*b+z) (p*b+w) := by
  rw [cross_cases]
  simp only [block_lt_iff hx hz hab, block_lt_iff hz hx (Ne.symm hab),
    block_lt_iff hx hw hab, block_lt_iff hw hx (Ne.symm hab),
    block_lt_iff hy hz hab, block_lt_iff hz hy (Ne.symm hab),
    block_lt_iff hy hw hab, block_lt_iff hw hy (Ne.symm hab),
    Nat.add_lt_add_iff_left]
  omega

/-- A local pair cannot alternate with an external pair when its block is
    distinct from both external endpoint blocks. -/
theorem cross_local_external {p a b c x y z w : ℕ}
    (hx : x < p) (hy : y < p) (hz : z < p) (hw : w < p)
    (hab : a ≠ b) (hac : a ≠ c) :
    ¬ Cross (p*a+x) (p*a+y) (p*b+z) (p*c+w) := by
  rw [cross_cases]
  simp only [block_lt_iff hx hz hab, block_lt_iff hz hx (Ne.symm hab),
    block_lt_iff hx hw hac, block_lt_iff hw hx (Ne.symm hac),
    block_lt_iff hy hz hab, block_lt_iff hz hy (Ne.symm hab),
    block_lt_iff hy hw hac, block_lt_iff hw hy (Ne.symm hac),
    Nat.add_lt_add_iff_left]
  omega

/-- If one external endpoint is in a local band's block, a crossing occurs
    exactly when that endpoint is strictly between the local pair. -/
theorem cross_at_seam {p a b x y z w : ℕ}
    (hx : x < p) (hy : y < p) (hz : z < p) (hw : w < p)
    (hab : a ≠ b) :
    Cross (p*a+x) (p*a+y) (p*b+z) (p*a+w) ↔
      (x < w ∧ w < y) ∨ (y < w ∧ w < x) := by
  rw [cross_cases]
  simp only [block_lt_iff hx hz hab, block_lt_iff hz hx (Ne.symm hab),
    block_lt_iff hy hz hab, block_lt_iff hz hy (Ne.symm hab),
    block_lt_iff hw hz hab, block_lt_iff hz hw (Ne.symm hab),
    Nat.add_lt_add_iff_left]
  omega

end LeapsInBounds.Proofs.BoundaryBand
