module

public import LeapsInBounds.Proofs.C1584.Marked

/-! Incidence and ordered-pair counts, with the diagonal included.
All arithmetic is over the naturals. -/
@[expose] public section
namespace C1584
open Finset LeapsInBounds.CoveringDesign

abbrev hits (M b : Block) : ℕ := (b ∩ M).card

theorem weighted (B : Design) (M : Block) (w : Block → ℕ) :
    ∑ i ∈ M, ∑ b ∈ through B {i}, w b = ∑ b ∈ B, hits M b * w b := by
  simp only [through, singleton_subset_iff, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro b _
  rw [← sum_filter,filter_mem_eq_inter, inter_comm,sum_const,smul_eq_mul]

theorem moments (B : Design) (M : Block) (d p : ℕ)
    (diag : ∀ i ∈ M, degree B i = d)
    (off : ∀ i ∈ M, ∀ j ∈ M.erase i, mult B j i = p) :
    (∑ b ∈ B, hits M b) = M.card * d ∧
    (∑ b ∈ B, hits M b * hits M b) = M.card * ((M.card - 1) * p + d) := by
  constructor
  · unfold hits
    rw [← countOn, sum_congr rfl diag, sum_const, smul_eq_mul]
  · have localSum : ∀ i ∈ M, (∑ b ∈ through B {i}, hits M b) = (M.card-1)*p+d := by
      intro i hi
      have eq := sum_erase_add M (fun j => mult B j i) hi
      rw [sum_congr rfl (off i hi),sum_const,smul_eq_mul,card_erase_of_mem hi,
          mult_self,diag i hi] at eq
      unfold hits
      rw [← countExtension]
      exact eq.symm
    rw [← weighted B M (hits M),sum_congr rfl localSum,sum_const,smul_eq_mul]

def sq (t : ℕ) : ℕ := (5 - t) * (5 - t) + (t - 5) * (t - 5)
abbrev weight (M b : Block) : ℕ := sq (hits M b)

theorem hitRange {B : Design} {M : Block} (h : IsCovering 15 8 4 B)
    (e : Eight B M) {b : Block} (hb : b ∈ B) :
    1 ≤ hits M b ∧ hits M b ≤ 8 ∧ hits (univ \ M) b = 8 - hits M b := by
  have a : b ∩ (univ \ M) = b \ M := by ext i; simp
  have le : (b ∩ (univ \ M)).card ≤ (univ \ M).card := card_le_card inter_subset_right
  rw [a,card_sdiff_of_subset (subset_univ M), card_univ,Fintype.card_fin,e.count] at le
  have eq := card_sdiff_add_card_inter b M
  rw [h.1 b hb] at eq
  unfold hits
  rw [a]
  omega

theorem sqId (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ 8) :
    sq t + 10*t = t*t + 25 ∧ sq t + 6*(8-t) = (8-t)*(8-t)+9 := by
  have : t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 := by omega
  rcases this with h|h|h|h|h|h|h|h <;> subst t <;> decide

theorem globalMoments {B : Design} {M : Block} (h : IsCovering 15 8 4 B)
    (size : B.card = 29) (e : Eight B M) :
    (∑ b ∈ B, hits M b) = 120 ∧
    (∑ b ∈ B, hits M b * hits M b) = 568 ∧ (∑ b ∈ B, weight M b) = 93 := by
  obtain ⟨s,t⟩ := moments B M 15 8 e.low e.inside
  rw [e.count] at s t
  have eq : (∑ b ∈ B, (weight M b + 10 * hits M b)) =
      ∑ b ∈ B, (hits M b * hits M b + 25) := by
    refine sum_congr rfl ?_
    intro b hb
    obtain ⟨lo,hi,_⟩ := hitRange h e hb
    exact (sqId _ lo hi).1
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,s,t,sum_const,smul_eq_mul,size] at eq
  exact ⟨s,t,by omega⟩

theorem localMoment (tight : LinkTight) {B : Design} {M : Block} (h : IsCovering 15 8 4 B)
    (e : Eight B M) (x : Label) (hx : x ∈ M) :
    (∑ b ∈ through B {x}, weight M b) = 16 := by
  let H : Block := univ \ M
  let X := through B {x}
  have cardH : H.card = 7 := by
    unfold H
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,e.count]
  have L : Link x X := linkOf h (e.low x hx)
  have diff (y : Label) (hy : y ∈ H) : y ≠ x := fun eq => (mem_sdiff.mp hy).2 (eq.symm ▸ hx)
  have d : ∀ y ∈ H, degree X y = 7 := by
    intro y hy
    unfold degree X
    rw [shared]
    exact (mult_comm B x y).trans (e.outside x hx y hy)
  have p : ∀ y ∈ H, ∀ z ∈ H.erase y, mult X z y = 3 := by
    intro y hy z hz
    obtain ⟨zy,hz'⟩ := mem_erase.mp hz
    exact tight x X L z y (diff z hz') (diff y hy) zy (d z hz') (d y hy)
  obtain ⟨s,t⟩ := moments X H 7 3 d p
  rw [cardH] at s t
  have eq : (∑ b ∈ X, (weight M b + 6 * hits H b)) =
      ∑ b ∈ X, (hits H b * hits H b + 9) := by
    refine sum_congr rfl ?_
    intro b hb
    obtain ⟨lo,hi,comp⟩ := hitRange h e (mem_filter.mp hb).1
    unfold H
    rw [comp]
    exact (sqId _ lo hi).2
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,s,t,sum_const,smul_eq_mul,L.count] at eq
  change (∑ b ∈ X, weight M b) = 16
  omega

end C1584
