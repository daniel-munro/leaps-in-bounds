module

public import LeapsInBounds.Proofs.C1584.Moments

/-! Exclude the eight-minima case from the local square sum.
The final congruence follows from equality in a pointwise inequality. -/
@[expose] public section
namespace C1584
open Finset LeapsInBounds.CoveringDesign

def singles (B : Design) (M : Block) : Design := B.filter (fun b => hits M b = 1)

theorem fourSingles {B : Design} {M : Block} (h : IsCovering 15 8 4 B)
    (e : Eight B M) (sqSum : (∑ b ∈ B, weight M b) = 93)
    (ws : (∑ b ∈ B, hits M b * weight M b) = 128) :
    4 ≤ (singles B M).card := by
  have pt : ∀ b ∈ B, 2 * weight M b ≤ hits M b * weight M b +
      (if hits M b = 1 then 16 else 0) := by
    intro b hb
    by_cases one : hits M b = 1
    · unfold weight
      rw [one]
      decide
    · rw [ite_eq_right one, Nat.add_zero]
      have lo := (hitRange h e hb).1
      exact Nat.mul_le_mul_right _ (by omega)
  have s := sum_le_sum pt
  rw [← mul_sum,sum_add_distrib,← sum_filter,ws,sqSum,sum_const,smul_eq_mul] at s
  unfold singles
  omega

/-- If a row b has more than five minima, at each minimum the
number of incident singleton rows plus the incidence with b is at most one. -/
theorem singleCapacity {B : Design} {M b : Block} (hb : b ∈ B) (big : 5 < hits M b)
    (x : Label) (localSq : (∑ a ∈ through B {x}, weight M a) = 16) :
    degree (singles B M) x + degree {b} x ≤ 1 := by
  have pt : ∀ a ∈ through B {x}, (if hits M a = 1 then 16 else 0) +
      (if a = b then 1 else 0) ≤ weight M a := by
    intro a _
    by_cases eq : a = b
    · subst a
      rw [ite_eq_right (show hits M b ≠ 1 by omega), ite_eq_left rfl]
      unfold weight sq
      have pos := Nat.mul_pos (show 0 < hits M b - 5 by omega) (show 0 < hits M b - 5 by omega)
      omega
    · rw [ite_eq_right eq, Nat.add_zero]
      by_cases one : hits M a = 1
      · unfold weight
        rw [one]
        decide
      · rw [ite_eq_right one]
        exact Nat.zero_le _
  have s := sum_le_sum pt
  have s1 : ((through B {x}).filter (fun a => hits M a = 1)) = through (singles B M) {x} := by
    ext a
    simp [through,singles,and_comm,and_assoc]
  have s2 : ((through B {x}).filter (fun a => a = b)) = through {b} {x} := by
    ext a
    by_cases eq : a = b
    · subst a; simp [through,hb]
    · simp [through,eq]
  rw [localSq, sum_add_distrib,← sum_filter,← sum_filter,s1,s2,
      sum_const,sum_const,smul_eq_mul,smul_eq_mul] at s
  have le : degree {b} x ≤ 1 :=
    (card_le_card (filter_subset _ _)).trans (card_singleton b).le
  unfold degree at le ⊢
  omega

theorem noBig {B : Design} {M : Block} (e : Eight B M)
    (four : 4 ≤ (singles B M).card)
    (ls : ∀ x ∈ M, (∑ a ∈ through B {x}, weight M a) = 16)
    (b : Block) (hb : b ∈ B) : hits M b ≤ 5 := by
  by_contra! big
  have cap := sum_le_sum (s:=M) fun x hx => singleCapacity hb big x (ls x hx)
  have one : ∀ a ∈ singles B M, (a ∩ M).card = 1 := fun _ ha => (mem_filter.mp ha).2
  rw [sum_add_distrib,countOn,countOn,sum_congr rfl one,sum_const,
      sum_singleton,sum_const,smul_eq_mul,smul_eq_mul,e.count] at cap
  unfold hits at big
  omega

/-- For 1 ≤ t ≤ 5, t(5−t)² ≤ 4t(5−t), with equality only at 1 or 5. -/
theorem sharp (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ 5) :
    t * sq t + 4 * (t*t) ≤ 20*t ∧
    (t * sq t + 4 * (t*t) = 20*t → t = 1 + (if t=5 then 4 else 0)) := by
  have : t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
  rcases this with h|h|h|h|h <;> subst t <;> decide

theorem noEight (tight : LinkTight) {B : Design} {M : Block}
    (h : IsCovering 15 8 4 B) (size : B.card = 29) (e : Eight B M) : False := by
  obtain ⟨s,t,w⟩ := globalMoments h size e
  have ls := localMoment tight h e
  have ws : (∑ b ∈ B, hits M b * weight M b) = 128 := by
    rw [← weighted B M (weight M),sum_congr rfl ls,sum_const,smul_eq_mul,e.count]
  have hi := noBig e (fourSingles h e w ws) ls
  have ineq : ∀ b ∈ B, hits M b * weight M b + 4 * (hits M b * hits M b) ≤ 20 * hits M b :=
    fun b hb => (sharp _ (hitRange h e hb).1 (hi b hb)).1
  have eq := (sum_eq_sum_iff_of_le ineq).mp (by
    rw [sum_add_distrib,← mul_sum,← mul_sum,ws,t,s]
    decide)
  have shape : ∀ b ∈ B, hits M b = 1 + (if hits M b = 5 then 4 else 0) :=
    fun b hb => (sharp _ (hitRange h e hb).1 (hi b hb)).2 (eq b hb)
  rw [sum_congr rfl shape,sum_add_distrib,← sum_filter,sum_const,sum_const,
      smul_eq_mul,smul_eq_mul,size] at s
  omega

end C1584
