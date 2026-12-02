import LeapsInBounds.Proofs.CapSetExact.Planes
import Mathlib.Combinatorics.Enumerative.DoubleCounting

namespace LeapsInBounds.Proofs.CapSetExact.Internal
open LeapsInBounds.CapSet Finset

/-- The three levels of a family partition the cap. -/
theorem sum_slices (s : Finset (Point 3)) (d) :
    ∑ t : ZMod 3, (slice s d t).card = s.card := by
  simpa [slice] using sum_card_fiberwise_eq_card_filter s univ (level d)

/-- Three occupancies at most four, summing to ten, give at most 26 ordered pairs. -/
private theorem capacity : ∀ a b c : Fin 5, a.val + b.val + c.val = 10 →
    (a.val*a.val-a.val) + (b.val*b.val-b.val) + (c.val*c.val-c.val) ≤ 26 := by decide

/-- Ordered pairs sharing a plane split into the off-diagonals of the three slices. -/
theorem count_same_level (s : Finset (Point 3)) (d) :
    (s.offDiag.filter fun e => level d e.1 = level d e.2).card =
      ∑ t : ZMod 3, (slice s d t).offDiag.card := by
  let pairs := s.offDiag.filter fun e => level d e.1 = level d e.2
  have part : pairs.card = ∑ t : ZMod 3, (pairs.filter fun e => level d e.1 = t).card :=
    card_eq_sum_card_fiberwise fun _ _ => mem_univ _
  refine part.trans (sum_congr rfl fun t _ => congrArg card ?_)
  ext e
  simp [pairs, slice, mem_offDiag]
  grind

/-- A ten-point cap could supply at most 26 ordered pair incidences per family. -/
theorem family_capacity {s : Finset (Point 3)} (hs : IsCap s) (ten : s.card = 10) (d) :
    (s.offDiag.filter fun e => level d e.1 = level d e.2).card ≤ 26 := by
  let size (t : ZMod 3) : Fin 5 := ⟨(slice s d t).card, Nat.lt_succ_of_le (slice_le_four hs d t)⟩
  have sum3 (f : ZMod 3 → ℕ) : ∑ t, f t = f 0 + f 1 + f 2 := by
    have hu : (univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [hu]
    simp [show (0 : ZMod 3) ≠ 2 by decide, show (1 : ZMod 3) ≠ 2 by decide, Nat.add_assoc]
  rw [count_same_level, sum3]
  simp only [offDiag_card]
  apply capacity (size 0) (size 1) (size 2)
  have h := (sum_slices s d).trans ten
  rw [sum3] at h
  exact h

/-- Ten points require 360 ordered pair incidences but the 13 families have room for only 338. -/
theorem upperThree : UpperBound 3 9 := by
  intro s hs
  by_contra! h
  obtain ⟨u, sub, ten⟩ := exists_subset_card_eq (show 10 ≤ s.card by omega)
  have hu : IsCap u := fun x hx y hy z hz => hs x (sub hx) y (sub hy) z (sub hz)
  let rel (e : Point 3 × Point 3) (d : Fin 13) := level d e.1 = level d e.2
  have count := card_nsmul_le_card_nsmul (s := u.offDiag) (t := (univ : Finset (Fin 13))) rel
    (m := 4) (n := 26) (fun e he => (pair_families (mem_offDiag.mp he).2.2).ge)
    (fun d _ => family_capacity hu ten d)
  simp [ten] at count

end LeapsInBounds.Proofs.CapSetExact.Internal
