import LeapsInBounds.Proofs.Zarankiewicz16.Caps163
import LeapsInBounds.Proofs.Zarankiewicz16.RunsB6
import LeapsInBounds.Proofs.Zarankiewicz16.RunsA0

namespace LeapsInBounds.Proofs.Zarankiewicz16
namespace Karp
open Z16 Z16Core LeapsInBounds.Zarankiewicz
theorem done10 : Done10 := fun f h => K10.up16 f (Nat.zero_le _) h
theorem done11 : Done11 := fun f h => K11.up23 f (Nat.zero_le _) h
theorem anti163 : ∀ d ≤ 16, ∀ c ≤ 16, entry W163.g d c + entry W163.g c d = 2 * W163.off := by decide +kernel
theorem mn163 : ∀ d ≤ 16, ∀ c ≤ 16, ∀ c' ≤ c, entry W163.mn d c ≤ entry W163.g d c' := by decide +kernel
theorem run163 : ∀ d ≤ 16, scan (W163.g.getD d []) (W163.mn.getD d []) (W163.cap.getD d []) ((W163.off+16*W163.m)*d) d 40 16 d 0
    (W163.m*163) = true := by decide +kernel
theorem flat_weight (M : Square) : ((List.finRange 16).flatMap fun r => (List.finRange 16).filter fun c => M r c).length = weight M := by
  have len {α β : Type} (l : List α) (f : α → List β) : (l.flatMap f).length = (l.map fun a => (f a).length).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.flatMap_cons,ih]
  rw [len]; rfl
theorem upper162 : UpperBound 16 4 162 := by
  have list : ∀ M : Fin 16 → Fin 16 → Bool, (¬ ∃ rows cols : List (Fin 16), rows.Nodup ∧ rows.length = 4 ∧ cols.Nodup ∧ cols.length = 4 ∧
      ∀ r ∈ rows, ∀ c ∈ cols, M r c = true) →
      ((List.finRange 16).flatMap fun r => (List.finRange 16).filter fun c => M r c).length ≤ 162 := by
    intro M hf
    refine Nat.le_trans (Nat.le_of_eq (flat_weight M)) ?_
    have free : Free M := by
      intro r c nr nc hr h
      apply Nat.le_of_not_lt; intro gt
      exact hf ⟨r.take 4, c.take 4, nr.sublist (List.take_sublist _ _), by rw [List.length_take]; omega,
        nc.sublist (List.take_sublist _ _), by rw [List.length_take]; omega,
        fun i hi j hj => h i (List.mem_of_mem_take hi) j (List.mem_of_mem_take hj)⟩
    refine below 162 (fun N fN wN => ?_) M ?_
    · exact reduce (W := 163) anti163 mn163 run163 N wN (capped163 done10 done11 N fN wN)
        (capped163 done10 done11 (tr N) (flipFree fN) ((transposeWeight N).trans wN))
    · intro a b c d h1 h2 h3
      refine free [a,b,c,d] _ ?_ ((List.nodup_finRange 16).filter _) (by simp) ?_
      · have ne : ∀ x y : Fin 16, x < y → x ≠ y := fun x y h e => by subst e; exact Nat.lt_irrefl _ h
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
        exact ⟨⟨ne _ _ h1, ne _ _ (Nat.lt_trans h1 h2), ne _ _ (Nat.lt_trans (Nat.lt_trans h1 h2) h3)⟩,
          ⟨ne _ _ h2, ne _ _ (Nat.lt_trans h2 h3)⟩, ne _ _ h3, not_false⟩
      · intro r hr j hj
        have h4 := (List.mem_filter.mp hj).2
        simp only [Bool.and_eq_true] at h4
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact h4.1.1.1
        · exact h4.1.1.2
        · exact h4.1.2
        · exact h4.2
  simp only [UpperBound, rectangle_iff, count_eq]
  exact list
end Karp
theorem upper162 : LeapsInBounds.Zarankiewicz.UpperBound 16 4 162 := Karp.upper162
end LeapsInBounds.Proofs.Zarankiewicz16
