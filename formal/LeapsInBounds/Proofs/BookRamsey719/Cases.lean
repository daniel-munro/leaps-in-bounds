module

public import LeapsInBounds.Proofs.BookRamsey719.Last

@[expose] public section

/-!
# All admissible degree sequences lead to a contradiction
-/

namespace LeapsInBounds.Proofs.BookRamsey719

private def sequences : List (ℕ × ℕ) := [
    (12, 0), (13, 1), (13, 3), (13, 5), (14, 0), (14, 2), (14, 4), (14, 6), (14, 8), (15, 1), (15, 3), (15, 5), (15, 7),
    (15, 9), (16, 6), (16, 8), (16, 10), (16, 12), (17, 15), (17, 17)]

private theorem covers :
    allBelow (fun n => allBelow (fun m => !possible n m || sequences.contains (n,m)) 18) 18 = true := by
  decide +kernel

theorem all_cases (n m : ℕ) (w : possible n m = true) : NoCase n m := by
  obtain ⟨_,bn,mn,_⟩ := of_decide_eq_true w
  have h := allBelow_of (allBelow_of covers n (by omega)) m (by omega)
  rw [w] at h
  have s : (n,m) ∈ sequences := by simpa using h
  simp only [sequences,List.mem_cons,List.not_mem_nil,or_false] at s
  rcases s with s|s|s|s|s|s|s|s|s|s|s|s|s|s|s|s|s|s|s|s
  · cases s; exact case_12_0
  · cases s; exact case_13_1
  · cases s; exact case_13_3
  · cases s; exact case_13_5
  · cases s; exact case_14_0
  · cases s; exact case_14_2
  · cases s; exact case_14_4
  · cases s; exact case_14_6
  · cases s; exact case_14_8
  · cases s; exact case_15_1
  · cases s; exact case_15_3
  · cases s; exact case_15_5
  · cases s; exact case_15_7
  · cases s; exact case_15_9
  · cases s; exact case_16_6
  · cases s; exact case_16_8
  · cases s; exact case_16_10
  · cases s; exact case_16_12
  · cases s; exact case_17_15
  · cases s; exact case_17_17

end LeapsInBounds.Proofs.BookRamsey719
