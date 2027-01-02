import LeapsInBounds.Proofs.SparseCounts

namespace LeapsInBounds.Proofs.SparseTriangle
open LeapsInBounds.Proofs.RamseyCounting
set_option maxHeartbeats 1600000

private theorem three : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

theorem recur {t a b n : ℕ} (red : Bound ![3,t+1] (a+1)) (green : Bound ![3,3,t] (b+1))
    (num : a + a + b + 1 = n) (odd : n % 2 = 1) (odd' : a % 2 = 1) :
    Bound ![3,3,t+1] n := by
  have hr : Bound ![2,3,t+1] (a+1) := drop2 red
  have hb : Bound ![3,2,t+1] (a+1) := by
    apply perm (Equiv.swap 0 1)
    convert hr using 1
    funext i
    obtain rfl|rfl|rfl := three i
    all_goals rfl
  refine step (D := ![a,a,b]) ?_ ?_ ?_
  · intro i
    obtain rfl|rfl|rfl := three i
    · exact (by decide : 1 ≤ 3)
    · exact (by decide : 1 ≤ 3)
    · exact Nat.succ_le_succ (Nat.zero_le _)
  · intro i
    obtain rfl|rfl|rfl := three i
    · convert hr using 1
      funext j
      obtain rfl|rfl|rfl := three j
      all_goals rfl
    · convert hb using 1
      funext j
      obtain rfl|rfl|rfl := three j
      all_goals rfl
    · convert green using 1
      funext j
      obtain rfl|rfl|rfl := three j
      all_goals rfl
  · right
    rw [Fin.sum_univ_three]
    exact ⟨num,odd,0,odd'⟩

theorem combined (r33 : Bound ![3,3] 6) (r34 : Bound ![3,4] 9)
    (r35 : Bound ![3,5] 14) (r36 : Bound ![3,6] 18) (r336 : Bound ![3,3,6] 85) :
    Bound ![3,3,7] 131 ∧ Bound ![3,3,8] 189 := by
  have h : Bound ![3,3,7] 131 :=
    recur (t := 6) (a := 23) (b := 84) (r37 r33 r34 r35 r36) r336
      (by decide) (by decide) (by decide)
  exact ⟨h,recur (t := 7) (a := 29) (b := 130) (r38 r33 r34 r35 r36) h
    (by decide) (by decide) (by decide)⟩

end LeapsInBounds.Proofs.SparseTriangle
