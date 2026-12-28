module
public import LeapsInBounds.Proofs.ThirdExchange

/-!
Reduction to n explicit cases. The charge n²+1 for every nonempty
block makes a merge decrease the score regardless of its two sizes.
At fixed support size, a balancing transfer decreases the sum of squares.
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.Third
open Matrix Finset

set_option maxHeartbeats 1500000

variable {u W U : ℝ} {a b n : ℕ} {L : List ℕ}

def cost (n a : ℕ) : ℕ := if a = 0 then 0 else n^2 + 1 + a^2
def score (n : ℕ) (L : List ℕ) : ℕ := (L.map (cost n)).sum

theorem score_perm (n : ℕ) {M : List ℕ} (p : L.Perm M) :
    score n L = score n M := (p.map _).sum_eq

theorem score_merge (ha : 0 < a) (hb : 0 < b) (hn : a+b ≤ n) (t : List ℕ) :
    score n (0 :: (a+b) :: t) < score n (a :: b :: t) := by
  simp [score,cost,ha.ne',hb.ne']
  nlinarith [Nat.pow_le_pow_left hn 2]

theorem score_transfer (ha : 0 < a) (he : a < b) (n : ℕ) (t : List ℕ) :
    score n ((a+1) :: b :: t) < score n (a :: (b+1) :: t) := by
  have hb : b ≠ 0 := by omega
  simp [score,cost,ha.ne',hb]
  nlinarith

theorem pair_reduce (hu : 0 < u) (ha : 0 < a) (hb : a+2 ≤ b)
    (hl : (a :: b :: L).length = n) (hs : (a :: b :: L).sum = n)
    (ih : ∀ M, score n M < score n (a :: b :: L) → M.length = n → M.sum = n →
      controlled u W U M) : controlled u W U (a :: b :: L) := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  have hc : a < c := by omega
  have hsum := hs
  simp only [List.sum_cons] at hsum
  left
  rcases le_total (slope u L) 0 with h|h
  · have he := ih _ (score_merge ha (Nat.succ_pos c) (by omega : a+(c+1) ≤ n) L)
      hl (by simp only [List.sum_cons]; omega)
    have g : (1:ℝ) ≤ (a:ℝ)*((c+1:ℕ):ℝ) := by
      exact_mod_cast (show 1 ≤ a*(c+1) by exact Nat.mul_pos ha (Nat.succ_pos _))
    refine protect_down hu he (by omega) g ?_ h
    rw [pair_move hu (show a+(c+1) = 0+(a+(c+1)) by omega)]
    ring
  · have he := ih _ (score_transfer ha hc n L) hl (by simp only [List.sum_cons]; omega)
    have g : (1:ℝ) ≤ (c:ℝ)-a := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show 1+a ≤ c by omega)
    refine protect_up hu he (by omega) (by omega) g ?_ h
    rw [pair_move hu (show a+(c+1) = (a+1)+c by omega)]
    push_cast
    ring

theorem list_control (hn : 0 < n) (hu : 0 < u)
    (h : ∀ s, 0 < s → s ≤ n → controlled u W U (balanced n s))
    (hl : L.length = n) (hs : L.sum = n) : controlled u W U L := by
  generalize he : score n L = j
  induction j using Nat.strong_induction_on generalizing L with
  | ind j ih =>
    by_cases hb : smooth L
    · obtain ⟨s,hs1,hs2,hp⟩ := smooth_shape hn hl hs hb
      exact (controlled_perm hp).mpr (h s hs1 hs2)
    obtain ⟨a,b,t,ha,hb',p⟩ := pair_exists hb
    rw [controlled_perm p]
    apply pair_reduce hu ha hb' (p.length_eq.symm.trans hl) (p.sum_eq.symm.trans hs)
    intro M hM hlen hsum
    rw [← score_perm n p,he] at hM
    exact ih _ hM hlen hsum rfl

end LeapsInBounds.Proofs.Third
