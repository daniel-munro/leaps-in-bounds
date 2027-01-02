module

public import LeapsInBounds.Proofs.BookRamsey719.Iso

@[expose] public section

/-!
# Splitting the kernel computation after a fixed number of rows
-/

namespace LeapsInBounds.Proofs.BookRamsey719

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

/-- All partial matrices after advancing k rows. -/
def front (n m : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, g => [g]
  | k+1, i, g =>
    (fill n m i (n-(i+1)) (i+1) (prescribed m i - pc (rowBits g i) 17) g).flatMap
      (front n m k (i+1))

def branch (n m k : ℕ) (roots : List ℕ) :=
  roots.flatMap (finishRows n m (n-k) k)

theorem split_at_row {n m i g r k : ℕ} (total : i+r = n) (h : k ≤ r) :
    finishRows n m r i g =
      (front n m k i g).flatMap (finishRows n m (r-k) (i+k)) := by
  induction k generalizing r i g with
  | zero => simp [front]
  | succ k ih =>
    cases r with
    | zero => omega
    | succ r =>
      have e : n-(i+1) = r := by omega
      rw [finishRows,front,e,List.flatMap_assoc,Nat.succ_sub_succ_eq_sub,
        show i+(k+1) = i+1+k by omega]
      congr 1
      funext x
      exact ih (by omega) (by omega)

def Groups (n m k : ℕ) : List (List ℕ) → Prop
  | [] => True
  | x::xs => Excluded n (branch n m k x) ∧ Groups n m k xs

theorem Groups.every {n m k : ℕ} {ts : List (List ℕ)} (z : Groups n m k ts) :
    Excluded n (branch n m k ts.flatten) := by
  induction ts with
  | nil => simp [branch,Excluded]
  | cons x xs ih =>
    rw [Groups] at z
    intro g hg
    rw [List.flatten_cons,branch,List.flatMap_append,List.mem_append] at hg
    exact hg.elim (fun w => z.1 g w) (fun w => ih z.2 g w)

def NoCase (n m : ℕ) := Excluded n (candidates n m)

theorem segment {n m : ℕ} (k : ℕ) (ts : List (List ℕ)) (le : k ≤ n)
    (e : (front n m k 0 0 == ts.flatten) = true)
    (z : Groups n m k ts) : NoCase n m := by
  unfold NoCase candidates
  rw [split_at_row (zero_add n) le,zero_add,beq_iff_eq.mp e]
  exact z.every
end LeapsInBounds.Proofs.BookRamsey719
