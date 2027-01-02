module

public import LeapsInBounds.Proofs.BookRamsey614.Search

@[expose] public section

/-!
# Splitting the computation after a few rows
-/

namespace LeapsInBounds.Proofs.BookRamsey614

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

def front (c : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, g => [g]
  | k+1, i, g => (nextRows c i g).flatMap (front c k (i+1))

def branch (c k : ℕ) (roots : List ℕ) :=
  roots.flatMap (finish c (18-k) k)

theorem split_at_row {c i g r k : ℕ} (le : k ≤ r) :
    finish c r i g =
      (front c k i g).flatMap (finish c (r-k) (i+k)) := by
  induction k generalizing r i g with
  | zero => simp [front]
  | succ k ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [finish,front,List.flatMap_assoc,Nat.succ_sub_succ_eq_sub,
        show i+(k+1) = i+1+k by omega]
      congr 1
      funext x
      exact ih (by omega)

theorem split_search (c k : ℕ) (le : k ≤ 18) (parts : List (List ℕ))
    (pre : (front c k 0 0 == parts.flatten) = true)
    (all : ∀ xs ∈ parts, branch c k xs = []) :
    candidates c = [] := by
  rw [candidates,split_at_row le,zero_add,beq_iff_eq.mp pre]
  change branch c k parts.flatten = []
  clear pre
  induction parts with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatten_cons,branch,List.flatMap_append]
    have t := all x (List.mem_cons_self)
    rw [branch] at t
    rw [t,List.nil_append]
    apply ih
    exact fun s hs => all s (List.mem_cons_of_mem _ hs)
end LeapsInBounds.Proofs.BookRamsey614
