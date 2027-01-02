module

public import LeapsInBounds.Proofs.BookRamsey719.Order
public import LeapsInBounds.Proofs.BookRamsey719.Pack

@[expose] public section

/-!
# The possible degree sequences
-/

namespace LeapsInBounds.Proofs.BookRamsey719

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o : V} {f : ℕ → V} {n m : ℕ}

def possible (n m : ℕ) : Bool := decide (
  11 ≤ n ∧ n ≤ 17 ∧ m ≤ n ∧ (m = 0 ∨ 13 ≤ n) ∧
  (3*n + m) % 2 = 0 ∧ 12*n ≤ 3*n + m + 138 ∧ 9*n + 7*m + n ≤ n*n)

def Degrees (A : Graph) (o : V) (n m : ℕ) (f : ℕ → V) :=
  ∀ i < n, count A o (f i) = (prescribed m i : ℤ)

theorem sum_first (a b : ℤ) (le : m ≤ n) :
    (∑ i ∈ range n, (a + if i < m then b else 0)) = n*a + m*b := by
  have e : (range n).filter (fun i => i < m) = range m := by
    ext i; simp; omega
  rw [sum_add_distrib,← sum_filter,e]
  simp

theorem break_point (n : ℕ) (d : ℕ → ℤ)
    (a : ∀ i < n, 3 ≤ d i) (u : ∀ i < n, d i ≤ 4)
    (s : ∀ i j, i < j → j < n → d j ≤ d i) :
    ∃ m ≤ n, ∀ i < n, d i = (prescribed m i : ℤ) := by
  by_cases b : ∃ i < n, d i = 3
  · let m := Nat.find b
    obtain ⟨z,v⟩ : m < n ∧ d m = 3 := Nat.find_spec b
    refine ⟨m,z.le,fun i hi => ?_⟩
    by_cases c : i < m
    · have p : ¬ (i < n ∧ d i = 3) := Nat.find_min b c
      rw [prescribed,ite_eq_left c]
      have := a i hi
      have := u i hi
      omega
    have : d i ≤ d m := if e : i = m then by rw [e] else s m i (by omega) hi
    rw [prescribed,ite_eq_right c]
    have := a i hi
    omega
  refine ⟨n,le_rfl,fun i hi => ?_⟩
  have ne : d i ≠ 3 := fun e => b ⟨i,hi,e⟩
  have := a i hi
  have := u i hi
  rw [prescribed,ite_eq_left hi]
  omega

variable (h : Avoiding 6 18 A) (mx : ∀ i, deg A i ≤ 23)
  (ho : deg A o = 23) (b : Naming A o n f)
include h mx ho b

theorem indexes (ord : Ordered A o n f) : ∃ m, possible n m = true ∧ Degrees A o n m f := by
  obtain ⟨m,l,d⟩ := break_point n (fun i => count A o (f i))
    (fun i hi => (count_range h mx ho (b.into i hi)).1)
    (fun i hi => local_max h mx ho (b.into i hi)) ord.degree
  refine ⟨m,?_,d⟩
  have p : total A o = 3*(n:ℤ)+m := by
    unfold total
    rw [← b.sum (count A o)]
    have r (i) (hi : i ∈ range n) : count A o (f i) = 3 + if i < m then 1 else 0 := by
      rw [d i (mem_range.mp hi),prescribed]
      split <;> norm_num
    rw [sum_congr rfl r, sum_first _ _ l]
    ring
  have q : squares A o = 9*(n:ℤ)+7*m := by
    unfold squares
    rw [← b.sum (fun i => (count A o i)^2)]
    have r (i) (hi : i ∈ range n) : (count A o (f i))^2 = 9 + if i < m then 7 else 0 := by
      rw [d i (mem_range.mp hi),prescribed]
      split <;> norm_num
    rw [sum_congr rfl r,sum_first _ _ l]
    ring
  obtain ⟨k,ek⟩ := even_total h o
  have lower := total_min h ho
  have upper := total_square h mx ho
  have sz := sizes h mx ho
  rw [b.card] at lower upper sz
  have sq : 9*n + 7*m + n ≤ n*n := by
    zify
    linarith only [q,upper]
  have bound : m = 0 ∨ 13 ≤ n := by
    by_cases a : m = 0
    · exact Or.inl a
    have r := weak_degree h mx ho (b.into 0 (by omega))
    rw [d 0 (by omega),prescribed,ite_eq_left (by omega),b.card] at r
    omega
  unfold possible
  exact decide_eq_true ⟨sz.1,sz.2,l,bound,by omega,by omega,sq⟩
end LeapsInBounds.Proofs.BookRamsey719
