import LeapsInBounds.Statements.BinaryCode

namespace A25
open Finset LeapsInBounds.BinaryCode
set_option maxHeartbeats 2000000

abbrev J := Fin 25
abbrev Word := J → Bool
abbrev Code (m : ℕ) := Fin m → Word

def bit (x : Bool) : ℤ := if x then 1 else 0
def sg (x : Bool) : ℤ := 1-2*bit x
def dist (u v : Word) : ℤ := ∑ j, bit (u j ^^ v j)
def D {m : ℕ} (x : Code m) (i j : Fin m) := dist (x i) (x j)
def Good {m : ℕ} (x : Code m) := ∀ i j : Fin m, i ≠ j →
  12 ≤ D x i j ∧ D x i j % 2 = 0

def E {m : ℕ} (x : Code m) (k : ℤ) (i j : Fin m) : ℤ :=
  if D x i j = k then 1 else 0
def deg {m : ℕ} (x : Code m) (k : ℤ) (i : Fin m) : ℤ := ∑ j, E x k i j
def N {m : ℕ} (x : Code m) (k : ℤ) : ℤ := ∑ i, deg x k i

theorem Dself {m : ℕ} (x : Code m) (i : Fin m) : D x i i = 0 := by
  simp [D,dist,bit]
theorem Dsymm {m : ℕ} (x : Code m) (i j : Fin m) : D x i j = D x j i := by
  unfold D dist; apply sum_congr rfl; intro k _; rw [Bool.xor_comm]
theorem Esymm {m : ℕ} (x : Code m) (k : ℤ) (i j : Fin m) :
    E x k i j = E x k j i := by unfold E; rw [Dsymm]
theorem bit_bounds (x : Bool) : 0 ≤ bit x ∧ bit x ≤ 1 := by cases x <;> decide
theorem deg_nn {m : ℕ} (x : Code m) (k : ℤ) (i : Fin m) : 0 ≤ deg x k i := by
  apply sum_nonneg; intro j _; unfold E; split <;> omega
theorem deg_count {m : ℕ} (x : Code m) (k : ℤ) (i : Fin m) :
    deg x k i = ((univ.filter fun j => D x i j = k).card : ℤ) := by
  unfold deg E; rw [sum_boole]
theorem Dle {m : ℕ} (x : Code m) (i j : Fin m) : D x i j ≤ 25 := by
  have h := sum_le_sum (s := (univ : Finset J))
    (fun k _ => (bit_bounds (x i k ^^ x j k)).2)
  simpa [D,dist] using h
theorem perimeter {m : ℕ} (x : Code m) (i j k : Fin m) :
    D x i j + D x i k + D x j k ≤ 50 := by
  have h (a b c : Bool) : bit (a ^^ b) + bit (a ^^ c) + bit (b ^^ c) ≤ 2 := by
    cases a <;> cases b <;> cases c <;> decide
  have z := sum_le_sum (s := (univ : Finset J)) (fun t _ => h (x i t) (x j t) (x k t))
  simpa [D,dist,sum_add_distrib] using z
theorem lengths {m : ℕ} {x : Code m} (g : Good x) (i j : Fin m) (ne : i ≠ j) :
    D x i j = 12 ∨ D x i j = 14 ∨ D x i j = 16 ∨ D x i j = 18 ∨
    D x i j = 20 ∨ D x i j = 22 ∨ D x i j = 24 := by
  have := g i j ne; have := Dle x i j; omega

def X {m : ℕ} (x : Code m) (i : Fin m) (k : J) := sg (x i k)
def s {m : ℕ} (x : Code m) (k : J) := ∑ i, X x i k
def t {m : ℕ} (x : Code m) (k l : J) := ∑ i, X x i k * X x i l
def A {m : ℕ} (x : Code m) := ∑ k, (s x k)^2
def energy {m : ℕ} (x : Code m) := ∑ k, ∑ l, (t x k l)^2
def H {m : ℕ} (x : Code m) (i : Fin m) := ∑ k, X x i k * s x k
def dot {m : ℕ} (x : Code m) (i j : Fin m) := ∑ k, X x i k * X x j k

theorem dot_dist {m : ℕ} (x : Code m) (i j : Fin m) :
    dot x i j = 25 - 2*D x i j := by
  have eq (a b : Bool) : sg a * sg b = 1-2*bit (a ^^ b) := by cases a <;> cases b <;> decide
  simp only [dot,X,eq,sum_sub_distrib,← mul_sum]
  simp [D,dist]

/-- Ordered distance excess K = sum over ordered pairs of (D-12)/2. -/
def K {m : ℕ} (x : Code m) : ℤ :=
  N x 14 + 2*N x 16 + 3*N x 18 + 4*N x 20 + 5*N x 22 + 6*N x 24
/-- Ordered second-moment excess L = sum (D-12)/2 choose 1. -/
def L {m : ℕ} (x : Code m) : ℤ :=
  2*N x 16 + 6*N x 18 + 12*N x 20 + 20*N x 22 + 30*N x 24

end A25
