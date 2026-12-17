import LeapsInBounds.Proofs.A21L45.Profile

namespace A21L45
open Finset
set_option maxHeartbeats 2000000
abbrev R := Fin 46
abbrev J := Fin 21
abbrev Word := J → Bool
abbrev Code := R → Word

def bit (x : Bool) : ℤ := if x then 1 else 0
def sg (x : Bool) : ℤ := 1-2*bit x
def dist (u v : Word) : ℤ := ∑ j, bit (u j ^^ v j)
def D (x : Code) (i j : R) := dist (x i) (x j)
def Good (x : Code) := ∀ i j : R, i ≠ j → 10 ≤ D x i j ∧ D x i j % 2 = 0

def E (x : Code) (k : ℤ) (i j : R) : ℤ := if D x i j = k then 1 else 0
def deg (x : Code) (k : ℤ) (i : R) : ℤ := ∑ j, E x k i j
def N (x : Code) (k : ℤ) := ∑ i, deg x k i

theorem Dself (x : Code) (i : R) : D x i i = 0 := by simp [D,dist,bit]
theorem Dsymm (x : Code) (i j : R) : D x i j = D x j i := by
  unfold D dist; apply sum_congr rfl; intro k _; rw [Bool.xor_comm]
theorem Esymm (x : Code) (k : ℤ) (i j : R) : E x k i j = E x k j i := by
  unfold E; rw [Dsymm]

theorem bit_bounds (x : Bool) : 0 ≤ bit x ∧ bit x ≤ 1 := by cases x <;> decide

theorem deg_nn (x : Code) (k : ℤ) (i : R) : 0 ≤ deg x k i := by
  apply sum_nonneg; intro j _; unfold E; split <;> omega

theorem deg_count (x : Code) (k : ℤ) (i : R) :
    deg x k i = ((univ.filter fun j => D x i j = k).card : ℤ) := by
  unfold deg E; rw [sum_boole]

theorem Dle (x : Code) (i j : R) : D x i j ≤ 21 := by
  have h := sum_le_sum (s := (univ : Finset J))
    (fun k _ => (bit_bounds (x i k ^^ x j k)).2)
  simpa [D,dist] using h

theorem perimeter (x : Code) (i j k : R) : D x i j + D x i k + D x j k ≤ 42 := by
  have h (a b c : Bool) : bit (a ^^ b) + bit (a ^^ c) + bit (b ^^ c) ≤ 2 := by
    cases a <;> cases b <;> cases c <;> decide
  have z := sum_le_sum (s := (univ : Finset J)) (fun t _ => h (x i t) (x j t) (x k t))
  simpa [D,dist,sum_add_distrib] using z

theorem lengths {x : Code} (g : Good x) (i j : R) (ne : i ≠ j) :
    D x i j = 10 ∨ D x i j = 12 ∨ D x i j = 14 ∨ D x i j = 16 ∨
    D x i j = 18 ∨ D x i j = 20 := by
  have := g i j ne; have := Dle x i j; omega

def X (x : Code) (i : R) (k : J) := sg (x i k)
def s (x : Code) (k : J) := ∑ i, X x i k
def t (x : Code) (k l : J) := ∑ i, X x i k * X x i l
def A (x : Code) := ∑ k, (s x k)^2
def energy (x : Code) := ∑ k, ∑ l, (t x k l)^2
def H (x : Code) (i : R) := ∑ k, X x i k * s x k
def dot (x : Code) (i j : R) := ∑ k, X x i k * X x j k

theorem dot_dist (x : Code) (i j : R) : dot x i j = 21 - 2*D x i j := by
  have eq (a b : Bool) : sg a * sg b = 1-2*bit (a ^^ b) := by cases a <;> cases b <;> decide
  simp only [dot,X,eq,sum_sub_distrib,← mul_sum]
  simp [D,dist]

theorem rowH {x : Code} (g : Good x) (i : R) :
    H x i = 66 - 4*(deg x 12 i + 2*deg x 14 i + 3*deg x 16 i + 4*deg x 18 i + 5*deg x 20 i) := by
  have id (j : R) : dot x i j = 1 + (if i=j then 20 else 0) -
      4*(E x 12 i j+2*E x 14 i j+3*E x 16 i j+4*E x 18 i j+5*E x 20 i j) := by
    rw [dot_dist]; by_cases h : i=j
    · subst j; simp [Dself,E]
    rcases lengths g i j h with v|v|v|v|v|v <;> simp [E,h,v]
  have u : H x i = ∑ j, dot x i j := by
    unfold H s dot; simp only [mul_sum]; rw [sum_comm]
  rw [u]; simp only [id, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  simp [deg]

theorem momentA {x : Code} (g : Good x) :
    A x = 3036 - 4*(N x 12 + 2*N x 14 + 3*N x 16 + 4*N x 18 + 5*N x 20) := by
  have h : A x = ∑ i, H x i := by
    unfold A H; rw [sum_comm (s := (univ : Finset R))]; simp only [sq,← sum_mul,s]
  rw [h]; simp only [rowH g,sum_sub_distrib,sum_add_distrib,← mul_sum]; simp [N]

theorem energy_rows (x : Code) : energy x = ∑ i, ∑ j, (dot x i j)^2 := by
  have re {α β : Type} [Fintype α] [Fintype β] (f : α → α → β → β → ℤ) :
      (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
    simp_rw [show ∀ i, (∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ j, f i j k l from
      fun i => by rw [sum_comm]; apply sum_congr rfl; intro k _; rw [sum_comm]]
    rw [sum_comm]; apply sum_congr rfl; intro k _; rw [sum_comm]
  simp only [energy,t,dot,sq,sum_mul_sum]
  rw [re]
  repeat' first | apply sum_congr rfl; intro _ _
  ring

theorem momentB {x : Code} (g : Good x) :
    energy x + 2*A x = 21*46^2 + 2*(16*(N x 14+3*N x 16+6*N x 18+10*N x 20)-8004) := by
  have id (i j : R) : (dot x i j)^2 + 2*dot x i j = 3 + (if i=j then 480 else 0) +
      32*(E x 14 i j+3*E x 16 i j+6*E x 18 i j+10*E x 20 i j) := by
    rw [dot_dist]; by_cases h : i=j
    · subst j; simp [Dself,E]
    rcases lengths g i j h with v|v|v|v|v|v <;> norm_num [E,h,v]
  have ha : A x = ∑ i, ∑ j, dot x i j := by
    unfold A dot; simp only [sq,sum_mul_sum,s]; rw [sum_comm]; apply sum_congr rfl
    intro i _; rw [sum_comm]
  rw [ha,energy_rows]; simp only [mul_sum, ← sum_add_distrib] -- combine on the left
  simp only [id, sum_add_distrib, ← mul_sum]
  simp [N,deg]; ring
end A21L45