import LeapsInBounds.Proofs.ZSqForms

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

variable {n e : ℕ} {M : Board n} {i k : Fin n}

def factor (b d : ℕ) : ℤ := (↑(b.factorial/d):ℤ)
abbrev scale (b : ℕ) : ℤ := ↑(b.factorial)

theorem scale_pos (b : ℕ) : 0 < scale b := by
  unfold scale
  exact_mod_cast Nat.factorial_pos b

theorem factor_mul {b d : ℕ} (a : 0 < d) (w : d ≤ b) :
    factor b d * (d:ℤ) = scale b := by
  unfold factor scale
  rw [←Nat.cast_mul,Nat.div_mul_cancel (Nat.dvd_factorial a w)]

theorem distribute {b : ℕ} (w : ∀ i, deg M i ≤ b) (f : Rate) (p : 0 ≤ f 0) :
    (∑ i, (deg M i:ℤ)*(factor b (deg M i)*f (deg M i))) ≤
    scale b * total M f := by
  unfold total
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  by_cases a : deg M i = 0
  · rw [a,Nat.cast_zero,zero_mul]
    exact mul_nonneg (scale_pos b).le p
  · rw [←mul_assoc,mul_comm (↑(deg M i):ℤ),factor_mul (Nat.pos_of_ne_zero a) (w i)]

def solvent (A : Form) (i j : ℕ) :=
  (j:ℤ)*A.left i + (i:ℤ)*A.right j + (i:ℤ)*j*A.join i j

theorem factor_ok {A : Form} {i j b : ℕ} (hi : 0 < i) (hj : 0 < j)
    (wi : i ≤ b) (wj : j ≤ b) (a : 0 ≤ solvent A i j) :
    0 ≤ factor b i * A.left i + factor b j * A.right j + scale b * A.join i j := by
  have r := factor_mul hi wi
  have t := factor_mul hj wj
  have q := mul_nonneg (mul_nonneg (show 0 ≤ factor b i from Int.natCast_nonneg _)
    (show 0 ≤ factor b j from Int.natCast_nonneg _)) a
  have eq : (factor b i * factor b j) * solvent A i j =
      scale b * (factor b i * A.left i + factor b j * A.right j + scale b * A.join i j) := by
    unfold solvent
    calc
      _ = (factor b j * j)*(factor b i * A.left i) +
          (factor b i * i)*(factor b j * A.right j) +
          (factor b i * i)*(factor b j * j)*A.join i j := by ring
      _ = _ := by rw [r,t];ring
  rw [eq] at q
  exact nonneg_of_mul_nonneg_right q (scale_pos b)

theorem sound {A : Form} {b : ℕ} (h : Dense e M) (u : width n e b)
    (x : 0 ≤ A.left 0) (y : 0 ≤ A.right 0)
    (z : ∀ i, 0 < i → i ≤ b → ∀ j, 0 < j → j ≤ b → 0 ≤ solvent A i j) :
    0 ≤ value M A := by
  have w := small_degrees h u
  have w' := small_degrees (reverse h) u
  let p := fun i => factor b (deg M i) * A.left (deg M i)
  let q := fun j => factor b (deg (flipBoard M) j) * A.right (deg (flipBoard M) j)
  let r := fun i j => A.join (deg M i) (deg (flipBoard M) j)
  have a : 0 ≤ edges M (fun i j => p i + q j + scale b * r i j) := by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j t
    have di : 0 < deg M i := card_pos.mpr ⟨j,t⟩
    have dj : 0 < deg (flipBoard M) j := card_pos.mpr ⟨i,mem_adj.mpr (show M i j = true from mem_adj.mp t)⟩
    exact factor_ok di dj (w _) (w' _) (z _ di (w i) _ dj (w' j))
  have exch : edges M (fun i j => p i + q j + scale b * r i j) =
      edges M (fun i _ => p i) + edges M (fun _ j => q j) + scale b * edges M r := by
    simp only [edges,sum_add_distrib,←mul_sum]
  rw [exch,first,last] at a
  have c := add_le_add (distribute w A.left x) (distribute w' A.right y)
  have k := a.trans (add_le_add c (le_refl _))
  rw [←mul_add,←mul_add] at k
  exact nonneg_of_mul_nonneg_right k (scale_pos b)

def ready (b : ℕ) (p : Form) : Bool :=
  decide (0 ≤ p.left 0) && decide (0 ≤ p.right 0) &&
  (List.range b).all fun i => (List.range b).all fun j =>
    decide (0 ≤ solvent p (i+1) (j+1))

theorem certified {b : ℕ} {p : Form} (h : Dense e M) (u : width n e b)
    (c : ready b p = true) : 0 ≤ value M p := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at c
  apply sound h u c.1.1 c.1.2
  rintro (_|i) hi wi (_|j) hj wj
  all_goals first | omega | exact c.2 i (by omega) j (by omega)

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle
