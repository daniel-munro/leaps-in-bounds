import LeapsInBounds.Proofs.ZSqPairs

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

variable {n e : ℕ} {M : Board n} {i k : Fin n}

abbrev Weights := ℕ → ℕ
abbrev Rate := ℕ → ℤ

def table (w : List ℕ) : Weights := fun i => w[i]?.getD 0

def total (M : Board n) (r : Rate) := ∑ i, r (deg M i)
def Known (n e : ℕ) (w : Weights) (u : ℕ) :=
  ∀ {M : Board n}, Dense e M → total M (fun d => (w d:ℤ)) ≤ (u:ℤ)

structure Form where
  left : Rate
  right : Rate
  join : ℕ → ℕ → ℤ
  cost : ℤ

def value (M : Board n) (a : Form) :=
    total M a.left + total (flipBoard M) a.right +
    edges M (fun i j => a.join (deg M i) (deg (flipBoard M) j))

def Valid (n e : ℕ) (a : Form) :=
  ∀ {M : Board n}, Dense e M → value M a ≤ a.cost

def exchange (p : Form) : Form :=
  ⟨p.right,p.left,fun i j => p.join j i,p.cost⟩

theorem turn {p : Form} (a : Valid n e p) : Valid n e (exchange p) := by
  intro M h
  have y := a (reverse h)
  unfold value at *
  rw [swap,add_comm (total M _)]
  exact y

def combine (m : ℕ) (p q : Form) : Form :=
  ⟨fun i => p.left i + (m:ℤ)*q.left i,fun i => p.right i + (m:ℤ)*q.right i,
    fun i j => p.join i j + (m:ℤ)*q.join i j,p.cost + (m:ℤ)*q.cost⟩

theorem add {p q : Form} (m : ℕ) (a : Valid n e p) (b : Valid n e q) :
    Valid n e (combine m p q) := by
  intro M h
  have x := a h
  have y := mul_le_mul_of_nonneg_left (b h) (Int.natCast_nonneg m)
  simp only [combine,value,total,edges,sum_add_distrib,←mul_sum] at x y ⊢
  linarith

def base (n e a b mu : ℕ) (p q : Weights) : Form :=
  ⟨fun i => (a:ℤ)-((n:ℤ)-1)*p i,fun i => (b:ℤ)-((n:ℤ)-1)*q i,
    fun i j => (p i:ℤ)*(j-1:ℤ) + (q j:ℤ)*(i-1:ℤ) - mu,
    (n:ℤ)*((a:ℤ)+b)-(e:ℤ)*mu⟩

theorem begin_form (n e a b mu : ℕ) (p q : Weights) : Valid n e (base n e a b mu p q) := by
  intro M h
  have x := codegree_bill h p
  have y := codegree_bill (reverse h) q
  rw [swap] at y
  have v : flipBoard (flipBoard M) = M := rfl
  rw [v] at y
  have r : edges M (fun _ _ => (mu:ℤ)) = (ones M:ℤ)*mu := by rw [first,←sum_mul,degrees]
  have z := mul_le_mul_of_nonneg_right h.large (Int.natCast_nonneg mu)
  rw [←r] at z
  simp only [value,base,total,edges,sum_sub_distrib,sum_add_distrib,sum_const,
    nsmul_eq_mul,card_univ,Fintype.card_fin] at x y z ⊢
  linarith

def allowance (w : Weights) (u : ℕ) : Form :=
  ⟨fun i => (w i:ℤ),fun _ => 0,fun _ _ => 0,u⟩

theorem spend {w : Weights} {u : ℕ} (a : Known n e w u) :
    Valid n e (allowance w u) := by
  intro M h
  simpa only [value,allowance,total,edges,sum_const_zero,add_zero] using a h

def pair (w : Weights) (u : ℕ) (t : Weights) : Form :=
  ⟨fun i => -((t i:ℤ)*(t i + 1:ℤ)),
    fun j => -(((u:ℤ)-1)*w j+((j:ℤ)-1)*w j*((w j:ℤ)-1)),
    fun i j => 2*(t i:ℤ)*w j,0⟩

theorem use_pair {w : Weights} {u : ℕ} (t : Weights) (a : Known n e w u) :
    Valid n e (pair w u t) := by
  intro M h
  have y := pair_bill h (fun j => (w (deg (flipBoard M) j) : ℤ))
    (fun _ => Int.natCast_nonneg _) (a (reverse h)) (fun i => (t (deg M i):ℤ))
  simp only [value,total,pair,sum_neg_distrib]
  linarith

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle
