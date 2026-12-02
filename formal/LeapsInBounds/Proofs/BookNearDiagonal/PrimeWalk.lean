import Init
namespace PrimeWalk

abbrev Mat := Nat → Nat → Nat
def total (V : List Nat) (f : Nat → Nat) := (V.map f).sum
theorem add (V : List Nat) (f g : Nat → Nat) :
    total V (fun x => f x + g x) = total V f + total V g := by
  induction V with
  | nil => rfl
  | cons x xs ih => simp only [total,List.map_cons,List.sum_cons] at *; omega
theorem scale (V : List Nat) (k : Nat) (f : Nat → Nat) :
    total V (fun x => k * f x) = k * total V f := by
  induction V with
  | nil => simp [total]
  | cons x xs ih => simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at *; rw [ih]
theorem zero (V : List Nat) : total V (fun _ => 0) = 0 := by
  induction V with
  | nil => rfl
  | cons x xs ih => simp [total] at *; exact ih
theorem swap (U V : List Nat) (f : Nat → Nat → Nat) :
    total U (fun u => total V (f u)) = total V (fun v => total U (fun u => f u v)) := by
  induction U with
  | nil => simpa [total] using (zero V).symm
  | cons x xs ih =>
    change total V (f x) + total xs (fun u => total V (f u)) =
      total V (fun v => f x v + total xs (fun u => f u v))
    rw [add,ih]

def plus (A B : Mat) : Mat := fun x y => A x y + B x y
def mul (V : List Nat) (A B : Mat) : Mat := fun x y => total V (fun z => A x z * B z y)
def trace (V : List Nat) (A : Mat) := total V (fun x => A x x)
theorem tr_add (V) (A B : Mat) : trace V (plus A B) = trace V A + trace V B := add _ _ _
theorem add_mul (V) (A B C : Mat) : mul V (plus A B) C = plus (mul V A C) (mul V B C) := by
  funext x y; simp [mul,plus,Nat.add_mul,add]
theorem mul_add (V) (A B C : Mat) : mul V A (plus B C) = plus (mul V A B) (mul V A C) := by
  funext x y; simp [mul,plus,Nat.mul_add,add]
theorem assoc (V) (A B C : Mat) : mul V (mul V A B) C = mul V A (mul V B C) := by
  funext x y
  simp only [mul]
  conv => lhs; arg 2; ext z; rw [Nat.mul_comm,←scale]
  conv => rhs; arg 2; ext w; rw [←scale]
  rw [swap]
  congr 1; funext w; congr 1; funext z; ac_rfl
theorem tr_comm (V) (A B : Mat) : trace V (mul V A B) = trace V (mul V B A) := by
  unfold trace mul
  rw [swap]
  congr 1; funext u; congr 1; funext v; exact Nat.mul_comm _ _

def chain (V : List Nat) (A : Mat) : List Mat → Mat
  | [] => A
  | B::bs => mul V A (chain V B bs)
theorem snoc (V) (A : Mat) (bs : List Mat) (Z : Mat) :
    chain V A (bs ++ [Z]) = mul V (chain V A bs) Z := by
  induction bs generalizing A with
  | nil => rfl
  | cons B bs ih => simpa only [List.cons_append,chain,ih] using (assoc V A (chain V B bs) Z).symm
theorem rotate (V) (A B : Mat) (bs : List Mat) :
    trace V (chain V A (B::bs)) = trace V (chain V B (bs++[A])) := by
  rw [snoc]; exact tr_comm V A (chain V B bs)

def powerSucc (V : List Nat) (A : Mat) : Nat → Mat
  | 0 => A
  | n+1 => mul V A (powerSucc V A n)

def upper (A : Mat) : Mat := fun x y => if x < y then A x y else 0
def lower (A : Mat) : Mat := fun x y => if y < x then A x y else 0
theorem split (A : Mat) (h : ∀ x, A x x = 0) : A = plus (upper A) (lower A) := by
  funext x y
  by_cases hxy : x < y
  · simp [plus,upper,lower,hxy,Nat.not_lt_of_ge (Nat.le_of_lt hxy)]
  by_cases hyx : y < x
  · simp [plus,upper,lower,hxy,hyx]
  have e : x=y := by omega
  subst y; simp [plus,upper,lower,h]
theorem total_eq_zero (V : List Nat) (f : Nat → Nat) (h : ∀ z, f z = 0) : total V f = 0 := by
  rw [show f = fun _ => 0 from funext h,zero]
theorem up_pow (V) (A : Mat) (j x y) (h : y ≤ x) : powerSucc V (upper A) j x y = 0 := by
  induction j generalizing x y with
  | zero => simp [powerSucc,upper,Nat.not_lt_of_ge h]
  | succ j ih =>
    apply total_eq_zero; intro z
    by_cases xz : x < z
    · rw [ih z y (by omega),Nat.mul_zero]
    · simp [upper,xz]
theorem lo_pow (V) (A : Mat) (j x y) (h : x ≤ y) : powerSucc V (lower A) j x y = 0 := by
  induction j generalizing x y with
  | zero => simp [powerSucc,lower,Nat.not_lt_of_ge h]
  | succ j ih =>
    apply total_eq_zero; intro z
    by_cases zx : z < x
    · rw [ih z y (by omega),Nat.mul_zero]
    · simp [lower,zx]
theorem upper_trace (V) (A : Mat) (j) : trace V (powerSucc V (upper A) j) = 0 :=
  total_eq_zero _ _ (fun x => up_pow V A j x x (Nat.le_refl x))
theorem lower_trace (V) (A : Mat) (j) : trace V (powerSucc V (lower A) j) = 0 :=
  total_eq_zero _ _ (fun x => lo_pow V A j x x (Nat.le_refl x))
end PrimeWalk
