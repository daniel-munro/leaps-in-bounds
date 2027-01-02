import LeapsInBounds.Proofs.SevenLists

namespace LeapsInBounds.Proofs.Seven
open Finset SimpleGraph
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

/-- A vector of small counts. Only the direction from valid counts to
a zero carry is needed for rejection. -/
def vector {U : Type} (f : U → ℕ) : List U → ℕ
  | [] => 0
  | a::as => f a + 16*vector f as

theorem keep_high_free (a x y : ℕ) (h : a < 8) (disj : x &&& y = 0) :
    (a + 16*x) &&& (8+16*y) = 0 := by
  let u := a+16*x
  let v := 8+16*y
  have hi : (u &&& v) >>> 4 = 0 := by
    have eq : (u &&& v) >>> 4 = (u >>> 4) &&& (v >>> 4) := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_shiftRight,Nat.testBit_and]
    have ex : u >>> 4 = x := by rw [Nat.shiftRight_eq_div_pow]; dsimp [u];omega
    have ey : v >>> 4 = y := by rw [Nat.shiftRight_eq_div_pow]; dsimp [v];omega
    rw [eq,ex,ey,disj]
  have lo : (u &&& v) % 2^4 = 0 := by
    have ex : u % 2^4 = a := by dsimp [u]; omega
    have ey : v % 2^4 = 8 := by dsimp [v];omega
    rw [Nat.and_mod_two_pow,ex,ey]
    interval_cases a <;> decide
  rw [Nat.shiftRight_eq_div_pow] at hi
  change u &&& v = 0
  omega

theorem vector_total {U W : Type} (s : List U) (xs : List W) (f : W → U → ℕ) :
    (xs.map fun x => vector (f x) s).sum =
      vector (fun i => (xs.map fun x => f x i).sum) s := by
  induction s with
  | nil => simp [vector]
  | cons a s ih =>
    simp only [vector,List.sum_map_add,List.sum_map_mul_left,ih]

theorem vector_plus {U : Type} (s : List U) (f g : U → ℕ) :
    vector f s + vector g s = vector (fun i => f i + g i) s := by
  induction s with
  | nil => rfl
  | cons a s ih => simp only [vector];omega

theorem vector_clean {U : Type} {s : List U} {f : U → ℕ} (h : ∀ i ∈ s, f i < 8) :
    vector f s &&& vector (fun _ => 8) s = 0 := by
  induction s with
  | nil => simp [vector]
  | cons a s ih =>
    obtain ⟨p,q⟩ := List.forall_mem_cons.mp h
    exact keep_high_free _ _ _ p (ih q)

/-- Each test is an independent set inside the old part. Its size plus
the number of added vertices missing it can never exceed t. -/
def evades (x v : Item) := if x.code &&& v.code = 0 then 1 else 0
def value (s : List Item) (x : Item) := vector (evades x) s

def bias (t : ℕ) (s : List Item) := vector (fun a => 7 + a.size - t) s
def bars (s : List Item) := vector (fun _ => 8) s
def tests (t c : ℕ) (D : List ℕ) := (picks D).filter (fun q => decide (t < c+q.size))

def sumVal (s : List Item) (xs : List Item) := (xs.map (value s)).sum

def safe (s : List Item) (t : ℕ) (xs : List Item) : Bool :=
  ((bias t s + sumVal s xs) &&& bars s) == 0

theorem safe_of_hits {s xs : List Item} {t : ℕ} (ht : t ≤ 7)
    (h : ∀ v ∈ s, v.size + (xs.map fun x => evades x v).sum ≤ t) :
    safe s t xs = true := by
  unfold safe sumVal value bias bars
  simp only [beq_iff_eq,vector_total,vector_plus]
  apply vector_clean
  intro i hi
  have := h i hi
  omega

end LeapsInBounds.Proofs.Seven
