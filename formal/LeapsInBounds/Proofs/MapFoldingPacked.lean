module

public import LeapsInBounds.Proofs.MapFoldingEnumeration

/-!
# Packing the assigned heights for kernel reduction

Use base 16 digits for heights below 16. The rule indices become place
values. The implementation and the list search have the same branch count.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingPacked

open Folding MapFoldingEnumeration

def encode : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + 16 * encode xs

def packRule (r : Rule) : Rule :=
  ⟨16 ^ r.a, 16 ^ r.b, 16 ^ r.c, 16 ^ r.d⟩

def Rule.check (r : Rule) (enc : ℕ) : Bool :=
  !crossb (enc / r.a % 16) (enc / r.b % 16) (enc / r.c % 16) (enc / r.d % 16)

def packed : List (List Rule) → List ℕ → ℕ → ℕ → ℕ
  | [], _, _, _ => 1
  | tests :: rest, unused, enc, place =>
    ((unused.filter fun x => tests.all fun r => Rule.check r (enc + x * place)).map
      fun x => packed rest (unused.erase x) (enc + x * place) (place * 16)).sum

private theorem encode_get (l : List ℕ) (hl : ∀ x ∈ l, x < 16) (i : ℕ) :
    encode l / 16 ^ i % 16 = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp [encode]
  | cons x xs ih =>
    have hx := hl x List.mem_cons_self
    cases i with
    | zero =>
      simp only [encode, Nat.pow_zero, Nat.div_one, List.getD_cons_zero]
      omega
    | succ i =>
      rw [encode, Nat.pow_succ', ← Nat.div_div_eq_div_mul,
        show (x + 16 * encode xs) / 16 = encode xs by omega, List.getD_cons_succ]
      exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) i

private theorem encode_append (p : List ℕ) (x : ℕ) :
    encode (p ++ [x]) = encode p + x * 16 ^ p.length := by
  induction p with
  | nil => simp [encode]
  | cons y ys ih =>
    simp only [List.cons_append, encode, ih, List.length_cons, Nat.pow_succ,
      Nat.mul_add, Nat.add_assoc]
    congr 2
    ac_rfl

private theorem pack_ok (r : Rule) (l : List ℕ) (hl : ∀ x ∈ l, x < 16) :
    Rule.check (packRule r) (encode l) = r.ok l := by
  simp only [Rule.check, packRule, encode_get l hl, MapFoldingEnumeration.Rule.ok]

theorem packed_eq (tests : List (List Rule)) (unused p : List ℕ)
    (hu : ∀ x ∈ unused, x < 16) (hp : ∀ x ∈ p, x < 16) :
    packed (tests.map (·.map packRule)) unused (encode p) (16 ^ p.length) = run tests unused p := by
  induction tests generalizing unused p with
  | nil => rfl
  | cons stage rest ih =>
    have happ (x : ℕ) (hx : x ∈ unused) : ∀ y ∈ p ++ [x], y < 16 := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hp _ hy
      · rw [List.mem_singleton.mp hy]
        exact hu _ hx
    have hf : (unused.filter fun x => (stage.map packRule).all fun r =>
        Rule.check r (encode p + x * 16 ^ p.length)) =
        (unused.filter fun x => stage.all fun r => r.ok (p ++ [x])) := by
      apply List.filter_congr
      intro x hx
      simp only [List.all_map, ← encode_append]
      congr 1
      funext r
      exact pack_ok r _ (happ x hx)
    simp only [List.map_cons, packed, run, hf]
    congr 1
    apply List.map_congr_left
    intro x hx
    rw [← encode_append, ← Nat.pow_succ]
    simpa only [List.length_append, List.length_singleton] using
      ih _ _ (fun y hy => hu _ (List.mem_of_mem_erase hy)) (happ x (List.mem_filter.mp hx).1)

/-- The count for a grid with at most 16 cells as a kernel-reducible search. -/
theorem count_packed (m n : ℕ) (h : 0 < m*n) (hw : m*n ≤ 16) :
    count m n = (m*n) * packed
      ((schedule (rules m n) 1 (m*n-1)).map (·.map packRule))
      (List.range' 1 (m*n-1)) 0 16 := by
  rw [count_normalized m n h]
  have he := packed_eq (schedule (rules m n) 1 (m*n-1))
    (List.range' 1 (m*n-1)) [0]
    (by intro x hx; simp [List.mem_range'] at hx; omega) (by simp)
  change packed _ _ 0 16 = _ at he
  rw [he]

/-- Expose a search layer whose new height has no completed rules. -/
theorem packed_empty_step (tests : List (List Rule)) (unused : List ℕ) (enc place : ℕ) :
    packed ([] :: tests) unused enc place =
      (unused.map fun x => packed tests (unused.erase x) (enc + x * place) (place * 16)).sum := by
  simp [packed]

end LeapsInBounds.Proofs.MapFoldingPacked
