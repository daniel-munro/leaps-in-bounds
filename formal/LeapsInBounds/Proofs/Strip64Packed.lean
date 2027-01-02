module

/- The 3 × 7 specialization uses a larger radix. Adapted with OpenAI Codex
   from Leaps in Bounds (Strip18Packed), under the repository MIT licence. -/

/- Base-64 adaptation of the Strip18 specialization of MapFoldingPacked.
   For the original base-16 kernel enumeration see the source module. -/

public import LeapsInBounds.Proofs.MapFoldingEnumeration
import Mathlib.Data.List.GetD

/-!
# Packing the assigned heights for kernel reduction

Use base 64 digits for heights below 64. The rule indices become place
values. The implementation and the list search have the same branch count.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.Strip64Packed

open Folding MapFoldingEnumeration

def encode : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + 64 * encode xs

def packRule (r : Rule) : Rule :=
  ⟨64 ^ r.a, 64 ^ r.b, 64 ^ r.c, 64 ^ r.d⟩

def Rule.check (r : Rule) (enc : ℕ) : Bool :=
  !crossb (enc / r.a % 64) (enc / r.b % 64) (enc / r.c % 64) (enc / r.d % 64)

def packed : List (List Rule) → List ℕ → ℕ → ℕ → ℕ
  | [], _, _, _ => 1
  | tests :: rest, unused, enc, place =>
    ((unused.filter fun x => tests.all fun r => Rule.check r (enc + x * place)).map
      fun x => packed rest (unused.erase x) (enc + x * place) (place * 64)).sum

theorem encode_get (l : List ℕ) (hl : ∀ x ∈ l, x < 64) (i : ℕ) :
    encode l / 64 ^ i % 64 = l.getD i 0 := by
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
        show (x + 64 * encode xs) / 64 = encode xs by omega, List.getD_cons_succ]
      exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) i

private theorem encode_append (p : List ℕ) (x : ℕ) :
    encode (p ++ [x]) = encode p + x * 64 ^ p.length := by
  induction p with
  | nil => simp [encode]
  | cons y ys ih =>
    simp only [List.cons_append, encode, ih, List.length_cons, Nat.pow_succ,
      Nat.mul_add, Nat.add_assoc]
    congr 2
    ac_rfl

private theorem pack_ok (r : Rule) (l : List ℕ) (hl : ∀ x ∈ l, x < 64) :
    Rule.check (packRule r) (encode l) = r.ok l := by
  simp only [Rule.check, packRule, encode_get l hl, MapFoldingEnumeration.Rule.ok]

theorem packed_eq (tests : List (List Rule)) (unused p : List ℕ)
    (hu : ∀ x ∈ unused, x < 64) (hp : ∀ x ∈ p, x < 64) :
    packed (tests.map (·.map packRule)) unused (encode p) (64 ^ p.length) = run tests unused p := by
  induction tests generalizing unused p with
  | nil => rfl
  | cons stage rest ih =>
    have happ (x : ℕ) (hx : x ∈ unused) : ∀ y ∈ p ++ [x], y < 64 := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hp _ hy
      · rw [List.mem_singleton.mp hy]
        exact hu _ hx
    have hf : (unused.filter fun x => (stage.map packRule).all fun r =>
        Rule.check r (encode p + x * 64 ^ p.length)) =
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

/-- The count for a grid with at most 64 cells as a kernel-reducible search. -/
theorem count_packed (m n : ℕ) (h : 0 < m*n) (hw : m*n ≤ 64) :
    count m n = (m*n) * packed
      ((schedule (rules m n) 1 (m*n-1)).map (·.map packRule))
      (List.range' 1 (m*n-1)) 0 64 := by
  rw [count_normalized m n h]
  have he := packed_eq (schedule (rules m n) 1 (m*n-1))
    (List.range' 1 (m*n-1)) [0]
    (by intro x hx; simp [List.mem_range'] at hx; omega) (by simp)
  change packed _ _ 0 64 = _ at he
  rw [he]

/-- Expose a search layer whose new height has no completed rules. -/
theorem packed_empty_step (tests : List (List Rule)) (unused : List ℕ) (enc place : ℕ) :
    packed ([] :: tests) unused enc place =
      (unused.map fun x => packed tests (unused.erase x) (enc + x * place) (place * 64)).sum := by
  simp [packed]

/-! # Packed relative ranks

A rule reads each previous rank directly from the packed word. For the
selected gap it reads the new cell at that gap and shifts the ranks above it.
The packed word is updated only for surviving insertions.
-/

def readInsertion (idx enc place r : ℕ) : ℕ :=
  if idx < place then raiseRank r (enc / idx % 64)
  else if idx = place then r else 0

def insertionOK (rule : Rule) (enc place r : ℕ) : Bool :=
  !crossb (readInsertion rule.a enc place r) (readInsertion rule.b enc place r)
    (readInsertion rule.c enc place r) (readInsertion rule.d enc place r)

def raisePacked : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d+1, enc, r => raiseRank r (enc % 64) + 64 * raisePacked d (enc / 64) r

/-- The packed search stores only ranks relative to the already placed cells. -/
def packedInsert : List (List Rule) → ℕ → ℕ → ℕ → ℕ
  | [], _, _, _ => 1
  | tests :: rest, depth, enc, place =>
    (((List.range' 1 depth).filter fun r => tests.all fun rule => insertionOK rule enc place r).map
      fun r => packedInsert rest (depth + 1) (raisePacked depth enc r + r * place) (place * 64)).sum

private theorem readInsertion_eq (p : List ℕ) (r i : ℕ) (hp : ∀ x ∈ p, x < 64) :
    readInsertion (64^i) (encode p) (64^p.length) r = (addRank p r).getD i 0 := by
  have hpow : StrictMono fun i : ℕ => (64 : ℕ)^i := pow_right_strictMono₀ (by decide)
  unfold addRank readInsertion
  rcases lt_trichotomy i p.length with h | h | h
  · rw [ite_eq_left (hpow h), encode_get p hp, List.getD_append _ _ _ _ (by simpa using h)]
    simp [List.getD_eq_getElem?_getD, h]
  · subst i
    simp only [lt_self_iff_false, ite_false, ite_true]
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  · rw [ite_eq_right (not_lt_of_gt (hpow h)), ite_eq_right (ne_of_gt (hpow h)),
      List.getD_append_right _ _ _ _ (by simp; omega)]
    have hn : i - (List.map (raiseRank r) p).length ≠ 0 := by simp; omega
    cases he : i - (List.map (raiseRank r) p).length with
    | zero => exact (hn he).elim
    | succ k => simp

theorem insertionOK_eq (rule : Rule) (p : List ℕ) (r : ℕ)
    (hp : ∀ x ∈ p, x < 64) :
    insertionOK (packRule rule) (encode p) (64^p.length) r = rule.ok (addRank p r) := by
  simp only [insertionOK, packRule, readInsertion_eq p r _ hp, MapFoldingEnumeration.Rule.ok]

private theorem raisePacked_eq (p : List ℕ) (r : ℕ) (hp : ∀ x ∈ p, x < 64) :
    raisePacked p.length (encode p) r = encode (p.map (raiseRank r)) := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    have hx := hp x List.mem_cons_self
    have hmod : (x + 64 * encode p) % 64 = x := by omega
    have hdiv : (x + 64 * encode p) / 64 = encode p := by omega
    simp only [List.length_cons, encode, raisePacked, hmod, hdiv, List.map_cons,
      ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))]

theorem encode_addRank (p : List ℕ) (r : ℕ) (hp : ∀ x ∈ p, x < 64) :
    encode (addRank p r) = raisePacked p.length (encode p) r + r * 64^p.length := by
  rw [addRank, encode_append, raisePacked_eq p r hp, List.length_map]

theorem packedInsert_eq (tests : List (List Rule)) (p : List ℕ)
    (hLen : p.length + tests.length ≤ 64) (hp : ∀ x ∈ p, x < p.length) :
    packedInsert (tests.map (·.map packRule)) p.length (encode p) (64^p.length) =
      countInsertions tests p := by
  induction tests generalizing p with
  | nil => rfl
  | cons stage rest ih =>
    have hp' : ∀ x ∈ p, x < 64 := fun x hx => by have := hp x hx; omega
    have hstep (r : ℕ) (hr : r ∈ List.range' 1 p.length) :
        ∀ x ∈ addRank p r, x < (addRank p r).length := by
      intro x hx
      rw [addRank] at hx ⊢
      simp only [List.length_append, List.length_map, List.length_singleton]
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
        have hz' := hp z hz
        unfold raiseRank
        split <;> omega
      · have h1 := (List.mem_range'_1.mp hr).2
        have h2 := List.mem_singleton.mp hx
        omega
    have hf : ((List.range' 1 p.length).filter fun r => (stage.map packRule).all fun rule =>
        insertionOK rule (encode p) (64 ^ p.length) r) =
        (List.range' 1 p.length).filter (fun r => stage.all fun u => u.ok (addRank p r)) := by
      apply List.filter_congr
      intro r _
      rw [List.all_map]
      congr 1
      funext u
      exact insertionOK_eq u p r hp'
    simp only [List.map_cons, packedInsert, countInsertions, hf, extensions, List.filter_map,
      List.map_map]
    congr 1
    apply List.map_congr_left
    intro r hr
    rw [← encode_addRank p r hp', ← Nat.pow_succ]
    simpa only [addRank, List.length_append, List.length_map, List.length_singleton,
      Function.comp_apply] using
      ih (addRank p r) (by simp [addRank] at *; omega) (hstep r (List.mem_filter.mp hr).1)

/-- A packed insertion count for a nonempty grid with at most sixty-four cells. -/
theorem count_packed_insertions (m n : ℕ) (h : 0 < m*n) (hw : m*n ≤ 64) :
    count m n = (m*n) * packedInsert
      ((schedule (rules m n) 1 (m*n-1)).map (·.map packRule)) 1 0 64 := by
  rw [count_by_insertion m n h]
  have hh := packedInsert_eq (schedule (rules m n) 1 (m*n-1)) [0]
    (by simp [schedule]; omega) (by simp)
  exact congrArg (fun x => (m*n) * x) hh.symm

end LeapsInBounds.Proofs.Strip64Packed
