module

public import LeapsInBounds.Proofs.BookRamsey418.Frame

@[expose] public section

/-!
# Encoding the unfixed edges by two words
-/

namespace LeapsInBounds.Proofs.BookRamsey418

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 43
variable {A : V → V → ℤ}


def word (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => if b n then 2^n + word b n else word b n

theorem word_lt (b : ℕ → Bool) (n : ℕ) : word b n < 2^n := by
  induction n with
  | zero => simp [word]
  | succ n ih => rw [word,pow_succ]; split <;> omega

theorem word_at (b : ℕ → Bool) {i n : ℕ} (hi : i < n) :
    (word b n).testBit i = b i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [word]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq|lt
    · subst i
      cases h : b n <;> simp [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (word_lt b n)]
    · split
      · rw [Nat.testBit_two_pow_add_gt lt,ih lt]
      · exact ih lt

def left (i : ℕ) : I := Fin.ofNat 16 (6+i/4)
def right (i : ℕ) : I := Fin.ofNat 16 (10+i%4)
def tip (i : ℕ) : I := if i=16 then 14 else Fin.ofNat 16 (6+i%8)
def top (i : ℕ) : I := if i=16 then 15 else Fin.ofNat 16 (14+i/8)
def cross (G : Pattern) := word (fun i => G (left i) (right i)) 16
def extra (G : Pattern) := word (fun i => G (tip i) (top i)) 17

inductive Slot where
  | fixed
  | blank
  | between (i : ℕ)
  | outer (i : ℕ)
deriving DecidableEq

def slot (i j : I) : Slot :=
  let a := min i.val j.val
  let b := max i.val j.val
  if a=b then .blank
  else if a < 6 then
    if b < 14 ∧ (b-2)/2=a then .fixed else .blank
  else if b < 14 then
    if a < 10 ∧ 10≤b then .between (4*(a-6)+b-10) else .blank
  else if a=14 then .outer 16
  else .outer (8*(b-14)+a-6)

def fixed (i j : I) : Bool :=
  match slot i j with
  | .fixed => true
  | _ => false

def graph (x y : ℕ) (i j : I) : Bool :=
  match slot i j with
  | .fixed => true
  | .blank => false
  | .between k => x.testBit k
  | .outer k => y.testBit k

theorem slot_symm : ∀ i j, slot i j = slot j i := by decide +kernel

theorem graph_symm (x y : ℕ) (i j : I) : graph x y i j = graph x y j i := by
  unfold graph; rw [slot_symm i j]

def location (i j : I) : Slot → Prop
  | .fixed => (0 < j.val ∧ j.val < 14 ∧ parent j = i) ∨ (0 < i.val ∧ i.val < 14 ∧ parent i = j)
  | .blank => i = j ∨ i.val < 6 ∨ j.val < 6 ∨
      (fixed (parent (parent i)) (parent i) ∧ fixed (parent i) i ∧
       fixed (parent (parent i)) (parent j) ∧ fixed (parent j) j)
  | .between k => k < 16 ∧ ((left k = i ∧ right k = j) ∨ (left k = j ∧ right k = i))
  | .outer k => k < 17 ∧ ((tip k = i ∧ top k = j) ∨ (tip k = j ∧ top k = i))

instance (i j : I) (k : Slot) : Decidable (location i j k) := by
  cases k <;> unfold location <;> infer_instance

theorem slots : ∀ i j, location i j (slot i j) := by decide +kernel

theorem tree_degree : ∀ i : I, i.val < 6 → q fixed i = 3 := by decide +kernel

variable {G : Pattern}

theorem tree_edge (s : Sparse G) (tr : Frame G) {i j : I} (e : fixed i j) : G i j := by
  have m := slots i j
  have eq : slot i j = .fixed := by
    unfold fixed at e; cases h : slot i j <;> simp [h] at e ⊢
  rw [eq,location] at m
  rcases m with ⟨a,b,rfl⟩|⟨a,b,rfl⟩
  · exact tr _ a b
  · rw [s.symm];exact tr _ a b

theorem core_eq (s : Sparse G) (tr : Frame G) (dq : ∀ i, q G i ≤ 3)
    (i : I) (hi : i.val < 6) (j : I) : G i j = fixed i j := by
  by_contra ne
  have sub (k : I) : ((fixed i k).toNat : ℤ) ≤ (G i k).toNat := by
    cases e : fixed i k
    · simp
    · rw [tree_edge s tr e]
  have z : ((fixed i j).toNat : ℤ) < (G i j).toNat := by
    have b := sub j
    cases u : fixed i j <;> cases v : G i j <;> simp [u,v] at ne b ⊢
  have less : q fixed i < q G i := by
    rw [q,q,total_eq,total_eq]
    exact sum_lt_sum (fun k _ => sub k) ⟨j,mem_univ j,z⟩
  rw [tree_degree i hi] at less
  exact (not_lt.mpr (dq i)) less

theorem encode (s : Sparse G) (tr : Frame G) (dq : ∀ i, q G i ≤ 3) :
    G = graph (cross G) (extra G) := by
  funext i j
  have t := slots i j
  unfold graph
  cases e : slot i j <;> rw [e,location] at t
  · exact tree_edge s tr (by unfold fixed;rw [e])
  · have n : fixed i j = false := by unfold fixed;rw [e]
    rcases t with rfl|li|lj|⟨a,b,c,d⟩
    · exact s.loop _
    · exact (core_eq s tr dq i li j).trans n
    · rw [s.symm,core_eq s tr dq j lj i]
      unfold fixed; rw [slot_symm j i,e]
    · exact Bool.eq_false_iff.mpr (s.walk _ _ _ _ _ (tree_edge s tr a) (tree_edge s tr b)
        (tree_edge s tr c) (tree_edge s tr d))
  · rename_i k
    change G i j = (cross G).testBit k
    rw [cross,word_at _ t.1]
    rcases t.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact s.symm _ _
  · rename_i k
    change G i j = (extra G).testBit k
    rw [extra,word_at _ t.1]
    rcases t.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact s.symm _ _

end LeapsInBounds.Proofs.BookRamsey418
