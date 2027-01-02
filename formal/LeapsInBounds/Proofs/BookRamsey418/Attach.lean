module

public import LeapsInBounds.Proofs.BookRamsey418.Charge
public import LeapsInBounds.Proofs.BookRamsey418.Cross

@[expose] public section

/-!
# Testing the two remaining vertices
-/

namespace LeapsInBounds.Proofs.BookRamsey418

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 43
variable {A : V → V → ℤ}


namespace Grid

open Bits

def wide (x : ℕ) : Matrix := fun i j =>
  match slot i j with
  | .fixed => ones 17
  | .between k => if x.testBit k then ones 17 else 0
  | .outer k => var 17 k
  | .blank => 0

theorem wide_read (x : ℕ) {y : ℕ} (hy : y < 2^17) : read (wide x) y = graph x y := by
  funext i j
  have p := slots i j
  unfold read wide graph
  cases v : slot i j <;> rw [v,location] at p
  · exact (read_ones _ _).trans (decide_eq_true hy)
  · simp
  · rename_i k
    cases e : x.testBit k <;> simp only [e,ite_true,ite_false,Bool.false_eq_true,
      read_ones,decide_eq_true hy,Nat.zero_testBit]
  · exact read_var p.1 hy

def prices (M : Matrix) : List I → List ℕ
  | [] => []
  | i::is => combine (charge M i) (prices M is)

theorem num_prices (M : Matrix) (s : ℕ) (l : List I) :
    (num s (prices M l) : ℤ) = (l.map fun i => (num s (charge M i) : ℤ)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [prices,num_combine,Nat.cast_add,ih,List.map_cons,List.sum_cons]

def excess (M : Matrix) := test 17 8 113 (prices M ids)
def conflict (M : Matrix) := four M 14 ||| four M 15 ||| five M 14 ||| five M 15 |||
  reverseLast M ||| either (degAt M 4) ||| excess M

theorem off {M : Matrix} {s : ℕ} (hs : s < 2^17)
    (sp : Sparse (read M s)) (fr : First (read M s))
    (bd : ∀ i, q (read M s) i ≤ 3) (ub : ∑ i, price (read M s) i ≤ 112) :
    (conflict M).testBit s = false := by
  have de : (either (degAt M 4)).testBit s = false := by
    rw [Bool.eq_false_iff,ne_eq,either_iff]
    rintro ⟨i,t⟩
    rw [read_deg hs (by decide),decide_eq_true_eq] at t
    have a := bd i
    omega
  have ex : (excess M).testBit s = false := by
    rw [excess,read_test _ hs (by decide),decide_eq_false_iff_not]
    have f : (num s (prices M ids) : ℤ) ≤ 112 := by
      rw [num_prices]
      change total _ ≤ _
      rw [total_eq]
      exact le_trans (sum_le_sum fun i _ => pay hs bd i) ub
    omega
  simp only [conflict,Nat.testBit_or,four_off sp,five_off sp,last_off fr,de,ex,Bool.or_false]

def covered (x : ℕ) (L : List ℕ) := conflict (wide x) ||| listed L = ones 17
instance (x : ℕ) (L : List ℕ) : Decidable (covered x L) := by unfold covered; infer_instance

theorem complete {x y : ℕ} {L : List ℕ} (p : covered x L) (hy : y < 2^17)
    (sp : Sparse (graph x y)) (fr : First (graph x y))
    (bd : ∀ i, q (graph x y) i ≤ 3) (ub : ∑ i, price (graph x y) i ≤ 112) :
    y ∈ L := by
  rw [← wide_read x hy] at sp fr bd ub
  unfold covered at p
  have b := congrArg (fun v : ℕ => v.testBit y) p
  rw [Nat.testBit_or, read_ones,decide_eq_true hy,off hy sp fr bd ub,Bool.false_or] at b
  exact (listed_iff _ _).mp b

end Grid

end LeapsInBounds.Proofs.BookRamsey418
