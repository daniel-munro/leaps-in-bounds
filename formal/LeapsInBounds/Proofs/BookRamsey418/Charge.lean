module

public import LeapsInBounds.Proofs.BookRamsey418.Grid

@[expose] public section

/-!
# A lower cost computed from the local degrees alone
-/

namespace LeapsInBounds.Proofs.BookRamsey418

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 43
variable {A : V → V → ℤ}


theorem big_nn (f : I → ℤ) : 0 ≤ big f := by
  unfold big
  generalize ids = l
  induction l with
  | nil => exact le_rfl
  | cons i l ih => exact le_max_of_le_right ih

theorem need_pair {G : Pattern} {i j k : I} (ij : G i j) (ik : G i k) (ne : j ≠ k) :
    short G i + short G j + short G k ≤ need G i := by
  unfold need
  refine le_trans ?_ (big_ge _ j)
  rw [ite_eq_left ij]
  refine le_trans ?_ (big_ge _ k)
  simp [ik,ne]

theorem need_two {G : Pattern} (bd : ∀ i, q G i ≤ 3) {i : I} (e : q G i = 2) :
    1 ≤ need G i := by
  let S := univ.filter (fun j => G i j)
  have card : (S.card : ℤ) = q G i := by
    unfold S
    rw [q,total_eq,card_filter]
    push_cast
    exact sum_congr rfl fun j _ => by cases G i j <;> simp
  obtain ⟨j,k,ne,z⟩ := card_eq_two.mp (show S.card = 2 by omega)
  have a : G i j := (mem_filter.mp (show j ∈ S by simp [z])).2
  have b : G i k := (mem_filter.mp (show k ∈ S by simp [z])).2
  have p := need_pair a b ne
  unfold short at p
  have := bd j
  have := bd k
  omega

namespace Grid

open Bits

def count (r : I → ℕ) : List I → List ℕ
  | [] => []
  | i::is => if r i = 0 then count r is else combine [r i] (count r is)

theorem num_count (r : I → ℕ) (s : ℕ) (l : List I) :
    num s (count r l) = (l.map fun i => ((r i).testBit s).toNat).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [count]; split <;> simp_all [num_combine,num]

def degAt (M : Matrix) (k : ℕ) (i : I) := test 17 3 k (count (M i) ids)

theorem read_deg {s k : ℕ} (hs : s < 2^17) (hk : k ≤ 8) (M : Matrix) (i : I) :
    (degAt M k i).testBit s = decide ((k:ℤ) ≤ q (read M s) i) := by
  rw [degAt,read_test _ hs hk,num_count]
  have e : q (read M s) i = (((ids.map fun j => ((M i j).testBit s).toNat).sum : ℕ) : ℤ) := by
    rw [q,total]; simp [read,Function.comp_def]
  rw [e]
  congr 1
  exact propext (by omega)

def neg (x : ℕ) := ones 17 ^^^ x
theorem read_neg {s : ℕ} (hs : s < 2^17) (a : ℕ) :
    (neg a).testBit s = !(a.testBit s) := by
  rw [neg,Nat.testBit_xor,read_ones,decide_eq_true hs]; simp

def low (M : Matrix) (i : I) (k : ℕ) (j : I) := both (M i j) (neg (degAt M k j))

def one (M : Matrix) (i : I) := pair (low M i 3) (M i)
def two (M : Matrix) (i : I) := pair (low M i 2) (M i) ||| pair (low M i 3) (low M i 3)

def baseCost (M : Matrix) (i : I) :=
  let a := degAt M 1 i
  let b := degAt M 2 i
  let c := degAt M 3 i
  combine (scale (neg a) 21) (combine (scale (both a (neg b)) 12) (scale (both b (neg c)) 17))

def charge (M : Matrix) (i : I) :=
  combine (baseCost M i) (combine (scale (one M i) 10) (scale (two M i) 10))

theorem read_low {M : Matrix} {s k : ℕ} (hs : s < 2^17) (hk : k ≤ 8) (i j : I)
    (h : (low M i k j).testBit s = true) :
    read M s i j = true ∧ q (read M s) j < k := by
  rw [low,both_iff,read_neg hs,read_deg hs hk] at h
  exact ⟨h.1,by simpa using h.2⟩

theorem pay {M : Matrix} {s : ℕ} (hs : s < 2^17)
    (bd : ∀ i, q (read M s) i ≤ 3) (i : I) :
    (num s (charge M i) : ℤ) ≤ price (read M s) i := by
  let G := read M s
  have p : (one M i).testBit s = true → short G i + 1 ≤ need G i := by
    intro t
    obtain ⟨j,k,n,u,v⟩ := (pair_iff _ _ _).mp t
    obtain ⟨ij,lo⟩ := read_low hs (by decide) _ _ u
    have ik : G i k := v
    have z := need_pair ij ik n
    have e := bd k
    unfold short at *
    unfold G at *
    omega
  have r : (two M i).testBit s = true → short G i + 2 ≤ need G i := by
    intro t
    rw [two,Nat.testBit_or,Bool.or_eq_true,pair_iff,pair_iff] at t
    rcases t with ⟨j,k,n,u,v⟩ | ⟨j,k,n,u,v⟩
    · obtain ⟨ij,lo⟩ := read_low hs (by decide) _ _ u
      have z := need_pair ij (show G i k from v) n
      have e := bd k
      unfold short at *
      unfold G at *
      omega
    · obtain ⟨ij,lo⟩ := read_low hs (by decide) _ _ u
      obtain ⟨ik,lo'⟩ := read_low hs (by decide) _ _ v
      have z := need_pair ij ik n
      unfold short at *
      unfold G at *
      omega
  have nn : 0 ≤ need G i := big_nn _
  have b : q G i = 2 → 1 ≤ need G i := need_two bd
  have lo : 0 ≤ q G i := by
    rw [q,total_eq]; exact sum_nonneg fun _ _ => by positivity
  have hi : q G i ≤ 3 := bd i
  simp only [charge,baseCost,num_combine,num_scale,both,Nat.cast_add]
  have bb (a b : ℕ) : (if a = 0 then 0 else a &&& b) = a &&& b := by split <;> simp_all
  simp only [bb,read_neg hs,Nat.testBit_and,read_deg hs (show 1 ≤ 8 by decide),
    read_deg hs (show 2 ≤ 8 by decide),read_deg hs (show 3 ≤ 8 by decide),price,short]
  unfold short at p r
  unfold G at *
  interval_cases q (read M s) i <;> cases x : (one M i).testBit s <;>
    cases y : (two M i).testBit s <;> norm_num [x,y] at p r b ⊢ <;> omega

end Grid

end LeapsInBounds.Proofs.BookRamsey418
