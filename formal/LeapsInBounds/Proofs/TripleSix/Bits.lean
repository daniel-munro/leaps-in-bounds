module
public import LeapsInBounds.Proofs.TripleSix.TableCheck


@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000


set_option exponentiation.threshold 2048

theorem recordBits_eq (p : ℕ → Bool) (x n : ℕ) :
    (recordBits p n).testBit x = true ↔ x < n ∧ p x = true := by
  induction n with
  | zero => simp [recordBits]
  | succ n ih =>
    rw [recordBits, Nat.testBit_or, Bool.or_eq_true, ih]
    by_cases h : p n = true
    · rw [ite_eq_left h, Nat.testBit_two_pow, decide_eq_true_eq]
      grind
    · rw [ite_eq_right h]
      simp
      grind

theorem bit_allWords {x : ℕ} (hx : x < 512) : allWords.testBit x = true := by
  change (2^512-1 : ℕ).testBit x = true
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true hx]

theorem bit_mark {i x : ℕ} (hi : i < 9) (hx : x < 512) :
    (mark i).testBit x = x.testBit i := by
  have t : mark i = recordBits (fun y => y.testBit i) 512 := checkedMarks ⟨i,hi⟩
  rw [t, Bool.eq_iff_iff, recordBits_eq]
  simp [hx]

theorem bit_cap {x k : ℕ} (hx : x < 512) (hk : k < 16) :
    (cap k).testBit x = true ↔ wt x ≤ k := by
  have t : cap k = recordBits (fun y => decide (wt y ≤ k)) 512 := checkedCap ⟨k,hk⟩
  rw [t, recordBits_eq]
  simp [hx]

theorem wt_eq {x : ℕ} (hx : x < 512) : wt x = countTo x 9 :=
  (checkedTables ⟨x,hx⟩).1

theorem countTo_le (x n : ℕ) : countTo x n ≤ n := by
  induction n with
  | zero => simp [countTo]
  | succ n ih => rw [countTo]; split <;> omega

theorem wt_le {x : ℕ} (hx : x < 512) : wt x ≤ 9 := wt_eq hx ▸ countTo_le x 9

theorem countTo_sum (x n : ℕ) : countTo x n =
    ∑ j ∈ range n, if x.testBit j then 1 else 0 := by
  induction n with
  | zero => simp [countTo]
  | succ n ih => rw [countTo, sum_range_succ, ih]

theorem wt_sum {x : ℕ} (hx : x < 512) :
    wt x = ∑ j ∈ range 9, if x.testBit j then 1 else 0 := by
  rw [wt_eq hx, countTo_sum]

theorem hits (x y : ℕ) (hy : y < 512) (n : ℕ) (hn : n ≤ 9) :
    ((someHit x n).testBit y = true ↔ 1 ≤ countTo (x &&& y) n) ∧
    ((twoHits x n).testBit y = true ↔ 2 ≤ countTo (x &&& y) n) := by
  induction n with
  | zero => simp [someHit,twoHits,countTo]
  | succ n ih =>
    specialize ih (by omega)
    rw [someHit,twoHits,countTo,Nat.testBit_and]
    by_cases h : x.testBit n = true
    · simp only [h, ite_true, Nat.testBit_or, Nat.testBit_and, bit_mark (i := n) (by omega) hy,
        Bool.or_eq_true, Bool.and_eq_true, ih.1, ih.2]
      cases y.testBit n <;> simp
      omega
    · simp [h,ih]

theorem bit_touch {x y : ℕ} (hx : x < 512) (hy : y < 512) :
    (touch x).testBit y = true ↔ 1 ≤ wt (x &&& y) := by
  have e : touch x = someHit x 9 := (checkedTables ⟨x,hx⟩).2.1
  rw [e, wt_eq (Nat.lt_of_le_of_lt Nat.and_le_left hx)]
  exact (hits x y hy 9 le_rfl).1

theorem bit_twice {x y : ℕ} (hx : x < 512) (hy : y < 512) :
    (twice x).testBit y = true ↔ 2 ≤ wt (x &&& y) := by
  have e : twice x = twoHits x 9 := (checkedTables ⟨x,hx⟩).2.2.1
  rw [e, wt_eq (Nat.lt_of_le_of_lt Nat.and_le_left hx)]
  exact (hits x y hy 9 le_rfl).2

theorem bit_required {x y : ℕ} (hx : x < 512) (hy : y < 512)
    (hall : ∀ j < 9, x.testBit j = true → y.testBit j = true) :
    (required x).testBit y = true := by
  have e : required x = allHit x 9 := (checkedTables ⟨x,hx⟩).2.2.2.1
  suffices h : ∀ n ≤ 9, (allHit x n).testBit y = true by rw [e]; exact h _ le_rfl
  intro n hn
  induction n with
  | zero => exact bit_allWords hy
  | succ n ih =>
    rw [allHit, Nat.testBit_and, Bool.and_eq_true]
    refine ⟨ih (by omega), ?_⟩
    split
    · rw [bit_mark (by omega) hy]
      exact hall n (by omega) (by assumption)
    · exact bit_allWords hy

theorem bit_symOK {x y : ℕ} (hx : x < 512) (hy : y < 512)
    (hall : ∀ j < 9, x.testBit j = true → y.testBit j = true →
      0 < j ∧ y.testBit (j-1) = true) :
    (symOK x).testBit y = true := by
  have e : symOK x = adjOK x 9 := (checkedTables ⟨x,hx⟩).2.2.2.2.1
  suffices h : ∀ n ≤ 9, (adjOK x n).testBit y = true by rw [e]; exact h _ le_rfl
  intro n hn
  induction n with
  | zero => exact bit_allWords hy
  | succ n ih =>
    rw [adjOK, Nat.testBit_and, Bool.and_eq_true]
    refine ⟨ih (by omega), ?_⟩
    by_cases h : x.testBit n = true
    · rw [ite_eq_left h,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_xor,
        bit_allWords hy,bit_mark (by omega) hy]
      by_cases t : y.testBit n = true
      · obtain ⟨h1,h2⟩ := hall n (by omega) h t
        right
        rw [ite_eq_right (show ¬(n == 0) = true by simp; omega),bit_mark (by omega) hy,h2]
      · left; simp [t]
    · rw [ite_eq_right h]; exact bit_allWords hy

def key (x : ℕ) := 512 * wt x + x

theorem bit_later {x y : ℕ} (hx : x < 512) (hy : y < 512)
    (h : key x ≤ key y) : (later x).testBit y = true := by
  have e : later x = afterMask x := (checkedTables ⟨x,hx⟩).2.2.2.2.2
  have hw := wt_le hx
  have aux (k : ℕ) (hk : k < 16) (lw : k < wt y) :
      (allWords ^^^ cap k).testBit y = true := by
    have h1 := bit_cap hy hk
    have h2 : (cap k).testBit y = false := Bool.eq_false_iff.mpr (fun ht => (not_le_of_gt lw) (h1.mp ht))
    rw [Nat.testBit_xor,bit_allWords hy,h2];rfl
  unfold key at h
  rw [e, afterMask, Nat.testBit_or, Bool.or_eq_true]
  by_cases lt : wt x < wt y
  · exact .inl (aux (wt x) (by omega) lt)
  right
  rw [Nat.testBit_and, Bool.and_eq_true]
  constructor
  · split
    · exact bit_allWords hy
    · have : wt x ≠ 0 := by simpa using ‹¬ (wt x == 0) = true›
      exact aux _ (by omega) (by omega)
  · rw [Nat.testBit_xor,bit_allWords hy,Nat.testBit_two_pow_sub_one,
      decide_eq_false (show ¬ y < x by omega)]
    rfl
