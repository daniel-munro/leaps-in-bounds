module
public import LeapsInBounds.Proofs.TripleSix.Auto


@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000


theorem at4_bit (p j i : ℕ) :
    (at4 p j).testBit i = (p.testBit (4*j+i) && decide (i < 4)) := by
  change ((p >>> (4*j)) &&& (2^4 - 1)).testBit i = _
  rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]

theorem place_digit (p j i v : ℕ) (hv : v < 16) :
    at4 (p ||| (v <<< (4*i))) j =
    if j = i then at4 p j ||| v else at4 p j := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [at4_bit, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl,Nat.testBit_or,at4_bit]
    have a : 4*i + t - 4*i = t := by omega
    rw [a,decide_eq_true (show 4*i+t ≥ 4*i by omega),Bool.true_and]
    by_cases ht : t < 4
    · simp [ht]
    · have hs : v < 2^t := Nat.lt_of_lt_of_le (show v < 2^4 from hv)
        (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow hs]
  · rw [ite_eq_right h,at4_bit]
    by_cases ht : t < 4
    · rcases lt_or_gt_of_ne h with lt|gt
      · simp [show ¬4*j+t ≥ 4*i by omega]
      · have hs : v < 2^(4*j+t-4*i) := Nat.lt_of_lt_of_le (show v < 2^4 from hv)
          (Nat.pow_le_pow_right (by decide) (by omega))
        simp [Nat.testBit_lt_two_pow hs]
    · simp [ht]

def Respects (f : Equiv.Perm (Fin 11)) (p h : ℕ) : Prop :=
  ∀ i : Fin 11, at4 p i.val = if i.val < h then (f i).val else 0

theorem place_next {f : Equiv.Perm (Fin 11)} {p : ℕ} {i : Fin 11}
    (g : Respects f p i.val) :
    Respects f (p ||| ((f i).val <<< (4*i.val))) (i.val+1) := by
  intro j
  rw [place_digit _ _ _ _ (by omega),g]
  by_cases a : j.val = i.val
  · simp [Fin.ext a]
  · rw [ite_eq_right a]
    split_ifs <;> omega

def FreeFor (f : Equiv.Perm (Fin 11)) (free h : ℕ) :=
  ∀ i : Fin 11, h ≤ i.val → free.testBit (f i).val = true

theorem clear_free {f : Equiv.Perm (Fin 11)} {free : ℕ} {i : Fin 11}
    (h : FreeFor f free i.val) :
    FreeFor f (free ^^^ (1 <<< (f i).val)) (i.val+1) := by
  intro j hj
  have ne : (f i).val ≠ (f j).val := by
    intro e
    have eq : i = j := f.injective (Fin.ext e)
    omega
  rw [Nat.testBit_xor,h j (by omega),Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
    decide_eq_false ne]
  rfl

def MasksOK : Prop := ∀ k < 66, verifyMasks k = true

theorem legal_digit (masks : MasksOK)
    {k : ℕ} (hk : k < 66) {f : Equiv.Perm (Fin 11)} (h : Matches k k f)
    {p : ℕ} {i : Fin 11} (g : Respects f p i.val) :
    (cut k i.val p i.val).testBit (f i).val = true := by
  have rule (j v : Fin 11) :
      (decide (color k j.val = color k v.val) ==
        (classMask k j.val).testBit v.val) = true ∧
      (contact k j.val (common k j.val v.val)).testBit v.val = true := by
    have t := allTo_ok (allTo_ok (masks k hk) j.isLt) v.isLt
    rw [Bool.and_eq_true] at t
    exact t
  suffices t : ∀ n ≤ i.val, (cut k i.val p n).testBit (f i).val = true from t _ le_rfl
  intro n hn
  induction n with
  | zero =>
    rw [cut,← beq_iff_eq.mp (rule i (f i)).1,decide_eq_true (equal_color hk hk h i)]
  | succ n ih =>
    let j : Fin 11 := ⟨n,by omega⟩
    have eq : at4 p n = (f j).val := (g j).trans (ite_eq_left (show j.val < i.val by exact hn))
    rw [cut,Nat.testBit_and,ih (by omega),Bool.true_and,eq]
    have u := (rule (f j) (f i)).2
    rw [← h] at u
    exact u

theorem transport {k : ℕ} (hk : k < 66) (keys : MasksOK)
    (a n : ℕ) (f : Equiv.Perm (Fin 11)) (hf : Matches k k f)
    (d : ℕ) (p free : ℕ) (dle : d ≤ 11)
    (has : Respects f p (11-d)) (freeFor : FreeFor f free (11-d))
    (test : traverse k a n d p free = true) :
    ∃ u, Respects f u 11 ∧ checkMap k a n u = true := by
  induction d generalizing p free with
  | zero => exact ⟨p,has,test⟩
  | succ d ih =>
    let i : Fin 11 := ⟨10-d,by omega⟩
    have a0 : 11-(d+1) = i.val := by unfold i; simp
    rw [a0] at has freeFor
    have u : (cut k i.val p i.val &&& free).testBit (f i).val = true := by
      rw [Nat.testBit_and,legal_digit keys hk hf has,freeFor i le_rfl];rfl
    rw [traverse] at test
    have next := everyBit_ok test u
    have e : 11-d = i.val+1 := by omega
    have now := place_next has
    have after := clear_free freeFor
    rw [← e] at now after
    exact ih _ _ (by omega) now after next

theorem candidate_ok {k p base n r : ℕ}
    (h : (candidate k p base n).testBit r = true) :
    (allChoices k).testBit r = true ∧
    ∀ t < n, (incidence k (mapped p base t)).testBit r = true := by
  induction n with
  | zero => exact ⟨h,by simp⟩
  | succ n ih =>
    rw [candidate,Nat.testBit_and,Bool.and_eq_true] at h
    obtain ⟨one,all⟩ := ih h.1
    refine ⟨one,?_⟩
    intro t ht
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with e|e
    · rw [e]; exact h.2
    · exact all _ e

def Achieved (k v : ℕ) : Prop :=
  ∀ f : Equiv.Perm (Fin 11), Matches k k f →
    ∃ p r, Respects f p 11 ∧ (allChoices k).testBit r = true ∧
      ∀ t < width k, (incidence k (mapped p (pattern k v) t)).testBit r = true

def Handles (k a n : ℕ) : Prop := ∀ b, a ≤ b → b < a+n → Achieved k b

def MapsOK : Prop := ∀ k < 66, Handles k 0 (sizeBases k)

theorem handled (keys : MasksOK) {k : ℕ} (hk : k < 66) (a n : ℕ)
    (test : checkType k a n = true) : Handles k a n := by
  intro b bl bu f hf
  have p : Respects f 0 (11-11) := by intro i; simp [at4]
  have q : FreeFor f 2047 (11-11) := by
    intro i _
    change Nat.testBit (2^11-1) (f i).val = true
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true (f i).isLt]
  obtain ⟨s,hs,ht⟩ := transport hk keys a n f hf 11 0 2047 le_rfl p q test
  have z : candidate k s (pattern k (a+(b-a))) (width k) ≠ 0 := by
    have u := allTo_ok ht (show b-a < n by omega)
    simpa using u
  rw [show a + (b-a) = b by omega] at z
  obtain ⟨g,e⟩ := candidate_ok (Nat.testBit_log2 z)
  exact ⟨s,_,hs,g,e⟩

theorem joined {k a b n : ℕ} (left : Handles k a b) (right : Handles k (a+b) n) :
    Handles k a (b+n) := by
  intro i ha hi
  by_cases h : i < a+b
  · exact left _ ha h
  · exact right _ (by omega) (by omega)
