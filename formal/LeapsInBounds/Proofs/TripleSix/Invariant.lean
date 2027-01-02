module
public import LeapsInBounds.Proofs.TripleSix.Search
public import LeapsInBounds.Proofs.TripleSix.Bits


@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000


def usedAt (j : ℕ) (X : List ℕ) := (X.map fun x => if x.testBit j then 1 else 0).sum

def bill (t : ℕ) (X : List ℕ) := (X.map fun x => wt (t &&& x) - 1).sum

def encode (X : List ℕ) := X.foldl (fun w x => w * 512 + x) 0

def Small (x : ℕ) := x < 512 ∧ 3 ≤ wt x

structure Link (X : List ℕ) : Prop where
  len : X.length = 12
  small : ∀ x ∈ X, Small x
  height : ∀ j < 9, usedAt j X = 5
  pairs : ∀ x ∈ X, ∀ y ∈ X, 1 ≤ wt (x &&& y)
  sorted : ∀ P x T, X = P ++ x :: T → ∀ y ∈ T, key x ≤ key y
  adj : ∀ P x T, X = P ++ x :: T → ∀ j, 0 < j → j < 9 →
    (∀ y ∈ P, y.testBit j = y.testBit (j-1)) →
    x.testBit j = true → x.testBit (j-1) = true

theorem usedAt_cons (j x : ℕ) (X : List ℕ) :
    usedAt j (x::X) = (if x.testBit j then 1 else 0) + usedAt j X := by
  simp [usedAt]

theorem usedAt_le (j : ℕ) (X : List ℕ) : usedAt j X ≤ X.length := by
  induction X with
  | nil => simp [usedAt]
  | cons x L ih => rw [usedAt_cons,List.length_cons]; split <;> omega

theorem bond_sum (t : ℕ) (X : List ℕ) (h : t < 512) :
    (X.map fun x => wt (t &&& x)).sum =
      ∑ j ∈ range 9, if t.testBit j then usedAt j X else 0 := by
  induction X with
  | nil => simp [usedAt]
  | cons x L ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [wt_sum (Nat.lt_of_le_of_lt Nat.and_le_left h), ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [usedAt_cons, Nat.testBit_and]
    cases t.testBit j <;> simp

theorem bill_add {X : List ℕ} (h : ∀ x ∈ X, 1 ≤ wt (t &&& x)) :
    bill t X + X.length = (X.map fun x => wt (t &&& x)).sum := by
  induction X with
  | nil => simp [bill]
  | cons x L ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    specialize ih b
    simp only [bill,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem paid {X : List ℕ} (L : Link X) {t : ℕ} (ht : t ∈ X) (h : wt t = 3) :
    bill t X = 3 := by
  have ht0 := (L.small _ ht).1
  have e := bill_add (L.pairs _ ht)
  rw [L.len,bond_sum t X ht0] at e
  have a : (∑ j ∈ range 9, if t.testBit j then usedAt j X else 0) = 5 * wt t := by
    rw [wt_sum ht0, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [L.height _ (mem_range.mp hj)]
    split <;> simp
  omega

theorem bill_append (t : ℕ) (P T : List ℕ) : bill t (P ++ T) = bill t P + bill t T := by
  simp [bill]

theorem bill_cons (t x : ℕ) (T : List ℕ) :
    bill t (x :: T) = wt (t &&& x) - 1 + bill t T := by simp [bill]

theorem bill_lower {t x : ℕ} {P : List ℕ} (h : x ∈ P) :
    wt (t &&& x) - 1 ≤ bill t P := by
  obtain ⟨A,B,rfl⟩ := List.append_of_mem h
  rw [bill_append,bill_cons]
  omega

theorem weight_sum (X : List ℕ) (h : ∀ x ∈ X, x < 512) :
    (X.map wt).sum = ∑ j ∈ range 9, usedAt j X := by
  induction X with
  | nil => simp [usedAt]
  | cons x L ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    rw [List.map_cons,List.sum_cons,wt_sum a,ih b,← sum_add_distrib]
    exact sum_congr rfl fun j _ => (usedAt_cons _ _ _).symm

theorem total {X : List ℕ} (L : Link X) : (X.map wt).sum = 45 := by
  rw [weight_sum X (fun x h => (L.small _ h).1)]
  rw [sum_congr (s₂:=range 9) (g:=fun _ => 5) rfl (fun j h => L.height _ (mem_range.mp h))]
  simp

theorem key_mono {x y : ℕ} (hy : y < 512) (h : key x ≤ key y) : wt x ≤ wt y := by
  unfold key at h
  omega

theorem minTotal {l : ℕ} {T : List ℕ} (h : ∀ y ∈ T, l ≤ wt y) :
    l * T.length ≤ (T.map wt).sum := by
  induction T with
  | nil => simp
  | cons y t ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    specialize ih b
    rw [List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons]
    omega

theorem maxTotal {T : List ℕ} (h : ∀ y ∈ T, y < 512) :
    (T.map wt).sum ≤ 9 * T.length := by
  induction T with
  | nil => simp
  | cons y t ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    specialize ih b
    have := wt_le a
    rw [List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons]
    omega

def val3 (a b c : Bool) : ℕ :=
  (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0)

def value (s : State) (j : ℕ) : ℕ :=
  val3 (s.a.testBit j) (s.b.testBit j) (s.c.testBit j)

theorem increment : ∀ a b c x : Bool, val3 a b c + (if x then 1 else 0) ≤ 5 →
    val3 (a ^^ x) (b ^^ (a && x)) (c ^^ (a && b && x)) =
      val3 a b c + (if x then 1 else 0) := by decide

theorem hasFull : ∀ a b c : Bool, (a && c && (true ^^ b)) = true → val3 a b c = 5 := by
  decide

theorem hasDue : ∀ a b c : Bool, ∀ n : Fin 6,
    ((if (5-n.val) &&& 1 == 0 then true ^^ a else a) &&
     (if (5-n.val) &&& 2 == 0 then true ^^ b else b) &&
     (if (5-n.val) &&& 4 == 0 then true ^^ c else c)) = true →
      val3 a b c + n.val = 5 := by decide

theorem bit511 {j : ℕ} (hj : j < 9) : Nat.testBit 511 j = true := by
  change Nat.testBit (2^9-1) j = true
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true hj]

theorem full_correct {s : State} {j : ℕ} (hj : j < 9)
    (h : (full s).testBit j = true) : value s j = 5 := by
  unfold full at h
  simp only [Nat.testBit_and,Nat.testBit_xor,bit511 hj,Bool.and_true] at h
  exact hasFull _ _ _ h

theorem ite_testBit (p : Prop) [Decidable p] (x y j : ℕ) :
    (if p then x else y).testBit j = (if p then x.testBit j else y.testBit j) := by
  split <;> rfl

theorem due_correct {s : State} {n j : ℕ} (hj : j < 9)
    (h : (due s n).testBit j = true) : value s j + n = 5 := by
  unfold due at h
  split at h
  · simp at h
  · have hN : n < 6 := by omega
    refine hasDue _ _ _ ⟨n,hN⟩ ?_
    simp only [Nat.testBit_and,ite_testBit,Nat.testBit_xor,bit511 hj,Bool.and_true] at h
    exact h

theorem full_small (s : State) : full s < 512 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 511 < 512)

theorem due_small (s : State) (n : ℕ) : due s n < 512 := by
  unfold due
  split
  · decide
  · exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 511 < 512)

structure At (s : State) (P T : List ℕ) : Prop where
  link : Link (P ++ T)
  a : ∀ j < 9, value s j + usedAt j T = 5
  free : s.free = (T.map wt).sum
  sym : s.sym < 512
  ties : ∀ j < 9, s.sym.testBit j = true → 0 < j ∧ ∀ y ∈ P, y.testBit j = y.testBit (j-1)
  live : ∀ y ∈ T, s.live.testBit y = true
  triples : ∀ t, s.triples.testBit t = true → t ∈ P ∧ wt t = 3
  code : s.word = encode P

theorem start {X : List ℕ} (h : Link X) : At initial [] X := by
  refine ⟨by simpa using h, ?_, (total h).symm, by decide, ?_, ?_, ?_, rfl⟩
  · intro j hj
    rw [h.height j hj]
    simp [value,initial,val3]
  · intro j _ hj
    refine ⟨Nat.pos_of_ne_zero (fun e => ?_), by simp⟩
    subst j
    contradiction
  · intro y hy
    have hz := h.small _ hy
    have h0 := hz.1
    have h1 := hz.2
    have h2 : (cap 2).testBit y = false :=
      Bool.eq_false_iff.mpr (fun q => by have := (bit_cap h0 (by decide : 2 < 16)).mp q; omega)
    change (allWords ^^^ cap 2).testBit y = true
    rw [Nat.testBit_xor,bit_allWords h0,h2]
    rfl
  · simp [initial]
