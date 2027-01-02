module
public import LeapsInBounds.Proofs.TripleSix.DomainData
public import LeapsInBounds.Proofs.TripleSix.Match


@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000


/-- Count the block incidences in all rows at once.
The fourth plane remembers every overflow past seven. -/
structure Tally where
  a : ℕ
  b : ℕ
  c : ℕ
  excess : ℕ

def addMask (s : Tally) (m : ℕ) : Tally :=
  ⟨s.a ^^^ m, s.b ^^^ (s.a &&& m), s.c ^^^ (s.a &&& s.b &&& m),
   s.excess ||| (s.a &&& s.b &&& s.c &&& m)⟩

def tally (k : ℕ) : ℕ → Tally
  | 0 => ⟨0,0,0,0⟩
  | n+1 =>
    let m := incidence k n
    let s := tally k n
    if m == 0 then s else addMask s m

def safe (k : ℕ) :=
  let s := tally k 2048
  (s.excess ||| (if width k == 5 then s.c &&& s.b else s.c &&& (s.a ||| s.b))) == 0

def population (k i n : ℕ) : ℕ := ∑ t ∈ range n,
  if (incidence k t).testBit i then 1 else 0

def readCount (s : Tally) (i : ℕ) :=
  val3 (s.a.testBit i) (s.b.testBit i) (s.c.testBit i)

theorem bit_inc : ∀ a b c m : Bool, (a && b && c && m) = false →
    val3 (a ^^ m) (b ^^ (a && m)) (c ^^ (a && b && m)) =
      val3 a b c + (if m then 1 else 0) := by decide

theorem tally_ok (k i n : ℕ) (h : (tally k n).excess.testBit i = false) :
    population k i n = readCount (tally k n) i := by
  induction n with
  | zero => simp [tally,population,readCount,val3]
  | succ n ih =>
    rw [population,sum_range_succ]
    change population k i n + _ = _
    rw [tally] at h ⊢
    by_cases g : incidence k n = 0
    · simp only [g,beq_self_eq_true,↓reduceIte] at h ⊢
      simpa using ih h
    · simp only [beq_iff_eq,g,↓reduceIte,addMask,Nat.testBit_or,
        Nat.testBit_and,Bool.or_eq_false_iff] at h
      simp only [beq_iff_eq,g,↓reduceIte,ih h.1,readCount,addMask,Nat.testBit_xor,Nat.testBit_and]
      exact (bit_inc _ _ _ _ h.2).symm

theorem count_limit {k : ℕ} (hk : k < 66) (h : safe k = true) (i : ℕ) :
    population k i 2048 ≤ width k := by
  let s := tally k 2048
  have ht : s.excess ||| (if width k == 5 then s.c &&& s.b else s.c &&& (s.a ||| s.b)) = 0 :=
    beq_iff_eq.mp h
  have e := congrArg (fun t : ℕ => t.testBit i) ht
  simp only [Nat.testBit_or,show Nat.testBit 0 i = false by simp,Bool.or_eq_false_iff] at e
  rw [tally_ok _ _ _ e.1]
  have bounds := (tableFacts hk).1
  have he := e.2
  change val3 (s.a.testBit i) (s.b.testBit i) (s.c.testBit i) ≤ width k
  by_cases hw : width k = 5
  · simp only [hw,beq_self_eq_true,↓reduceIte,Nat.testBit_and] at he
    rw [hw]
    exact (show ∀ a b c : Bool, (c && b) = false → val3 a b c ≤ 5 by decide) _ _ _ he
  · have h4 : width k = 4 := by omega
    simp only [beq_iff_eq,hw,↓reduceIte,Nat.testBit_and,Nat.testBit_or] at he
    rw [h4]
    exact (show ∀ a b c : Bool, (c && (a || b)) = false → val3 a b c ≤ 4 by decide) _ _ _ he

def CountsOK := ∀ k < 66, safe k = true

def optionsBlock (k i : ℕ) := (range 2048).filter fun t => (incidence k t).testBit i = true

theorem block_limit {k : ℕ} (hk : k < 66) (h : CountsOK) (i : ℕ) :
    (optionsBlock k i).card ≤ width k := by
  rw [optionsBlock,card_filter]
  exact count_limit hk (h k hk) i
