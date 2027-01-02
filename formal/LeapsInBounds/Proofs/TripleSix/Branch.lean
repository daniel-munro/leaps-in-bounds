module
public import LeapsInBounds.Proofs.TripleSix.Step


@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000


def allTo (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && allTo p n

theorem allTo_ok {p : ℕ → Bool} {n : ℕ} (h : allTo p n = true)
    {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allTo,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
    · exact e.symm ▸ h.1
    · exact ih h.2 e

theorem everyBit_ok {p : ℕ → Bool} {f m : ℕ} (h : everyBit p f m = true)
    {x : ℕ} (hx : m.testBit x = true) : p x = true := by
  induction f generalizing m with
  | zero =>
    simp only [everyBit,beq_iff_eq] at h
    simp [h] at hx
  | succ f ih =>
    have hm : m ≠ 0 := fun e => by simp [e] at hx
    simp only [everyBit,beq_iff_eq,hm,↓reduceIte,Bool.and_eq_true] at h
    by_cases e : pick m = x
    · rw [← e];exact h.1
    · exact ih h.2 (by simp [Nat.testBit_xor,hx,e])

/-- Packed vectors used to propose injections. The extra inverse is checked on every input. -/
def at4 (w i : ℕ) := (w >>> (4*i)) &&& 15

def bijCheck (n w : ℕ) : Bool :=
  allTo (fun i => decide (at4 w i < n) &&
    (at4 w (n + at4 w i) == i)) n

theorem bijCheck_lt {n w : ℕ} (h : bijCheck n w = true) {i : ℕ} (hi : i < n) :
    at4 w i < n := by
  have q := allTo_ok h hi
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at q
  exact q.1

theorem bijCheck_inj {n w : ℕ} (h : bijCheck n w = true) {i j : ℕ}
    (hi : i < n) (hj : j < n) (eq : at4 w i = at4 w j) : i = j := by
  have u := allTo_ok h hi
  have v := allTo_ok h hj
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at u v
  exact u.2.symm.trans ((congrArg (fun k => at4 w (n+k)) eq).trans v.2)

/-- Encode a catalogue entry by the nine consecutive rows, each with twelve bits. -/
def relabelOK (word diagram p q : ℕ) := bijCheck 9 p && bijCheck 12 q &&
    allTo (fun r => allTo (fun j => diagram.testBit (12*r + j) ==
      word.testBit (9 * at4 q j + at4 p r)) 12) 9

structure Permutes (word diagram p q : ℕ) : Prop where
  rows : bijCheck 9 p = true
  cols : bijCheck 12 q = true
  cell : ∀ r < 9, ∀ j < 12, diagram.testBit (12*r + j) =
    word.testBit (9 * at4 q j + at4 p r)

theorem relabel_ok {word diagram p q : ℕ} (h : relabelOK word diagram p q = true) :
    Permutes word diagram p q := by
  simp only [relabelOK,Bool.and_eq_true] at h
  exact ⟨h.1.1,h.1.2,fun _ hr _ hj => beq_iff_eq.mp (allTo_ok (allTo_ok h.2 hr) hj)⟩

def Covers (accept : ℕ → Bool) (n : ℕ) (s : State) : Prop :=
  ∀ P T, At s P T → T.length = n → accept (encode (P++T)) = true

theorem tested {accept : ℕ → Bool} {n : ℕ} {s : State}
    (h : explore (fun t => accept t.word) 0 n s = true) : Covers accept n s := by
  induction n generalizing s with
  | zero =>
    intro P T hs ht
    have : T = [] := by simpa using ht
    subst T
    rw [List.append_nil,← hs.code]
    exact h
  | succ k ih =>
    intro P T hs ht
    cases T with
    | nil => simp at ht
    | cons x L =>
      have e : L.length = k := by simpa using ht
      have g := first_live hs
      rw [e] at g
      rw [explore,zero_add] at h
      have t := ih (everyBit_ok h g) _ _ (advance hs) e
      simpa using t

def Visits (accept : ℕ → Bool) (n : ℕ) (s : State) : List ℕ → Prop
  | [] => True
  | x::xs => Covers accept n (nextState s x) ∧ Visits accept n s xs

theorem selectVisit {f : ℕ → Bool} {n : ℕ} {s : State} {X : List ℕ}
    (h : Visits f n s X) {x : ℕ} (hx : x ∈ X) : Covers f n (nextState s x) := by
  induction X with
  | nil => simp at hx
  | cons y L ih =>
    rw [Visits] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 hx

theorem branches {f : ℕ → Bool} {n : ℕ} {s : State} (X : List ℕ)
    (h : everyBit (fun x => X.contains x) 512 (options s (n+1)) = true)
    (v : Visits f n s X) : Covers f (n+1) s := by
  intro P T hs ht
  cases T with
  | nil => simp at ht
  | cons x R =>
    have e : R.length = n := by simpa using ht
    have g := first_live hs
    rw [e] at g
    have a : x ∈ X := by simpa using everyBit_ok h g
    have t := selectVisit v a _ _ (advance hs) e
    simpa using t

theorem check_links {f : ℕ → Bool} (h : Covers f 12 initial) (X : List ℕ) (L : Link X) :
    f (encode X) = true := by simpa using h [] X (start L) L.len

end LeapsInBounds.Proofs.TripleSix
