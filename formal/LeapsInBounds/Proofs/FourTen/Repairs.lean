module
public import LeapsInBounds.Proofs.FourTen.Tables
public import LeapsInBounds.Proofs.FourTen.Colors
public import LeapsInBounds.Proofs.FourTen.Select
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
A necessary condition for two active rows to be in the same chosen
symbol class. When the symbol changes, both lose an agreement. Every
word then uncovered must admit all three different repairs among the
other seven rows. All tests use a single coloring of those seven rows.
-/

def stripeUnion (x c : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a::l, i => (if a.testBit x then paint i c else 0) ||| stripeUnion x c l (i+1)

def adjust (l : List ℕ) (x : ℕ) :=
  stripeUnion x 0 l 0 &&& stripeUnion x 1 l 0 &&& stripeUnion x 2 l 0

def allow (l : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, v => v != 0
  | k+1, z, v => v != 0 && (z == 0 || allow l k (rest z) (v &&& adjust l (high z)))

def subtractAll (z : ℕ) (f : ℕ → ℕ) (L : List ℕ) :=
  L.foldl (fun t x => exc t (f x)) z

def gap (u v : ℕ) (A P : List ℕ) :=
  subtractAll (subtractAll (exc (exc full (fast3 u)) (fast3 v)) fast2 A) fast3 P

def aid (A P : List ℕ) := A.map fast1 ++ P.map fast2
def possible (u v : ℕ) (A P : List ℕ) := allow (aid A P) 256 (gap u v A P) (ones 2187)

def Repair (u v : ℕ) (A P : List ℕ) :=
  ∃ (l : List (Fin 9)) (f c : Fin 9 → ℕ), l.length = 7 ∧
    (∀ r ∈ l, c r < 3) ∧ l.map f = aid A P ∧
    ∀ x : ℕ, (gap u v A P).testBit x = true →
      ∀ d < 3, ∃ r ∈ l, c r = d ∧ (f r).testBit x = true

theorem bit_subtract {z x : ℕ} {f : ℕ → ℕ} {A : List ℕ} :
    (subtractAll z f A).testBit x = true ↔
      z.testBit x = true ∧ ∀ v ∈ A, ¬ (f v).testBit x = true := by
  induction A generalizing z with
  | nil => simp [subtractAll]
  | cons v A ih =>
    rw [show subtractAll z f (v::A) = subtractAll (exc z (f v)) f A from rfl, ih]
    simp only [bit_exc,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,and_assoc,
      List.forall_mem_cons]

theorem bit_gap {x u v : ℕ} {A P : List ℕ} (h : (gap u v A P).testBit x = true) :
    x < 256 ∧ score x u < 3 ∧ score x v < 3 ∧ (∀ w ∈ A, score x w < 2) ∧
    (∀ w ∈ P, score x w < 3) := by
  simp only [gap,bit_subtract,bit_exc,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    full_bit,fast3_eq,fast2_eq] at h
  have hx := h.1.1.1.1
  simp only [ne_eq,bit_thrice hx,bit_twice hx,not_le] at h
  exact ⟨hx,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

private theorem bit_stripeUnion {x c i n : ℕ} {l : List (Fin 9)} {f : Fin 9 → ℕ}
    (hc : c < 3) (hn : n < 2187) (hl : i + l.length ≤ 7) {r : Fin 9}
    (hr : r ∈ l) (hit : (f r).testBit x = true)
    (matchColor : ∀ j, ∀ hj : j < l.length, l[j] = r → trit n (i+j) = c) :
    (stripeUnion x c (l.map f) i).testBit n = true := by
  induction l generalizing i with
  | nil => simp at hr
  | cons a t ih =>
    rw [List.length_cons] at hl
    rw [List.map_cons,stripeUnion,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp hr with rfl|ht
    · left
      simp only [hit, ↓reduceIte]
      rw [paint_spec hn (by omega) hc]
      exact matchColor 0 (by simp) rfl
    · right
      refine ih (by omega) ht ?_
      intro j hj he
      rw [show i+1+j = i+(j+1) by omega]
      exact matchColor (j+1) (by simpa using hj) he

theorem allow_ok {z n q : ℕ} {l : List ℕ} {s : ℕ}
    (hv : q.testBit n = true)
    (cover : ∀ x : ℕ, z.testBit x = true → (adjust l x).testBit n = true) :
    allow l s z q = true := by
  induction s generalizing z q with
  | zero =>
    have hq : q ≠ 0 := fun eq => by simp [eq] at hv
    simp [allow,hq]
  | succ s ih =>
    have hq : q ≠ 0 := fun eq => by simp [eq] at hv
    by_cases hz : z = 0
    · simp [allow,hq,hz]
    have h : (q &&& adjust l (high z)).testBit n = true := by
      simp only [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨hv,cover _ (top_bit hz)⟩
    have hh := ih h (fun x hx => cover x ((bit_rest z x).mp hx).2)
    simp [allow,hq,hh]

theorem possible_ok {u v : ℕ} {A P : List ℕ} (h : Repair u v A P) :
    possible u v A P = true := by
  obtain ⟨l,f,c,len,mc,he,hc⟩ := h
  let tags := l.map c
  have htags : ∀ a ∈ tags, a < 3 := by
    intro a ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    exact mc r hr
  have ht : joinColor tags < 2187 := by
    have hh := joinColor_lt tags htags
    rw [show tags.length = 7 by simp [tags,len]] at hh
    exact hh
  refine allow_ok (n := joinColor tags) (by simp [bit_ones,ht]) ?_
  intro x hx
  have step (d : ℕ) (hd : d < 3) :
      (stripeUnion x d (aid A P) 0).testBit (joinColor tags) = true := by
    obtain ⟨r,hr,hc',hh⟩ := hc x hx d hd
    rw [← he]
    refine bit_stripeUnion hd ht (by omega) hr hh ?_
    intro j hj hrj
    rw [zero_add,trit_join tags htags _ (by simpa [tags] using hj)]
    simp [tags,hrj,hc']
  simp only [adjust,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨⟨step 0 (by decide),step 1 (by decide)⟩,step 2 (by decide)⟩

end LeapsInBounds.Proofs.FourTen
