module
public import LeapsInBounds.Proofs.FourTen.Order
public import LeapsInBounds.Proofs.FourTen.Tables
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-!
At each step, disallow a new row if one elementary adjacent transposition
preserves every earlier row and strictly lowers it. Both the stabilizer
masks and the forbidden masks are verified on all 256 words.
-/

structure Cut where
  code : ℕ
  moved : ℕ
  lower : ℕ

def moves : List Cut :=
  [⟨983092749537,0x7bde7bde7bde7bde7bde7bde7bde7bde7bde7bde7bde7bde7bde7bde7bde7bde,0x7310731073107310731073107310731073107310731073107310731073107310⟩,
   ⟨983092749528,0xffff0ffff0ffff00ffff0ffff0ffff00ffff0ffff0ffff00ffff0ffff0ffff0,0xfff00ff000f00000fff00ff000f00000fff00ff000f00000fff00ff000f0000⟩,
   ⟨983092749492,0xffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000,0xffffffffffff00000000ffffffff000000000000ffff0000000000000000⟩,
   ⟨983092748772,0x3333333333333333333333333333333333333333333333333333333333333333,0x2222222222222222222222222222222222222222222222222222222222222222⟩,
   ⟨983092746468,0x6666666666666666666666666666666666666666666666666666666666666666,0x4444444444444444444444444444444444444444444444444444444444444444⟩,
   ⟨983092737252,0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x8888888888888888888888888888888888888888888888888888888888888888⟩,
   ⟨983092552932,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff,0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0⟩,
   ⟨983091963108,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0,0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f00⟩,
   ⟨983089603812,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000⟩,
   ⟨983042417892,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff,0xffff000000000000ffff000000000000ffff000000000000ffff0000⟩,
   ⟨982891422948,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000,0xffff000000000000ffff000000000000ffff000000000000ffff00000000⟩,
   ⟨982287443172,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xffff000000000000ffff000000000000ffff000000000000ffff000000000000⟩,
   ⟨970207847652,0xffffffffffffffffffffffffffffffff,0xffffffffffffffff0000000000000000⟩,
   ⟨931553141988,0xffffffffffffffffffffffffffffffff0000000000000000,0xffffffffffffffff00000000000000000000000000000000⟩,
   ⟨776934319332,0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xffffffffffffffff000000000000000000000000000000000000000000000000⟩]

def strict (g : Cut) : Bool :=
  validMap g.code &&
    allBelow (fun x =>
      ((g.moved.testBit x) || (acts g.code x == x)) &&
      (!g.lower.testBit x || decide (acts g.code x < x))) 256

theorem valid_moves : moves.all strict = true := by decide +kernel

def seen (A : List ℕ) := A.foldr (fun x z => (2^x) ||| z) 0

def forbidden (m : ℕ) : List Cut → ℕ
  | [] => 0
  | g::t => if m &&& g.moved == 0 then g.lower ||| forbidden m t else forbidden m t

theorem seen_mem {x : ℕ} {P : List ℕ} (h : x ∈ P) : (seen P).testBit x = true := by
  induction P with
  | nil => simp at h
  | cons u P ih =>
    rw [show seen (u::P) = 2^u ||| seen P from rfl,Nat.testBit_or,Bool.or_eq_true,
      Nat.testBit_two_pow,decide_eq_true_eq]
    exact (List.mem_cons.mp h).imp Eq.symm ih

private theorem avoids_cut {P : List ℕ} {v : ℕ} {g : Cut}
    (h : Best (P ++ [v])) (small : Short (P ++ [v]))
    (ok : strict g = true) (stable : seen P &&& g.moved = 0) :
    g.lower.testBit v ≠ true := by
  intro he
  rw [strict,Bool.and_eq_true] at ok
  have same : P.map (acts g.code) = P := by
    have hh (x : ℕ) (hx : x ∈ P) : acts g.code x = id x := by
      have e := congrArg (fun z : ℕ => z.testBit x) stable
      simp only [Nat.testBit_and,seen_mem hx,Bool.true_and,Nat.zero_testBit] at e
      have a := allBelow_ok ok.2 x (small.left _ hx)
      simpa [e] using (Bool.and_eq_true_iff.mp a).1
    simpa using List.map_congr_left hh
  have a := allBelow_ok ok.2 v (small.right v List.mem_cons_self)
  have less : acts g.code v < v := by simpa [he] using (Bool.and_eq_true_iff.mp a).2
  exact (Nat.not_lt.mpr (h.last (valid_iso ok.1) same)) less

theorem avoids {P : List ℕ} {v : ℕ} (h : Best (P ++ [v])) (small : Short (P ++ [v]))
    {G : List Cut} (ok : G.all strict = true) :
    (forbidden (seen P) G).testBit v ≠ true := by
  induction G with
  | nil => simp [forbidden]
  | cons g G ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [forbidden]
    split
    · rename_i hs
      rw [Nat.testBit_or, ne_eq, Bool.or_eq_true]
      exact fun b => b.elim (avoids_cut h small ok.1 (beq_iff_eq.mp hs)) (ih ok.2)
    · exact ih ok.2

def near (d u : ℕ) :=
  if 85 ≤ d then fast1 u else
  if 21 ≤ d then fast2 u else
  if 5 ≤ d then fast3 u else
  if 1 ≤ d then 2^u else 0

theorem near_bound {v d u : ℕ} (h : d ≤ leader (score v u)) (hv : v < 256) :
    (near d u).testBit v ≠ true := by
  intro a
  have hs := score_le v u
  by_cases eq : u = v
  · subst u
    have e : score v v = 4 := by simp [score]
    simp only [e,leader] at h
    have : d = 0 := by omega
    simp [near,this] at a
  simp only [near,fast1_eq,fast2_eq,fast3_eq] at a
  split_ifs at a
  · rw [bit_once hv] at a
    generalize score v u = j at *
    interval_cases j <;> simp [leader] at h <;> omega
  · rw [bit_twice hv] at a
    generalize score v u = j at *
    interval_cases j <;> simp [leader] at h <;> omega
  · rw [bit_thrice hv] at a
    generalize score v u = j at *
    interval_cases j <;> simp [leader] at h <;> omega
  · simp [eq] at a
  · simp at a

def tooNear (d : ℕ) (P : List ℕ) := P.foldr (fun u z => near d u ||| z) 0

theorem not_near {d v : ℕ} {P : List ℕ} (hv : v < 256)
    (h : ∀ x ∈ P, d ≤ leader (score v x)) : (tooNear d P).testBit v ≠ true := by
  induction P with
  | nil => simp [tooNear]
  | cons u P ih =>
    rw [show tooNear d (u::P) = near d u ||| tooNear d P from rfl, Nat.testBit_or, ne_eq, Bool.or_eq_true]
    exact fun e => e.elim (near_bound (h _ List.mem_cons_self) hv)
      (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

def threshold : List ℕ → ℕ
  | _::b::_ => b
  | _ => 0

theorem separated {P : List ℕ} {v : ℕ} (h : Best (P ++ [v])) :
    ∀ x ∈ P, threshold P ≤ leader (score v x) := by
  rcases P with _|⟨a,_|⟨b,t⟩⟩
  · simp
  · simp [threshold]
  · have pw : ((a::b::t) ++ [v]).Pairwise (fun x y => b ≤ leader (score y x)) :=
      h.separation
    exact fun x hx => (List.pairwise_append.mp pw).2.2 x hx v List.mem_cons_self

def options (P : List ℕ) :=
  exc full (ones (P.getLast?.getD 0) ||| forbidden (seen P) moves ||| tooNear (threshold P) P)

theorem options_ok {v : ℕ} {P : List ℕ} (h : Best (P ++ [v])) (s : Short (P ++ [v])) :
    (options P).testBit v = true := by
  have hv := s.right v List.mem_cons_self
  have hs : P.getLast?.getD 0 ≤ v := by
    cases P using List.reverseRecOn with
    | nil => simp
    | append_singleton Q u =>
      rw [List.append_assoc] at h s
      simpa using (show u ≤ v from Best.sorted (P := Q) (T := []) h s)
  have ne := not_near hv (separated h)
  have fm := avoids h s valid_moves
  simp only [options,bit_exc,Bool.and_eq_true,full_bit,Bool.not_eq_true',Bool.eq_false_iff,
    ne_eq,Nat.testBit_or,Bool.or_eq_true,bit_ones,decide_eq_true_eq]
  exact ⟨hv,fun e => e.elim (fun t => t.elim (Nat.not_lt.mpr hs) fm) ne⟩

end LeapsInBounds.Proofs.FourTen
