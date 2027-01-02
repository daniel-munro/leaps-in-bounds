module
public import LeapsInBounds.Proofs.FourTen.Repairs
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-!
The number of rows that can help an uncovered input must be at least
three. Maintain the sets with at least one, two, or three hits in parallel.
-/

def triple : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, d => d
  | b::t, a, c, d => triple t (a ||| b) (c ||| (a &&& b)) (d ||| (c &&& b))

def plenty (u v : ℕ) (A P : List ℕ) :=
  exc (gap u v A P) (triple (aid A P) 0 0 0) == 0

theorem triple_ok (x : ℕ) (l : List ℕ) {a b d k : ℕ}
    (ha : a.testBit x = true ↔ 1 ≤ k) (hb : b.testBit x = true ↔ 2 ≤ k)
    (hd : d.testBit x = true ↔ 3 ≤ k) :
    (triple l a b d).testBit x = true ↔
      3 ≤ k + (l.filter (fun v => v.testBit x)).length := by
  induction l generalizing a b d k with
  | nil => simpa [triple] using hd
  | cons u t ih =>
    rw [triple,List.filter_cons]
    by_cases h : u.testBit x = true
    · simp only [h,↓reduceIte,List.length_cons]
      rw [show k + ((t.filter fun v => v.testBit x).length + 1) =
        k + 1 + (t.filter fun v => v.testBit x).length by omega]
      apply ih (k := k+1)
      all_goals simp only [Nat.testBit_or,Nat.testBit_and,Bool.and_eq_true,Bool.or_eq_true,h,ha,hb,hd]
      all_goals simp
      all_goals omega
    · simp only [h]
      apply ih (k := k)
      all_goals simp only [Nat.testBit_or,Nat.testBit_and,Bool.and_eq_true,Bool.or_eq_true,h,ha,hb,hd]
      all_goals simp

theorem plenty_ok {u v : ℕ} {A P : List ℕ} (h : Repair u v A P) :
    plenty u v A P = true := by
  obtain ⟨l,f,c,_,_,he,hc⟩ := h
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro x
  rw [bit_exc]
  by_cases hx : (gap u v A P).testBit x = true
  · let t := l.filter (fun r => (f r).testBit x)
    have incl : range 3 ⊆ (t.map c).toFinset := by
      intro d hd
      obtain ⟨r,hr,hd',hm⟩ := hc x hx d (mem_range.mp hd)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,hm⟩,hd'⟩)
    have hc' := (card_le_card incl).trans (List.toFinset_card_le (t.map c))
    rw [card_range,List.length_map] at hc'
    have e : (triple (aid A P) 0 0 0).testBit x = true := by
      apply (triple_ok x _ (k := 0) (by simp) (by simp) (by simp)).mpr
      rw [← he,List.filter_map,List.length_map,zero_add]
      exact hc'
    simp [e]
  · simp [hx]

end LeapsInBounds.Proofs.FourTen
