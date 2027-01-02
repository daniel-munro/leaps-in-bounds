module
public import LeapsInBounds.Proofs.SymbolEdges
public import LeapsInBounds.Proofs.Symbol10
import Mathlib.Tactic

/-!
Playing matching columns in an arbitrary order. The ordinary single-column
step uses the minimal-bad-parts argument of QaryCoveringGame.game_sound.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.PairColumns.Matching
open Finset QaryCoveringGame
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000

def add (w : Words) (i : Fin 10) (a : Fin 4) (m : Score) : Score :=
  fun j => m j + if a = w j i then 1 else 0

def Safe (w : Words) (S : Indices) (m : Score) :=
  ∃ x : Fin 10 → Fin 4, ∀ j, m j + (S.filter fun i => x i = w j i).card < 4

theorem play {w : Words} {S : Indices} {i : Fin 10} {a : Fin 4} {m : Score}
    (hi : i ∈ S) (next : Safe w (S.erase i) (add w i a m)) : Safe w S m := by
  obtain ⟨x,hx⟩ := next
  refine ⟨Function.update x i a,fun j => ?_⟩
  rw [card_filter, ← sum_erase_add _ _ hi]
  have h : (∑ k ∈ S.erase i, if Function.update x i a k = w j k then 1 else 0 : ℕ) =
      ∑ k ∈ S.erase i, if x k = w j k then 1 else 0 := by
    refine sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (mem_erase.mp hk).1]
  rw [h, Function.update_self]
  have T := hx j
  rw [card_filter, add] at T
  omega

theorem ordinary {d : ℕ} {m : Score} (hx : ∀ j, m j < 4)
    (col : Fin 8 → Fin 4) (hcls : ∀ a, 2 ≤ (univ.filter fun j => col j = a).card)
    (hok : stateOK matchTable 8 4 d 2 (lev m) = true) :
    ∃ a, (part m col a).2.2.2 = 0 ∧ inG matchTable 8 (d+1) (QaryCoveringGame.next (lev m) (part m col a)) = true := by
  have hgood : ∃ a, bad matchTable 8 d (lev m) (part m col a) = false := by
    by_contra hall
    push Not at hall
    have hall' : ∀ a, badm matchTable 8 d 2 (lev m) (part m col a) = true := fun a => by
      have h1 : bad matchTable 8 d (lev m) (part m col a) = true := by simpa using hall a
      have h2 := size_part m hx col a
      have h3 : 2 ≤ (univ.filter fun j => col j = a).card := hcls a
      simp only [badm, h1, Bool.true_and, decide_eq_true_eq]
      omega
    have hmin := fun a => exists_min matchTable 8 d 2 (lev m) _ (part m col a) rfl (part_le m col a) (hall' a)
    choose f hf hfv using hmin
    have hfit : canFit (mins matchTable 8 d 2 (lev m)) 4 (lev m) = true := by
      have hle : ∀ a, (f a).1 ≤ (part m col a).1 ∧ (f a).2.1 ≤ (part m col a).2.1 ∧
          (f a).2.2.1 ≤ (part m col a).2.2.1 ∧ (f a).2.2.2 ≤ (part m col a).2.2.2 :=
        fun a => (vle_iff _ _).mp (hfv a)
      refine canFit_of _ 4 f _ hf ?_ ?_ ?_ ?_
      · calc ∑ a, (f a).1 ≤ ∑ a, (part m col a).1 := sum_le_sum fun a _ => (hle a).1
          _ = (lev m).1 := sum_part m col 0
      · calc ∑ a, (f a).2.1 ≤ ∑ a, (part m col a).2.1 := sum_le_sum fun a _ => (hle a).2.1
          _ = (lev m).2.1 := sum_part m col 1
      · calc ∑ a, (f a).2.2.1 ≤ ∑ a, (part m col a).2.2.1 := sum_le_sum fun a _ => (hle a).2.2.1
          _ = (lev m).2.2.1 := sum_part m col 2
      · calc ∑ a, (f a).2.2.2 ≤ ∑ a, (part m col a).2.2.2 := sum_le_sum fun a _ => (hle a).2.2.2
          _ = (lev m).2.2.2 := sum_part m col 3
    simp [stateOK, hfit] at hok
  obtain ⟨a, ha⟩ := hgood
  simp only [bad, Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at ha
  obtain ⟨h3, hnext⟩ := ha
  exact ⟨a,h3,hnext⟩

def pair (p q : ℕ) : V :=
  let num := fun v : ℕ => (if p = v then 1 else 0 : ℕ) + if q = v then 1 else 0
  (num 0,num 1,num 2,num 3)

theorem pair_part {w : Words} {i : Fin 10} {x y : Fin 8} {m : Score} {u v : ℕ}
    (h : Bond w i x y) (hx : m x = u) (hy : m y = v) :
    part m (fun j => w j i) (w x i) = pair u v := by
  have H (l : ℕ) : (univ.filter fun j => m j = l ∧ w j i = w x i).card =
      (if u = l then 1 else 0 : ℕ) + if v = l then 1 else 0 := by
    have E : (univ.filter fun j => m j = l ∧ w j i = w x i) =
        (cell w i (w x i)).filter fun j => m j = l := by
      ext j
      simp [cell,and_comm]
    rw [E,h.2,card_filter,sum_insert (by simp [h.1]),sum_singleton,hx,hy]
  simp only [part,pair,H]

theorem untouched {w : Words} {i : Fin 10} {x y u : Fin 8} {m : Score}
    (h : Bond w i x y) (hx : u ≠ x) (hy : u ≠ y) :
    add w i (w x i) m u = m u := by
  have hn : w x i ≠ w u i := by
    intro he
    have ha : u ∈ cell w i (w x i) := mem_filter.mpr ⟨mem_univ _,he.symm⟩
    rw [h.2] at ha
    simp [hx,hy] at ha
  simp [add,hn]

def rare (e : ℕ) : V := if e = 0 then (3,4,1,0) else (0,3,4,1)
def stage (e : ℕ) := 3 + 4 * e

theorem rareShape {m : Score} (hm : ∀ j, m j < 4) {e : ℕ} (he : e ≤ 1)
    (hr : lev m = rare e) :
    (∀ j, m j = e ∨ m j = e+1 ∨ m j = e+2) ∧
    (univ.filter fun j => m j = e).card = 3 ∧
    (univ.filter fun j => m j = e+2).card = 1 := by
  interval_cases e
  · simp only [lev,rare,ite_true,Prod.mk.injEq] at hr
    refine ⟨?_,hr.1,hr.2.2.1⟩
    intro j
    have h : m j ≠ 3 := by
      intro h
      have hj : j ∈ univ.filter (fun k => m k = 3) := by simp [h]
      rw [card_eq_zero.mp hr.2.2.2] at hj
      simp at hj
    have := hm j
    omega
  · simp only [lev,rare,one_ne_zero,ite_false,Prod.mk.injEq] at hr
    refine ⟨?_,hr.2.1,hr.2.2.2⟩
    intro j
    have h : m j ≠ 0 := by
      intro h
      have hj : j ∈ univ.filter (fun k => m k = 0) := by simp [h]
      rw [card_eq_zero.mp hr.1] at hj
      simp at hj
    have := hm j
    omega

theorem rareOne {e : ℕ} (he : e ≤ 1) :
    (pair e e).2.2.2 = 0 ∧
      inG matchTable 8 (stage e + 1) (QaryCoveringGame.next (rare e) (pair e e)) = true := by
  interval_cases e <;> decide +kernel

theorem rareTwo {e : ℕ} (he : e ≤ 1) :
    (pair e (e+1)).2.2.2 = 0 ∧
      inG matchTable 8 (stage e + 2) (QaryCoveringGame.next
        (QaryCoveringGame.next (rare e) (pair e (e+1))) (pair e (e+1))) = true := by
  interval_cases e <;> decide +kernel

end LeapsInBounds.Proofs.PairColumns.Matching
