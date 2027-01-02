module
public import LeapsInBounds.Proofs.FourTen.Pigeon
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 3500000

/-!
Intersect the masks for possible class labels on the active rows. If
two rows fail the seven-row repair test, their class labels must differ.
The remaining rows can be ordered arbitrarily during pair tests.
-/

def together (i j : ℕ) :=
  (paint i 0 &&& paint j 0) ||| (paint i 1 &&& paint j 1) ||| (paint i 2 &&& paint j 2)

def partners (P : List ℕ) (u i : ℕ) : List ℕ → List ℕ → ℕ → ℕ → ℕ
  | _, [], _, m => m
  | L, v::t, j, m =>
    if m == 0 then 0 else
    partners P u i (v::L) t (j+1)
      (if plenty u v (L ++ t) P && possible u v (L ++ t) P then m else exc m (together i j))

def pairs (P : List ℕ) : List ℕ → List ℕ → ℕ → ℕ → ℕ
  | _, [], _, m => m
  | L, u::t, i, m =>
    if m == 0 then 0 else
    pairs P (u::L) t (i+1) (partners P u i L t (i+1) m)

def failed (A P : List ℕ) := pairs P [] A 0 (colorings A.length) == 0

theorem bit_together {i j n : ℕ} (hi : i < 7) (hj : j < 7) (hn : n < 2187)
    (h : (together i j).testBit n = true) : trit n i = trit n j := by
  simp only [together,Nat.testBit_and,Nat.testBit_or,Bool.or_eq_true,Bool.and_eq_true,
    paint_spec hn hi (show 0 < 3 by decide),paint_spec hn hj (show 0 < 3 by decide),
    paint_spec hn hi (show 1 < 3 by decide),paint_spec hn hj (show 1 < 3 by decide),
    paint_spec hn hi (show 2 < 3 by decide),paint_spec hn hj (show 2 < 3 by decide)] at h
  grind

def Live (I : List (Fin 9)) (w c : Fin 9 → ℕ) (P : List ℕ) :=
  ∀ r s R, I.Perm (r::s::R) → c r = c s → Repair (w r) (w s) (R.map w) P

def Agrees (n : ℕ) (c : Fin 9 → ℕ) (j : ℕ) (U : List (Fin 9)) :=
  j + U.length ≤ 7 ∧ ∀ k, ∀ hk : k < U.length, trit n (j+k) = c U[k]

theorem agrees_cons {n : ℕ} {c : Fin 9 → ℕ} {j : ℕ} {T : List (Fin 9)} {r : Fin 9}
    (h : Agrees n c j (r::T)) :
    j < 7 ∧ trit n j = c r ∧ Agrees n c (j+1) T := by
  have b := h.1
  rw [List.length_cons] at b
  refine ⟨by omega,h.2 0 (by simp),by omega,?_⟩
  intro k hk
  rw [show j+1+k = j+(k+1) by omega]
  exact h.2 (k+1) (by simpa using hk)

private theorem partners_ok {P : List ℕ} {w c : Fin 9 → ℕ} {L U I : List (Fin 9)}
    {n i j m : ℕ} {r : Fin 9} (hn : n < 2187) (live : Live I w c P)
    (hi : i < 7) (hr : trit n i = c r) (eq : I.Perm (r::(L ++ U)))
    (h : Agrees n c j U) (hm : m.testBit n = true) :
    (partners P (w r) i (L.map w) (U.map w) j m).testBit n = true := by
  induction U generalizing j L m with
  | nil => exact hm
  | cons s U ih =>
    obtain ⟨hj,hs,ht⟩ := agrees_cons h
    have both : I.Perm (r::s::(L ++ U)) :=
      eq.trans (List.Perm.cons r List.perm_middle)
    have nn : m ≠ 0 := fun e => by simp [e] at hm
    simp only [List.map_cons,partners,beq_iff_eq,nn,↓reduceIte]
    apply ih (L := s::L) both ht
    split
    · exact hm
    · rename_i bad
      simp only [bit_exc,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
      refine ⟨hm,fun bt => bad ?_⟩
      have e := bit_together hi hj hn bt
      have ok := live _ _ _ both (hr.symm.trans (e.trans hs))
      rw [List.map_append] at ok
      exact Bool.and_eq_true_iff.mpr ⟨plenty_ok ok,possible_ok ok⟩

private theorem pairs_ok {P : List ℕ} {w c : Fin 9 → ℕ} {L U I : List (Fin 9)}
    {n i m : ℕ} (hn : n < 2187) (live : Live I w c P)
    (eq : I.Perm (L ++ U)) (h : Agrees n c i U) (hm : m.testBit n = true) :
    (pairs P (L.map w) (U.map w) i m).testBit n = true := by
  induction U generalizing i L m with
  | nil => exact hm
  | cons r U ih =>
    obtain ⟨hi,hr,ht⟩ := agrees_cons h
    have both : I.Perm (r::(L ++ U)) := eq.trans List.perm_middle
    have nn : m ≠ 0 := fun e => by simp [e] at hm
    simp only [List.map_cons,pairs,beq_iff_eq,nn,↓reduceIte]
    exact ih (L := r::L) both ht (partners_ok hn live hi hr both ht hm)

/-- Every true cover satisfies the repair test in every ordering of the active rows. -/
theorem failed_false {P : List ℕ} {I : List (Fin 9)} {w c : Fin 9 → ℕ}
    (len : I.length = 5 ∨ I.length = 6) (bound : ∀ i ∈ I, c i < 3)
    (classes : I.length = 6 → smallClasses (I.map c)) (live : Live I w c P) :
    failed (I.map w) P = false := by
  let l := I.map c
  have hl : l.length = I.length := List.length_map _
  have h : ∀ x ∈ l, x < 3 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact bound _ hi
  have low : joinColor l < 2187 := by
    have t := joinColor_lt l h
    rw [hl] at t
    rcases len with e|e <;> rw [e] at t <;> omega
  have good : Agrees (joinColor l) c 0 I := by
    refine ⟨by omega,?_⟩
    intro j hj
    rw [zero_add,trit_join l h j (by omega)]
    exact List.getElem_map _
  have a := pairs_ok (L := []) low live (List.Perm.refl I) good
    (colorings_spec l h (by omega) (fun e => classes (by omega)))
  rw [hl] at a
  simp only [failed,List.length_map,beq_eq_false_iff_ne]
  intro e
  simp [e] at a

end LeapsInBounds.Proofs.FourTen
