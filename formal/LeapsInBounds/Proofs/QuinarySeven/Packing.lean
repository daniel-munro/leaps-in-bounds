module
public import LeapsInBounds.Proofs.QuinarySeven.Masks
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.QuinarySeven
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000


abbrev Quad := Fin 4 → Fin 5
def toQuad (x : ℕ) : Quad := fun j => ⟨digit x j, Nat.mod_lt _ (by decide)⟩
def fromQuad (w : Quad) : ℕ := w 0 + 5*(w 1 : ℕ) + 25*(w 2 : ℕ) + 125*(w 3 : ℕ)

theorem quad_bound (w : Quad) : fromQuad w < 625 := by
  unfold fromQuad
  omega

theorem decode_encode (w : Quad) : toQuad (fromQuad w) = w := by
  funext j
  apply Fin.ext
  fin_cases j <;> simp [toQuad,fromQuad,digit] <;> omega

theorem encode_decode {x : ℕ} (hx : x < 625) : fromQuad (toQuad x) = x := by
  simp [toQuad,fromQuad,digit]
  omega

theorem score_sum (x y : ℕ) : score x y =
    ∑ i : Fin 4, if toQuad x i = toQuad y i then 1 else 0 := by
  simp only [Fin.sum_univ_succ]
  simp [score,toQuad,add_assoc]

/-!
A radius-one ball cannot cover two inputs separated by three or more
positions. Greedily remove the radius-two ball around the first hole.
-/
def packed : ℕ → ℕ → Bool
  | 0, z => z == 0
  | k+1, z => z == 0 || packed k (exc z (twice (high z)))

def uncovered (A : List ℕ) := A.foldl (fun z u => exc z (twice u)) full

def CanFill (z : ℕ) (L : List ℕ) : Prop :=
  ∀ x : ℕ, z.testBit x = true → ∃ u ∈ L, 3 ≤ score x u

theorem findRow {z : ℕ} {P : List ℕ} (hz : z ≠ 0) (hc : CanFill z P) :
    ∃ v Q, P.Perm (v :: Q) ∧ 3 ≤ score (high z) v := by
  obtain ⟨v,hv,hs⟩ := hc (high z) (top_bit hz)
  exact ⟨v,P.erase v,List.perm_cons_erase hv,hs⟩

theorem packed_ok {k z : ℕ} {P : List ℕ} (lo : Low z) (hc : CanFill z P)
    (len : P.length = k) : packed k z = true := by
  induction k generalizing z P with
  | zero =>
    simp only [packed,beq_iff_eq]
    by_contra h
    obtain ⟨v,hv,_⟩ := hc _ (top_bit h)
    have := List.length_pos_of_mem hv
    omega
  | succ k ih =>
    simp only [packed,Bool.or_eq_true,beq_iff_eq]
    by_cases h : z = 0
    · exact Or.inl h
    obtain ⟨v,Q,hp,hs⟩ := findRow h hc
    have l := hp.length_eq
    rw [List.length_cons] at l
    refine Or.inr (ih (lo.exc _) (P := Q) ?_ (by omega))
    intro x hx
    rw [bit_exc, Bool.and_eq_true, Bool.not_eq_true',Bool.eq_false_iff] at hx
    obtain ⟨u,hu,ha⟩ := hc x hx.1
    rcases List.mem_cons.mp (hp.mem_iff.mp hu) with rfl|hm
    · have ht := score_triangle x u (high z)
      rw [score_comm (high z)] at hs
      exact False.elim (hx.2 ((bit_twice (lo _ hx.1) _).mpr (by omega)))
    · exact ⟨u,hm,ha⟩

theorem low_start (A : List ℕ) : Low (uncovered A) := by
  have gen (L : List ℕ) (z : ℕ) (h : Low z) :
      Low (L.foldl (fun y u => exc y (twice u)) z) := by
    induction L generalizing z with
    | nil => exact h
    | cons u T ih => exact ih _ (h.exc _)
  exact gen A full (fun _ h => full_bit.mp h)

theorem hole_small {A : List ℕ} {x : ℕ} (h : (uncovered A).testBit x = true)
    {a : ℕ} (ha : a ∈ A) : score x a < 2 := by
  have gen (L : List ℕ) (z : ℕ) (hx : x < 625)
      (hz : (L.foldl (fun y u => exc y (twice u)) z).testBit x = true) :
      z.testBit x = true ∧ ∀ v ∈ L, score x v < 2 := by
    induction L generalizing z with
    | nil => simp; exact hz
    | cons u T ih =>
      obtain ⟨hp,ht⟩ := ih _ hz
      rw [bit_exc,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff] at hp
      refine ⟨hp.1,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hm
      · exact lt_of_not_ge fun e => hp.2 ((bit_twice hx _).mpr e)
      · exact ht _ hm
  exact (gen _ _ (low_start _ _ h) h).2 a ha

end LeapsInBounds.Proofs.QuinarySeven
