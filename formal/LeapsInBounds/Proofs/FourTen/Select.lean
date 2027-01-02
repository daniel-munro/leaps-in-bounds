module
public import LeapsInBounds.Proofs.FourTen.Tables
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem bit_fast2 {x : ℕ} (hx : x < 256) (v : ℕ) :
    (fast2 v).testBit x = true ↔ 2 ≤ score x v := by rw [fast2_eq]; exact bit_twice hx v
theorem bit_fast3 {x : ℕ} (hx : x < 256) (v : ℕ) :
    (fast3 v).testBit x = true ↔ 3 ≤ score x v := by rw [fast3_eq]; exact bit_thrice hx v

/-!
Pick the last uncovered point. Its possible radius-one centers are the
point itself and its twelve neighbors. We may put any of them next, since
the order of the passive rows is immaterial. Before branching, a greedy
packing test finds sets of points separated by at least three.
-/
def packed : ℕ → ℕ → Bool
  | 0, z => z == 0
  | k+1, z => z == 0 || packed k (exc z (fast2 (high z)))

def solve (done : List ℕ → Bool) : ℕ → ℕ → List ℕ → Bool
  | 0, z, T => z != 0 || done T
  | k+1, z, T =>
    !packed (k+1) z || forallBits
      (fun v => solve done k (exc z (fast3 v)) (v::T))
      256 (if z == 0 then full else fast3 (high z))

def uncovered (A : List ℕ) := A.foldl (fun z u => exc z (fast2 u)) full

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
      exact False.elim (hx.2 ((bit_fast2 (lo _ hx.1) _).mpr (by omega)))
    · exact ⟨u,hm,ha⟩

theorem solve_ok {k z : ℕ} {P T : List ℕ} {done : List ℕ → Bool}
    (lo : Low z) (bound : ∀ v ∈ P, v < 256) (hc : CanFill z P) (len : P.length = k)
    (run : solve done k z T = true) :
    ∃ U, U.Perm (P ++ T) ∧ done U = true := by
  induction k generalizing z P T with
  | zero =>
    have he : P = [] := List.length_eq_zero_iff.mp len
    have hz : z = 0 := by
      by_contra hn
      obtain ⟨v,hv,_⟩ := hc _ (top_bit hn)
      simp [he] at hv
    exact ⟨T,by simp [he],by simpa [solve,hz] using run⟩
  | succ k ih =>
    rw [solve,packed_ok lo hc len] at run
    simp only [Bool.not_true,Bool.false_or] at run
    have next : ∃ v Q, P.Perm (v :: Q) ∧
        (if z == 0 then full else fast3 (high z)).testBit v = true := by
      by_cases h : z = 0
      · cases P with
        | nil => simp at len
        | cons v Q =>
          exact ⟨v,Q,List.Perm.refl _,by simpa [h,full_bit] using bound v (by simp)⟩
      obtain ⟨v,Q,hp,hs⟩ := findRow h hc
      have hv := bound v (hp.mem_iff.mpr (by simp))
      exact ⟨v,Q,hp,by simpa [h,bit_fast3 hv,score_comm v] using hs⟩
    obtain ⟨v,Q,hp,hm⟩ := next
    have l := hp.length_eq
    rw [List.length_cons] at l
    have bq : ∀ u ∈ Q, u < 256 := fun u hu =>
      bound u (hp.mem_iff.mpr (List.mem_cons_of_mem _ hu))
    have cq : CanFill (exc z (fast3 v)) Q := by
      intro x hx
      rw [bit_exc,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff] at hx
      obtain ⟨u,hu,ha⟩ := hc x hx.1
      rcases List.mem_cons.mp (hp.mem_iff.mp hu) with rfl|hu'
      · exact False.elim (hx.2 ((bit_fast3 (lo _ hx.1) _).mpr ha))
      · exact ⟨u,hu',ha⟩
    obtain ⟨U,hU,e⟩ := ih (lo.exc _) bq cq (by omega) (forallBits_ok run hm)
    refine ⟨U,hU.trans ?_,e⟩
    exact (List.perm_middle (a := v) (l₁ := Q) (l₂ := T)).trans (hp.append_right T).symm

theorem uncovered_ok (A : List ℕ) {x : ℕ} (hx : x < 256) :
    (uncovered A).testBit x = true ↔ ∀ u ∈ A, score x u < 2 := by
  induction A using List.reverseRecOn with
  | nil => simp [uncovered,full_bit,hx]
  | append_singleton A u ih =>
    have eq : uncovered (A ++ [u]) = exc (uncovered A) (fast2 u) := by
      simp [uncovered,List.foldl_append]
    simp [eq,ih,Bool.eq_false_iff,bit_fast2 hx]
    grind

theorem uncovered_low (A : List ℕ) : Low (uncovered A) := by
  induction A using List.reverseRecOn with
  | nil => exact fun _ h => full_bit.mp h
  | append_singleton A u ih =>
    simp only [uncovered,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact ih.exc _

end LeapsInBounds.Proofs.FourTen
