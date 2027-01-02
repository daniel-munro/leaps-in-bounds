module
public import LeapsInBounds.Proofs.FourTen.Edges
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-! A residual instance must pass both tests, independently of the order in
which the three or four small balls are tried. Large checks are partitioned
by the last center visited. The proof recombines all residue classes. -/
def Candidate (A : List ℕ) : Prop :=
  ∃ P : List ℕ, P.length = 9-A.length ∧ (∀ v ∈ P, v < 256) ∧
    CanFill (uncovered A) P ∧
    (∀ Q, Q.Perm P → A.length = 4 ∨ failed A.reverse Q = false)

def lastCheck (A : List ℕ) (d k : ℕ) :=
  solve (fun P => P.headD 0 % d != k || failed A.reverse P)
    (9-A.length) (uncovered A) []

inductive Batch (p : ℕ → Bool) : ℕ → Prop where
  | zero : Batch p 0
  | cons {n : ℕ} (head : p n = true) (tail : Batch p n) : Batch p (n+1)

theorem Batch.holds {p : ℕ → Bool} {n : ℕ} (h : Batch p n) (i : ℕ) (hi : i < n) :
    p i = true := by
  induction h with
  | zero => omega
  | @cons n hn _ ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
    · exact hn
    · exact ih hl

/-- Failure of the compatibility test is independent of the residue being checked.
Use one and the same ordering of the passive rows for all pieces. -/
theorem solve_same {k z : ℕ} {P T : List ℕ}
    (lo : Low z) (bound : ∀ v ∈ P, v < 256) (hc : CanFill z P) (len : P.length = k) :
    ∃ U, U.Perm (P ++ T) ∧ ∀ done, solve done k z T = true → done U = true := by
  induction k generalizing z P T with
  | zero =>
    have he : P = [] := List.length_eq_zero_iff.mp len
    have hz : z = 0 := by
      by_contra hn
      obtain ⟨v,hv,_⟩ := hc _ (top_bit hn)
      simp [he] at hv
    exact ⟨T,by simp [he],fun _ run => by simpa [solve,hz] using run⟩
  | succ k ih =>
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
    obtain ⟨U,hU,e⟩ := ih (T := v::T) (lo.exc _) bq cq (by omega)
    refine ⟨U,hU.trans ?_,?_⟩
    · exact (List.perm_middle (a := v) (l₁ := Q) (l₂ := T)).trans (hp.append_right T).symm
    · intro done run
      rw [solve,packed_ok lo hc len] at run
      simp only [Bool.not_true,Bool.false_or] at run
      exact e done (forallBits_ok run hm)

theorem last_reject {A : List ℕ} {d : ℕ} (hd : 0 < d) (hn : A.length ≠ 4)
    (checked : Batch (lastCheck A d) d) : ¬Candidate A := by
  rintro ⟨P,len,bound,hc,live⟩
  obtain ⟨U,hu,e⟩ := solve_same (T := []) (uncovered_low A) bound hc len
  have t := checked.holds _ (Nat.mod_lt (U.headD 0) hd)
  have ok := (live U (by simpa using hu)).resolve_left hn
  unfold lastCheck at t
  specialize e _ t
  simp [ok] at e

end LeapsInBounds.Proofs.FourTen
