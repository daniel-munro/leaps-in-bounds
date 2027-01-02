import LeapsInBounds.Proofs.ZLevel
import LeapsInBounds.Proofs.ZTrack

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

open Missing
namespace Thirteen
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}
variable {p : I → F} {R : F}
variable {φ : ℕ → I} {L J : List ℕ}

def digit (code n : ℕ) := ((code >>> (5 + 4*n)) % 16) % 13

def paint (code m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let v := paint code m n
    if m.testBit n then 2^(digit code n) ||| v else v

def move (code m : ℕ) := paint code m 13

theorem one_cell {z : ℕ} (l : z < 13) : cells (2^z) = {z} := by
  ext i
  simp only [cells,mark_iff,Nat.testBit_two_pow,decide_eq_true_eq,mem_singleton]
  exact ⟨fun h => h.2.symm,by rintro rfl;exact ⟨l,rfl⟩⟩

theorem paint_ok (code m n : ℕ) :
    cells (paint code m n) = (marks n m).image (digit code) := by
  induction n with
  | zero => simp [paint,cells,marks]
  | succ n ih =>
    rw [paint,marks_prev]
    split
    · have u : digit code n < 13 := Nat.mod_lt _ (by decide)
      rw [combine,one_cell u,ih,image_insert,singleton_union]
    · exact ih

theorem rename (φ : ℕ → I) (code n : ℕ) :
    board φ (move code n) = board (φ ∘ digit code) n := by
  unfold board move cells
  change (cells (paint code n 13)).image φ = _
  rw [paint_ok,image_image]

theorem Matches.relabel (h : Matches P φ) {code : ℕ} (chk : move code 8191 = 8191) :
    Matches P (φ ∘ digit code) := by
  unfold Matches at *
  have e := rename φ code 8191
  rw [chk,board,board,all_points] at e
  rw [← e,h]

/-- Remove each of the earlier holes, retaining multiplicity. -/
def extra : List ℕ → List ℕ → Option ℕ
  | [], [z] => some z
  | [], _ => none
  | x::xs, S => if x ∈ S then extra xs (S.erase x) else none

theorem extra_ok {z : ℕ} (h : extra L J = some z) : J.Perm (z::L) := by
  induction L generalizing J with
  | nil =>
    cases J with
    | nil => simp [extra] at h
    | cons a S =>
      cases S with
      | nil =>
        simp only [extra,Option.some.injEq] at h
        subst a
        rfl
      | cons => simp [extra] at h
  | cons a L ih =>
    rw [extra] at h
    split at h
    next e =>
      exact (List.perm_cons_erase e).trans
        (((ih h).cons a).trans (List.Perm.swap z a L))
    next => contradiction

def offers (L : List ℕ) (models : List (List ℕ)) (code : ℕ) : ℕ :=
  if move code 8191 = 8191 then
    match models[code%32]? with
    | none => 0
    | some S =>
      match extra L (S.map (move code)) with
      | none => 0
      | some z => 2^(16*z+15)
  else 0

def Realized (p : I → F) (C P : F) (models : List (List ℕ)) : Prop :=
  ∃ (φ : ℕ → I) (L : List ℕ), L ∈ models ∧ Matches P φ ∧ Tracks p C φ L

theorem offers_ok {z code : ℕ} {models : List (List ℕ)} (h : Matches P φ)
    (r : Tracks p C φ (z::L))
    (yes : (offers L models code).testBit (16*z+15) = true) :
    Realized p C P models := by
  unfold offers at yes
  split at yes
  next ok =>
    cases b : models[code%32]? with
    | none => simp [b] at yes
    | some S =>
      cases e : extra L (S.map (move code)) with
      | none => simp [b,e] at yes
      | some i =>
        simp only [b,e,Nat.testBit_two_pow,decide_eq_true_eq] at yes
        have : i = z := by omega
        subst i
        refine ⟨φ ∘ digit code,S,List.mem_of_getElem? b,h.relabel ok,?_⟩
        intro cost
        have eq := ((extra_ok e).map (fun u => cost (board φ u))).sum_eq
        rw [r,← eq,List.map_map]
        simp only [Function.comp_def,rename]
  next => simp at yes

end Thirteen

end LeapsInBounds.Proofs.EdgeNeighborhood
