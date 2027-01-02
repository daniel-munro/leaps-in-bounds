import LeapsInBounds.Proofs.ZJLattice

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
namespace Span
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}
variable {p : I → F} {R : F} {φ : ℕ → I} {L J : List ℕ}

def Tracks (p : I → F) (C : F) (φ : ℕ → I) (L : List ℕ) :=
  ∀ cost : F → ℕ, (∑ x ∈ C, cost (p x)) = (L.map (fun z => cost (board φ z))).sum

def light (p : I → F) (D : F) := D.filter fun x => (p x).card < 4

def quota (p : I → F) (D : F) (k : ℕ) := (D.filter fun x => (p x).card = k).card

def narrow (L : List ℕ) := L.all fun z => decide (z < 4096)

def spanCost (L : List ℕ) (a : ℕ) := (L.map fun z => weight (z &&& a)).sum

def covered (L : List ℕ) (a : ℕ) :=
  (L.map fun z => if z &&& a = z then 1 else 0).sum

theorem Tracks.length (r : Tracks p C φ L) : C.card = L.length := by
  simpa using r (fun _ => 1)

theorem Tracks.add (r : Tracks p C φ L) (hx : x ∉ C) {z : ℕ}
    (e : p x = board φ z) : Tracks p (insert x C) φ (z::L) := by
  intro f
  rw [sum_insert hx,e,r f,List.map_cons,List.sum_cons]

theorem Tracks.span (r : Tracks p C φ L) (h : Matches P φ) (w : P.card = 12) (a : ℕ) :
    load p C (board φ a) = spanCost L a := by
  rw [load,r (fun y => (y ∩ board φ a).card),spanCost]
  simp only [← board_meet h w,board_size h w]

theorem Tracks.in_count (r : Tracks p C φ L) (h : Matches P φ) (w : P.card = 12)
    (sz : narrow L = true) (a : ℕ) : (inside p C (board φ a)).card = covered L a := by
  rw [inside,card_filter,r (fun y => if y ⊆ board φ a then 1 else 0),covered]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  have lim := of_decide_eq_true (List.all_eq_true.mp sz z hz)
  simp only [board_sub h w lim a]

theorem count_twice (sub : C ⊆ D) (A : F) :
    (inside p C A).card ≤ (inside p D A).card := by
  apply card_le_card
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨sub a,b⟩

theorem zone_bit {z : ℕ} (hz : z < 4096) (a : ℕ) :
    (32768 * zone 12 a).testBit (16*z+15) = true → z &&& a = z := by
  rw [zone_test,plane_times]
  intro t
  have e := (table_high (n:=4096) (f:=fun i => 32768*(if i &&& a = i then 1 else 0))
    (by intros;split <;> decide) hz).mp t
  split at e <;> omega

theorem level_bit {z k : ℕ} (hz : z < 4096) (hit : weight z = k) :
    (32768 * level 12 k).testBit (16*z+15) = true := by
  rw [level_eq,plane_times]
  apply (table_high _ hz).mpr
  · unfold weight at hit
    simp [lane,hit]
  · intros
    unfold lane
    split <;> decide

theorem inc_new (d : C ⊆ D) (hx : x ∈ D) (out : x ∉ C) (sub : p x ⊆ A) :
    (inside p C A).card + 1 ≤ (inside p D A).card := by
  have f : x ∉ inside p C A := fun h => out (mem_filter.mp h).1
  rw [←card_insert_of_notMem f]
  apply card_le_card
  apply insert_subset (mem_filter.mpr ⟨hx,sub⟩)
  intro i hi
  obtain ⟨a,b⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨d a,b⟩

def collectBits (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | a::L => f a ||| collectBits f L

theorem one_bit {z : ℕ} {f : ℕ → ℕ} (h : (collectBits f L).testBit z = true) :
    ∃ a, (f a).testBit z = true := by
  induction L with
  | nil => simp [collectBits] at h
  | cons a t ih =>
    rw [collectBits,Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim (fun e => ⟨a,e⟩) ih

def digit (code n : ℕ) := ((code >>> (5 + 4*n)) % 16) % 12

def paint (code m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let v := paint code m n
    if m.testBit n then 2^(digit code n) ||| v else v

def move (code m : ℕ) := paint code m 12

theorem one_cell {z : ℕ} (l : z < 12) : cells (2^z) = {z} := by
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
    · have u : digit code n < 12 := Nat.mod_lt _ (by decide)
      rw [combine,one_cell u,ih,image_insert,singleton_union]
    · exact ih

theorem rename (φ : ℕ → I) (code n : ℕ) :
    board φ (move code n) = board (φ ∘ digit code) n := by
  unfold board move cells
  change (cells (paint code n 12)).image φ = _
  rw [paint_ok,image_image]

theorem Matches.relabel (h : Matches P φ) {code : ℕ} (chk : move code 4095 = 4095) :
    Matches P (φ ∘ digit code) := by
  unfold Matches at *
  have e := rename φ code 4095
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
  if move code 4095 = 4095 then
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

end Span
end LeapsInBounds.Proofs.EdgeNeighborhood
