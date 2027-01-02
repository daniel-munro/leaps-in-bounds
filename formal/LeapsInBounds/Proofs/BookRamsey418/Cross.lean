module

public import LeapsInBounds.Proofs.BookRamsey418.Grid

@[expose] public section

/-!
# Checking the possible edges between the two groups of leaves
-/

namespace LeapsInBounds.Proofs.BookRamsey418

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 43
variable {A : V → V → ℤ}


namespace Grid

open Bits

def base : Matrix := fun i j =>
  match slot i j with
  | .fixed => ones 16
  | .between k => var 16 k
  | _ => 0

theorem base_read {x : ℕ} (hx : x < 2^16) : read base x = graph x 0 := by
  funext i j
  have p := slots i j
  unfold read base graph
  cases v : slot i j <;> rw [v,location] at p
  · exact (read_ones _ _).trans (decide_eq_true hx)
  · simp
  · exact read_var p.1 hx
  · simp

theorem delete_extra {x y : ℕ} (h : Sparse (graph x y)) : Sparse (graph x 0) := by
  refine h.sub (graph_symm _ _) ?_
  intro i j
  unfold graph
  cases slot i j <;> simp

theorem turn_clean : ∀ (k : Fin 128) (i : Fin 16),
    ∃ j : Fin 16, slot (perm k (left i)) (perm k (right i)) = .between j.val := by
  decide +kernel

theorem same_cross (x y : ℕ) (k : Fin 128) :
    cross (turn (graph x 0) k) = cross (turn (graph x y) k) := by
  suffices ∀ n ≤ 16, word (fun i => turn (graph x 0) k (left i) (right i)) n =
      word (fun i => turn (graph x y) k (left i) (right i)) n from this 16 le_rfl
  intro n
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro hn
    obtain ⟨j,v⟩ := turn_clean k ⟨n,by omega⟩
    change slot (perm k (left n)) (perm k (right n)) = _ at v
    rw [word,word,ih (by omega)]
    simp only [turn,graph,v]

theorem zero_turn : ∀ i : I, perm 0 i = i := by decide +kernel

theorem start_ok {x y : ℕ} (h : First (graph x y)) (k : Fin 128) :
    cross (turn (graph x 0) k) ≤ cross (graph x 0) := by
  have a := same_cross x y 0
  have e (b : ℕ) : turn (graph x b) 0 = graph x b := by
    funext i j; simp only [turn,zero_turn]
  change cross (turn (graph x 0) 0) = cross (turn (graph x y) 0) at a
  rw [e,e] at a
  rw [same_cross x y k,a]
  exact h.1 k

def choices : List ℕ := [0,32768,32800,33280,33344,33345,33792,33824,33825,40960,41024,41025,41040,41088,41089,41104,41984,42000,42016,42017,42048,42049,42064,42066,42080,42112,42113,42128,42130,42240,42368,42369,42370,42372,42384,42388,42390]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem base_table : (earlier base ||| either (four base) ||| listed choices) = ones 16 := by
  decide +kernel

theorem base_mem {x y : ℕ} (hx : x < 2^16) (h : Sparse (graph x y)) (ord : First (graph x y)) :
    x ∈ choices := by
  have sp : Sparse (read base x) := by rw [base_read hx]; exact delete_extra h
  have e := earlier_off (M:=base) (s:=x) (by rw [base_read hx]; exact start_ok ord)
  have no : (either (four base)).testBit x = false := by
    apply Bool.eq_false_iff.mpr
    rw [ne_eq,either_iff]
    rintro ⟨i,b⟩
    exact Bool.false_ne_true ((four_off sp i).symm.trans b)
  have a := congrArg (fun v : ℕ => v.testBit x) base_table
  rw [Nat.testBit_or,Nat.testBit_or,read_ones,decide_eq_true hx,e,no] at a
  exact (listed_iff _ _).mp a

end Grid

end LeapsInBounds.Proofs.BookRamsey418
