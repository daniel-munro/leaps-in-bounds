import LeapsInBounds.Proofs.ZMask

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

open Missing
namespace Thirteen
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}
variable {p : I → F} {R : F}
variable {φ : ℕ → I} {L J : List ℕ}

def Tracks (p : I → F) (C : F) (φ : ℕ → I) (L : List ℕ) :=
  ∀ cost : F → ℕ, (∑ x ∈ C, cost (p x)) = (L.map (fun z => cost (board φ z))).sum

def light (p : I → F) (D : F) := D.filter fun x => (p x).card < 4

def quota (p : I → F) (D : F) (k : ℕ) := (D.filter fun x => (p x).card = k).card

def narrow (L : List ℕ) := L.all fun z => decide (z < 8192)

def spanCost (L : List ℕ) (a : ℕ) := (L.map fun z => weight (z &&& a)).sum

def covered (L : List ℕ) (a : ℕ) :=
  (L.map fun z => if z &&& a = z then 1 else 0).sum

theorem Tracks.length (r : Tracks p C φ L) : C.card = L.length := by
  simpa using r (fun _ => 1)

theorem Tracks.add (r : Tracks p C φ L) (hx : x ∉ C) {z : ℕ}
    (e : p x = board φ z) : Tracks p (insert x C) φ (z::L) := by
  intro f
  rw [sum_insert hx,e,r f,List.map_cons,List.sum_cons]

theorem Tracks.span (r : Tracks p C φ L) (h : Matches P φ) (w : P.card = 13) (a : ℕ) :
    load p C (board φ a) = spanCost L a := by
  rw [load,r (fun y => (y ∩ board φ a).card),spanCost]
  simp only [← board_meet h w,board_size h w]

theorem Tracks.in_count (r : Tracks p C φ L) (h : Matches P φ) (w : P.card = 13)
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

theorem plus_load (p : I → F) (D A : F) :
    (∑ x ∈ D, (A.card - (p x ∩ A).card)) + load p D A = D.card * A.card := by
  rw [load,← sum_add_distrib]
  exact sum_const_nat fun x _ => Nat.sub_add_cancel (card_le_card inter_subset_right)

theorem panel_min (g : Panel p D P) (a : A ⊆ P) (h : A.card = 1) :
    (if load p (light p D) A = 0 then 6 else 2) ≤ load p D A := by
  obtain ⟨j,rfl⟩ := card_eq_one.mp h
  have jP := a (mem_singleton_self _)
  rw [load_as p D,sum_singleton]
  split
  next f =>
    apply le_of_eq
    symm
    apply g.weak j jP
    intro x hx jx
    by_contra! e
    have u : x ∈ light p D := mem_filter.mpr ⟨hx,e⟩
    have v := single_le_sum (s:=light p D) (f:=fun y => (p y ∩ {j}).card)
      (fun _ _ => Nat.zero_le _) u
    have v1 : 0 < (p x ∩ {j}).card := card_pos.mpr ⟨j,mem_inter.mpr ⟨jx,mem_singleton_self _⟩⟩
    exact (Nat.not_lt_zero _) (lt_of_lt_of_le v1 (v.trans_eq f))
  next => exact (g.freq j jP).1

end Thirteen

end LeapsInBounds.Proofs.EdgeNeighborhood
