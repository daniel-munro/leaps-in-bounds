module
public import LeapsInBounds.Proofs.C1794.Axes
public import LeapsInBounds.Proofs.C1794.Biclique
public import LeapsInBounds.Proofs.C1794.Diagonal

/-! In the four-overlap case one complementary pair of supports is
absent outside the distinguished row. The other two complementary
pairs give the two balanced complete bipartite graphs. -/
@[expose] public section
namespace C1794.Five
open Finset
variable {C : Common} {X Y : PrivateRows} {i j : Ordinary} {r a b c d : R}

def oppositePair (C : Common) (r a b c d : R) := bucket C r a b ∪ bucket C r c d

namespace Slice
variable (s : Slice C X r)
include s

theorem absent (h : Pattern C X Y) :
    ∃ a b c d, Axes r a b c d ∧ bucket C r a b = ∅ ∧ bucket C r c d = ∅ := by
  obtain ⟨i,oi⟩ := card_pos.mp (show 0 < (outside X).card by rw [s.out]; decide)
  have no : i ∉ once C := fun z => disjoint_left.mp (once_away h) z oi
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp (s.two i no)
  have ia : a ∈ (support C i).erase r := by rw [eq]; simp
  have ib : b ∈ (support C i).erase r := by rw [eq]; simp
  obtain ⟨c,d,m⟩ := extend_axes (mem_erase.mp ia).1 (mem_erase.mp ib).1 ab
  have mem : i ∈ C a ∩ C b := mem_inter.mpr ⟨supp_iff.mp (mem_erase.mp ia).2,
    supp_iff.mp (mem_erase.mp ib).2⟩
  have off : bucket C r c d = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    have bad := s.opposite m.swap hj mem
    have e : miss C i = ∅ := (mem_filter.mp (out_iso h.left oi)).2
    have t := symm_miss bad
    rw [e] at t
    exact notMem_empty _ t
  have e := s.bucket_balance h m
  rw [off,card_empty] at e
  exact ⟨a,b,c,d,m,card_eq_zero.mp e,off⟩

theorem comp (h : Pattern C X Y) (m : Axes r a b c d) :
    Component C (oppositePair C r a b c d) := by
  refine ⟨_,_,rfl,?_,s.bucket_balance h m,fun _ x _ y => s.opposite m x (mem_inter.mp y).1⟩
  apply disjoint_left.mpr
  intro i p q
  have bad := s.opposite m p (mem_inter.mp q).1
  obtain ⟨t,ht⟩ := h.seen i
  exact disjoint_left.mp (mem_filter.mp bad).2 ht ht

theorem hits (m : Axes r a b c d) (off : bucket C r c d = ∅) (w : i ∈ univ \ C r) :
    i ∈ C a ∨ i ∈ C b := by
  by_contra! no
  have e := m.fill (s.w_two w) (mt supp_iff.mp (mem_sdiff.mp w).2)
    (mt supp_iff.mp no.1) (mt supp_iff.mp no.2)
  have mem : i ∈ bucket C r c d := mem_inter.mpr
    ⟨mem_inter.mpr ⟨supp_iff.mp (by rw [e]; simp),supp_iff.mp (by rw [e]; simp)⟩,w⟩
  rw [off] at mem
  exact notMem_empty _ mem

theorem impossible (h : Pattern C X Y) : False := by
  obtain ⟨a,b,c,d,m,left,right⟩ := s.absent h
  let P := oppositePair C r a c b d
  let Q := oppositePair C r a d b c
  have rest : univ \ C r = P ∪ Q := by
    ext i
    constructor
    · intro w
      have first := s.hits m right w
      have second := s.hits m.swap left w
      simp only [P,Q,oppositePair,bucket,mem_union,mem_inter,w,and_true]
      rcases first with x|x <;> rcases second with y|y <;> tauto
    · simp only [P,Q,oppositePair,bucket,mem_union,mem_inter]
      tauto
  have off : Disjoint (P ∪ Q) (once C) := by
    rw [← rest]
    exact disjoint_left.mpr fun _ x y => (mem_sdiff.mp x).2 (s.single_in y)
  have big : 8 ≤ (P ∪ Q).card := by rw [← rest,w_size h]
  exact two_components h (s.comp h m.second) (s.comp h m.third) s.singles off big

end Slice

theorem no_four (h : Pattern C X Y) (n : (shared X).card = 4) : False := by
  obtain ⟨r,s⟩ := slice_of_four h n
  exact s.impossible h

theorem no_pattern (h : Pattern C X Y) : False := by
  rcases must_share_four h with a|b
  · exact no_four h a
  have rev : Pattern C Y X :=
    ⟨h.size,h.overlap,h.seen,h.right,h.left,fun r t => by rw [inter_comm]; exact h.across t r⟩
  exact no_four rev b

end C1794.Five
