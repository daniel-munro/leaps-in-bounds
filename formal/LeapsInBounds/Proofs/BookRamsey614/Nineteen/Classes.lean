module

public import LeapsInBounds.Proofs.BookRamsey614.Nineteen.Square

@[expose] public section

/-!
# Grouping vertices by degree loss
-/

namespace LeapsInBounds.Proofs.BookRamsey614.Nineteen

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {N : ℕ} {s : ℤ}
variable {A : Fin N → Fin N → ℤ}

def H (A : Fin N → Fin N → ℤ) (o : Fin N) := (redNeighbors A o).filter fun x => gap A o x = 0
@[simp] theorem mem_H {o x : Fin N} : x ∈ H A o ↔ A o x = 1 ∧ gap A o x = 0 := by simp [H]
theorem near_H {o x : Fin N} (hx : x ∈ H A o) : near A o x := by
  rw [mem_H] at hx
  exact ⟨hx.1,by omega⟩

def L (A : Fin N → Fin N → ℤ) (o : Fin N) := (redNeighbors A o).filter fun x => gap A o x = 1
@[simp] theorem mem_L {o x : Fin N} : x ∈ L A o ↔ A o x = 1 ∧ gap A o x = 1 := by simp [L]
theorem near_L {o x : Fin N} (hx : x ∈ L A o) : near A o x := by
  rw [mem_L] at hx
  exact ⟨hx.1,by omega⟩

def M (A : Fin N → Fin N → ℤ) (o : Fin N) := (redNeighbors A o).filter fun x => 2 ≤ gap A o x ∧ gap A o x ≤ 3
@[simp] theorem mem_M {o x : Fin N} : x ∈ M A o ↔ A o x = 1 ∧ 2 ≤ gap A o x ∧ gap A o x ≤ 3 := by simp [M]
theorem near_M {o x : Fin N} (hx : x ∈ M A o) : near A o x := by
  rw [mem_M] at hx
  exact ⟨hx.1,by omega⟩

def Q (A : Fin N → Fin N → ℤ) (o : Fin N) := (redNeighbors A o).filter fun x => gap A o x = 4
@[simp] theorem mem_Q {o x : Fin N} : x ∈ Q A o ↔ A o x = 1 ∧ gap A o x = 4 := by simp [Q]
theorem near_Q {o x : Fin N} (hx : x ∈ Q A o) : near A o x := by
  rw [mem_Q] at hx
  exact ⟨hx.1,by omega⟩

def F (A : Fin N → Fin N → ℤ) (o : Fin N) := H A o ∪ L A o
def G (A : Fin N → Fin N → ℤ) (o : Fin N) := L A o ∪ M A o
def X (A : Fin N → Fin N → ℤ) (o : Fin N) := redNeighbors A o \ (F A o ∪ M A o ∪ Q A o)

theorem fg {o x : Fin N} (hx : x ∈ G A o) : near A o x ∧ 1 ≤ gap A o x ∧ gap A o x ≤ 3 := by
  rcases mem_union.mp hx with h|h
  · have := (mem_L.mp h).2
    exact ⟨near_L h,by omega⟩
  · have := (mem_M.mp h).2
    exact ⟨near_M h,by omega⟩

theorem ctrF {o x : Fin N} (hx : x ∈ F A o) : near A o x ∧ gap A o x ≤ 1 := by
  rcases mem_union.mp hx with h|h
  · exact ⟨near_H h,by rw [(mem_H.mp h).2]; decide⟩
  · exact ⟨near_L h,(mem_L.mp h).2.le⟩

theorem ctrH {o x : Fin N} (hx : x ∈ H A o) : near A o x ∧ gap A o x ≤ 0 :=
  ⟨near_H hx,(mem_H.mp hx).2.le⟩

theorem part (A : Fin N → Fin N → ℤ) (o : Fin N) :
    Disjoint (H A o) (L A o) ∧ Disjoint (L A o) (M A o) ∧
    Disjoint (F A o) (M A o) ∧ Disjoint (F A o ∪ M A o) (Q A o) := by
  simp only [disjoint_left,F,mem_union,mem_H,mem_L,mem_M,mem_Q]
  repeat' constructor
  all_goals intro i hi hj; omega

theorem split (o : Fin N) (f : Fin N → ℤ) :
    (∑ x ∈ redNeighbors A o, f x) =
      (∑ x ∈ H A o, f x) + (∑ x ∈ L A o, f x) + (∑ x ∈ M A o, f x) +
      (∑ x ∈ Q A o, f x) + ∑ x ∈ X A o, f x := by
  have sub : F A o ∪ M A o ∪ Q A o ⊆ redNeighbors A o := by
    intro x hx
    simp only [F,mem_union,mem_H,mem_L,mem_M,mem_Q,mem_redNeighbors] at *
    tauto
  obtain ⟨r,_,t,u⟩ := part A o
  rw [← sum_union r]
  change _ = ((∑ x ∈ F A o, f x) + _) + _ + _
  rw [← sum_union t,← sum_union u,add_comm,X,sum_sdiff sub]

theorem ct_union (S T : Finset (Fin N)) (p : Disjoint S T) (i j : Fin N) :
    ct A (S ∪ T) i j = ct A S i j + ct A T i j := by
  have d : Disjoint (J A S i j) (J A T i j) :=
    p.mono (filter_subset _ _) (filter_subset _ _)
  unfold ct
  rw [show J A (S ∪ T) i j = J A S i j ∪ J A T i j from filter_union _ _ _,
    card_union_of_disjoint d,Nat.cast_add]

theorem ct_nn (S : Finset (Fin N)) (i j : Fin N) : 0 ≤ ct A S i j := by unfold ct; omega

variable (h : Avoiding 5 s A) {o : Fin N} (hk : top s A o)
include h hk

theorem plain {a c : Fin N} (ha : near A o a) (hc : near A o c) (ne : a ≠ c)
    (S : Finset (Fin N)) (p : ℤ) (hs : ∀ x ∈ S, near A o x ∧ gap A o x ≤ p)
    (small : gap A o a + gap A o c + 2*p ≤ 8) :
    ct A S a c + A a c ≤ max 1 (gap A o a + gap A o c + 2*p - 4) := by
  by_cases e : (J A S a c).Nonempty
  · obtain ⟨x,hx⟩ := e
    have b := (hs x (mem_J.mp hx).1).2
    obtain ⟨r,t⟩ := fixed h hk ha hc ne hs small hx
    omega
  have z : ct A S a c = 0 := by simp [ct,not_nonempty_iff_eq_empty.mp e]
  rcases h.binary a c with v|v <;> omega

theorem mixed {a c : Fin N} (ha : near A o a) (hc : near A o c) (ne : a ≠ c)
    (S T : Finset (Fin N)) (p : ℤ) (hs : ∀ x ∈ S ∪ T, near A o x ∧ gap A o x ≤ p)
    (hd : Disjoint S T) (small : gap A o a + gap A o c + 2*p ≤ 6)
    (tight : ∀ x ∈ S, gap A o a + gap A o c + gap A o x + p ≤ 5) :
    2*ct A S a c + ct A T a c + 2*A a c ≤ 2 := by
  have ub := plain h hk ha hc ne _ _ hs (by omega)
  rw [ct_union _ _ hd] at ub
  have nn := ct_nn (A:=A) T a c
  by_cases e : (J A S a c).Nonempty
  · obtain ⟨x,hx⟩ := e
    obtain ⟨sx,ax,cx⟩ := mem_J.mp hx
    have hu : x ∈ J A (S ∪ T) a c := mem_J.mpr ⟨mem_union_left _ sx,ax,cx⟩
    have t := fixed h hk ha hc ne hs (by omega) hu
    rw [ct_union _ _ hd] at t
    have := tight x sx
    omega
  have z : ct A S a c = 0 := by simp [ct,not_nonempty_iff_eq_empty.mp e]
  by_cases ee : (J A T a c).Nonempty
  · obtain ⟨x,hx⟩ := ee
    obtain ⟨sx,ax,cx⟩ := mem_J.mp hx
    have hu : x ∈ J A (S ∪ T) a c := mem_J.mpr ⟨mem_union_right _ sx,ax,cx⟩
    have := (fixed h hk ha hc ne hs (by omega) hu).1
    omega
  have z' : ct A T a c = 0 := by simp [ct,not_nonempty_iff_eq_empty.mp ee]
  rcases h.binary a c with v|v <;> omega

end LeapsInBounds.Proofs.BookRamsey614.Nineteen
