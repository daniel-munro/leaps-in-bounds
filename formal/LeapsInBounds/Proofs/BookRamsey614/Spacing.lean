module

public import LeapsInBounds.Proofs.BookRamsey614.Rectangles

@[expose] public section

/-!
# The unused pages and their positions
-/

namespace LeapsInBounds.Proofs.BookRamsey614

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o x y u v w : V}

def points (x y u v : V) : Finset V := {x,y,u,v}
def massOn (A : Graph) (s : Finset V) := ∑ x ∈ s, loss A x
def joins (A : Graph) (o x : V) := N A o ∩ N A x

variable (h : Root A o)
include h

theorem Root.def_nonneg (x : V) : 0 ≤ D A o x := deficit_nonnegative h.ok o x

theorem Root.few (b : 0 < bill A o) :
    load A o ≤ 4 ∧ (∀ i, loss A i = 0 → load A o ≤ load A i) ∧ bill A o = 2 := by
  have v := h.even_bill o
  have l := h.ho
  rcases h.choice with t|t
  · exact ⟨t.1,t.2.1,by omega⟩
  omega

theorem Root.nb (hx : x ∈ N A o) :
    ∑ j ∈ N A o, A x j = 5 - D A o x := by
  rw [h.weights,← red_common h.ok o x (mem_N.mp hx)]
  exact sum_congr rfl fun j _ => by rw [h.ok.symm x j]

theorem Root.count (hx : x ∈ N A o) :
    ((joins A o x).card : ℤ) = 5 - D A o x := by
  rw [← h.nb hx]
  have t : joins A o x = (N A o).filter fun j => A x j = 1 := by ext; simp [joins]
  rw [t,← sum_boole]
  apply sum_congr rfl
  intro j _
  rcases h.ok.binary x j with e|e <;> simp [e]

theorem Root.onSquare (c : Square A o x y u v) :
    points x y u v ⊆ N A o ∧ A x y = 0 ∧
      2 * (D A o x + D A o y + D A o u + D A o v) ≤ massOn A (points x y u v) := by
  obtain ⟨hu,xu,yu⟩ := mem_co.mp c.left
  obtain ⟨hv,xv,yv⟩ := mem_co.mp c.right
  have sub : points x y u v ⊆ N A o := by
    simp only [points,insert_subset_iff,singleton_subset_iff]
    exact ⟨c.first,c.second,hu,hv⟩
  refine ⟨sub,h.independent c.first c.second hu xu yu,?_⟩
  simp [massOn,points,c.apart,red_ne h.ok xu,red_ne h.ok xv,red_ne h.ok yu,red_ne h.ok yv,c.diff]
  linarith only [h.two c]

theorem Root.outside (s : Finset V) (sub : s ⊆ N A o) (hw : w ∈ N A o) (ne : w ∉ s) :
    loss A w + massOn A s ≤ load A o := by
  have t := h.room (insert w s) (insert_subset hw sub)
  rw [sum_insert ne] at t
  exact t

theorem Root.bigPair (a : x ∈ N A o) (b : y ∈ N A o) (ne : x ≠ y)
    (t : 3 ≤ (co A o x y).card) :
    A x y = 0 ∧ 3 ≤ loss A x + loss A y ∧ D A o x = 0 ∧ D A o y = 0 := by
  obtain ⟨s,sub,sz⟩ := exists_subset_card_eq t
  obtain ⟨p,q,r,pq,pr,qr,rfl⟩ := card_eq_three.mp sz
  have z : Square A o x y p q := ⟨a,b,ne,sub (by simp),sub (by simp),pq⟩
  have d := h.three z (sub (show r ∈ ({p,q,r} : Finset V) by simp)) pr qr
  have v := h.sparse {x,y} (by
    rw [insert_subset_iff,singleton_subset_iff]; exact ⟨a,b⟩)
  simp [ne] at v
  have w := (h.onSquare z).2.1
  have := h.def_nonneg x
  have := h.def_nonneg y
  have := h.def_nonneg p
  have := h.def_nonneg q
  have := h.def_nonneg r
  omega

theorem Root.hub (a : x ∈ N A o) (b : y ∈ N A o) (ne : x ≠ y)
    (t : 3 ≤ (co A o x y).card) (c : w ∈ N A o) (z : 2 ≤ loss A w) :
    w = x ∨ w = y := by
  by_contra! e
  have u := h.sparse {w,x,y} (by
    simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨c,a,b⟩)
  simp [e.1,e.2,ne] at u
  have := h.bigPair a b ne t
  omega
end LeapsInBounds.Proofs.BookRamsey614
