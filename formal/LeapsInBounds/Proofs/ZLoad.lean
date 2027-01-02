import LeapsInBounds.Proofs.ZOutside

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

open Missing
namespace Thirteen
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}
variable {p : I → F} {R : F}

theorem in_sub (p : I → F) (D A : F) : inside p D A ⊆ D := filter_subset _ _

theorem in_weaken (p : I → F) (D : F) (e : A ⊆ B) :
    inside p D A ⊆ inside p D B := by
  intro x hx
  obtain ⟨u,v⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨u,v.trans e⟩

theorem in_more (h : x ∈ D) (avoid : x ∉ inside p D A) (a : A ⊆ B) (b : p x ⊆ B) :
    (inside p D A).card + 1 ≤ (inside p D B).card := by
  rw [← card_insert_of_notMem avoid]
  exact card_le_card (insert_subset (mem_filter.mpr ⟨h,b⟩) (in_weaken p D a))

theorem Panel.three' (g : Panel p D P) (sub : A ⊆ P) (len : A.card = 6) :
    (inside p D A).card ≤ 2 := by
  by_contra! bad
  have size : (inside p D A).card = 3 := le_antisymm (g.tight A sub (by omega)) bad
  have r : ∀ x ∈ D \ inside p D A, 3 ≤ (p x ∩ (P \ A)).card := by
    intro x hx
    obtain ⟨h,a⟩ := mem_sdiff.mp hx
    rw [inside_out (g.sub x h)]
    by_contra! small
    have u := g.tight (A ∪ p x) (union_subset sub (g.sub x h))
      (by rw [card_un];omega)
    have := in_more h a (subset_union_left (s₂:=p x)) (subset_union_right (s₁:=A))
    omega
  have q := (sum_le_sum r).trans (sum_le_sum_of_subset (sdiff_subset (s:=D) (t:=inside p D A)))
  have l := q.trans (g.outside (P \ A) sdiff_subset)
  rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset (in_sub p D A),
    g.rows,size,card_sdiff_of_subset sub,g.width,len] at l
  omega

theorem Panel.three (g : Panel p D P) (sub : A ⊆ P) (len : A.card ≤ 6) :
    (inside p D A).card ≤ 2 := by
  obtain ⟨B,u,v,w⟩ := exists_subsuperset_card_eq sub len (by rw [g.width];decide)
  exact (card_le_card (in_weaken p D u)).trans (g.three' v w)

theorem Panel.two_more (g : Panel p D P) (sub : A ⊆ P) (two : (inside p D A).card = 2)
    (hx : x ∈ D \ inside p D A) (hy : y ∈ D \ inside p D A) (ne : x ≠ y) :
    9 ≤ A.card + ((p x \ A) ∪ (p y \ A)).card := by
  obtain ⟨x1,x2⟩ := mem_sdiff.mp hx
  obtain ⟨y1,y2⟩ := mem_sdiff.mp hy
  let B := A ∪ (p x ∪ p y)
  have f : insert x (insert y (inside p D A)) ⊆ inside p D B := by
    refine insert_subset (mem_filter.mpr ⟨x1,?_⟩)
      (insert_subset (mem_filter.mpr ⟨y1,?_⟩) (in_weaken _ _ subset_union_left))
    · exact subset_union_left.trans subset_union_right
    · exact subset_union_right.trans subset_union_right
  have e := card_le_card f
  rw [card_insert_of_notMem (by simp [ne,x2]),card_insert_of_notMem y2,two] at e
  have t : 9 ≤ B.card := by
    by_contra! small
    have := g.tight B (union_subset sub (union_subset (g.sub x x1) (g.sub y y1))) (by omega)
    omega
  have eq : (p x ∪ p y) \ A = p x \ A ∪ (p y \ A) := by ext; simp;tauto
  rwa [show B = A ∪ (p x ∪ p y) from rfl,card_un,eq] at t

theorem Panel.load_two (g : Panel p D P) (sub : A ⊆ P) (many : 2 ≤ (inside p D A).card)
    (k : A.card = 4 ∨ A.card = 5) :
    load p D A ≤ if A.card = 4 then 15 else 22 := by
  have eq := le_antisymm (g.three sub (by omega)) many
  let Q := D \ inside p D A
  have q : Q.card = 15 := by
    rw [show Q = D \ inside p D A from rfl,card_sdiff_of_subset
      (in_sub p D A),g.rows,eq]
  have out (x : I) (hx : x ∈ Q) : (p x \ A) ⊆ P \ A :=
    sdiff_subset_sdiff (g.sub x (mem_sdiff.mp hx).1) (Subset.refl _)
  have b : (∑ x ∈ Q, (p x \ A).card) ≤ ∑ x ∈ D, (p x \ A).card := sum_le_sum_of_subset (f:=fun x => (p x \ A).card) (sdiff_subset : Q ⊆ D)
  have e : (∑ x ∈ D, (p x \ A).card) + load p D A = 63 := by
    rw [load,← sum_add_distrib]
    simp_rw [card_sdiff_add_card_inter]
    exact g.count
  have width := card_sdiff_of_subset sub
  have w := g.width
  rcases k with h|h
  · have l := traces9 q (P:=P \ A) (by omega) out (by
      intro x hx y hy ne
      have := g.two_more sub eq hx hy ne
      omega)
    rw [ite_eq_left h]
    omega
  · have l := traces8 q (P:=P \ A) (by omega) out (by
      intro x hx y hy ne
      have := g.two_more sub eq hx hy ne
      omega)
    rw [ite_eq_right (by omega)]
    omega

end Thirteen

end LeapsInBounds.Proofs.EdgeNeighborhood
