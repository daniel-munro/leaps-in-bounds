module
public import LeapsInBounds.Proofs.C1794.Cells

/-! A balanced complete bipartite graph of missed pairs can either fit
in a private row or have one entire part in both private rows. -/
@[expose] public section
namespace C1794.Five
open Finset

def Component (C : Common) (P : Set14) : Prop :=
  ∃ L M : Set14, P = L ∪ M ∧ Disjoint L M ∧ L.card = M.card ∧
    ∀ i ∈ L, ∀ j ∈ M, j ∈ miss C i

variable {C : Common} {X Y : PrivateRows} {P Q : Set14}
def inside (X : PrivateRows) (P : Set14) := ∃ r, P ⊆ X r

theorem shared_le (h : Side C X) : (shared X).card ≤ 4 := h.overlap 0 1 (by decide)

theorem shared_in (u : Fin 2) : shared X ⊆ X u := by
  rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl
  · exact inter_subset_left
  · exact inter_subset_right

theorem Component.split (p : Component C P) (h : Side C X) (no : ¬ inside X P) :
    ∃ A ⊆ P, A ⊆ shared X ∧ P.card = A.card + A.card := by
  obtain ⟨L,M,rfl,dis,eq,edge⟩ := p
  rw [card_union_of_disjoint dis]
  by_cases left : L ⊆ shared X
  · exact ⟨L,subset_union_left,left,by rw [eq]⟩
  by_cases right : M ⊆ shared X
  · exact ⟨M,subset_union_right,right,by rw [eq]⟩
  obtain ⟨i,il,oi⟩ := not_subset.mp left
  obtain ⟨j,jm,oj⟩ := not_subset.mp right
  obtain ⟨t,ti,tj⟩ := h.edge i j (edge i il j jm)
  have only {a b : Fin 2} {k : Ordinary} (off : k ∉ shared X) (ha : k ∈ X a)
      (hb : k ∈ X b) : a = b := by
    rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl <;>
      rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl <;>
      first | rfl | exact (off (mem_inter.mpr ⟨ha,hb⟩)).elim |
        exact (off (mem_inter.mpr ⟨hb,ha⟩)).elim
  exfalso
  apply no
  refine ⟨t,union_subset ?_ ?_⟩
  · intro k hk
    obtain ⟨s,sk,sj⟩ := h.edge k j (edge k hk j jm)
    exact only oj sj tj ▸ sk
  · intro k hk
    obtain ⟨s,si,sk⟩ := h.edge i k (edge i il k hk)
    exact only oi si ti ▸ sk

theorem Component.bound (p : Component C P) (h : Side C X)
    (m : (once C).card = 2)
    (off : Disjoint P (once C)) : P.card ≤ 4 := by
  have pin := once_shared h
  by_cases yes : inside X P
  · obtain ⟨r,hr⟩ := yes
    have n := card_le_card (union_subset hr (pin.trans (shared_in r)))
    rw [card_union_of_disjoint off,h.size,m] at n
    obtain ⟨L,M,rfl,dis,eq,_⟩ := p
    rw [card_union_of_disjoint dis] at n ⊢
    omega
  obtain ⟨A,sub,ha,e⟩ := p.split h yes
  have n := (card_le_card (union_subset ha pin)).trans (shared_le h)
  rw [card_union_of_disjoint (Disjoint.mono_left sub off),m] at n
  omega

theorem Component.whole (p : Component C P) (q : Component C Q) (h : Side C X)
    (m : (once C).card = 2)
    (ps : P.card = 4) (qs : Q.card = 4)
    (off : Disjoint (P ∪ Q) (once C)) (dis : Disjoint P Q) : inside X P := by
  by_contra no
  obtain ⟨A,sub,ha,e⟩ := p.split h no
  have pin := once_shared h
  have da : Disjoint A Q := Disjoint.mono_left sub dis
  have cap {B : Set14} (sb : B ⊆ Q) {T : Set14}
      (ta : A ⊆ T) (tb : B ⊆ T) (ts : once C ⊆ T) : A.card + B.card + 2 ≤ T.card := by
    have le := card_le_card (union_subset (union_subset ta tb) ts)
    rw [card_union_of_disjoint (Disjoint.mono_left (union_subset_union sub sb) off),
      card_union_of_disjoint (Disjoint.mono_right sb da),m] at le
    exact le
  by_cases yes : inside X Q
  · obtain ⟨r,hr⟩ := yes
    have z := cap (Subset.refl _) (ha.trans (shared_in r)) hr (pin.trans (shared_in r))
    rw [h.size] at z
    omega
  obtain ⟨B,sb,hb,f⟩ := q.split h yes
  have z := (cap sb ha hb pin).trans (shared_le h)
  omega

theorem two_components (h : Pattern C X Y) (p : Component C P) (q : Component C Q)
    (m : (once C).card = 2) (off : Disjoint (P ∪ Q) (once C)) (big : 8 ≤ (P ∪ Q).card) : False := by
  have op := Disjoint.mono_left (subset_union_left (s₁:=P) (s₂:=Q)) off
  have oq := Disjoint.mono_left (subset_union_right (s₁:=P) (s₂:=Q)) off
  have a := p.bound h.left m op
  have b := q.bound h.left m oq
  have n := card_union_add_card_inter P Q
  have dis : Disjoint P Q := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have ps : P.card = 4 := by omega
  have qs : Q.card = 4 := by omega
  obtain ⟨u,hu⟩ := p.whole q h.left m ps qs off dis
  obtain ⟨v,hv⟩ := p.whole q h.right m ps qs off dis
  have sub : P ∪ once C ⊆ X u ∩ Y v := union_subset (subset_inter hu hv)
    (subset_inter ((once_shared h.left).trans (shared_in u))
      ((once_shared h.right).trans (shared_in v)))
  have le := (card_le_card sub).trans (h.across u v)
  rw [card_union_of_disjoint op,ps,m] at le
  omega

end C1794.Five
