import LeapsInBounds.Proofs.SevenMinimum

namespace LeapsInBounds.Proofs.Seven
open Finset SimpleGraph
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

open GY GY.R37

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {D E S A B C : Finset V} {x y z : V} {xs ys : List V}

variable {p q : V}

/-- The three vertices on the p side and the common twelve. -/
def side (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (p q : V) :=
  nb G (nonN G S q) p

def middle (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (p q : V) :=
  nonN G (nonN G S q) p

structure Fork (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (p q : V) : Prop where
  tri : Tri G
  order : S.card = 23
  indep : IndepLt G S 7
  six : ∀ x ∈ S, dS G S x = 6
  hp : p ∈ S
  hq : q ∈ nonN G S p
  common : (link G S p q).card = 3

theorem mem_side : x ∈ side G S p q ↔ (x ∈ S ∧ x ≠ q ∧ ¬ G.Adj q x) ∧ G.Adj p x := by
  simp only [side,mem_nb,mem_nonN]

theorem middle_flip : middle G S p q = middle G S q p := by
  ext u
  simp only [middle,mem_nonN]
  tauto

omit [DecidableEq V] in
theorem common_flip : link G S p q = link G S q p := by
  ext u
  simp only [mem_link,and_comm]

theorem side_sub : side G S p q ⊆ nb G S p := fun _ h =>
  mem_nb.mpr ⟨(mem_side.mp h).1.1,(mem_side.mp h).2⟩

omit [DecidableEq V] in
theorem link_sub : link G S p q ⊆ nb G S p := fun _ h =>
  mem_nb.mpr ⟨(mem_link.mp h).1,(mem_link.mp h).2.1⟩

theorem side_separate : Disjoint (link G S p q) (side G S p q) :=
  Finset.disjoint_left.mpr fun _ ha hb => (mem_side.mp hb).1.2.2 (mem_link.mp ha).2.2

theorem inside_sub : middle G S p q ⊆ nonN G S q := filter_subset _ _

theorem inside_S : middle G S p q ⊆ S := inside_sub.trans (filter_subset _ _)

theorem d_non (hz : z ∈ nonN G S p) :
    dS G S z = dS G (nb G S p) z + dS G (nonN G S p) z := by
  refine dS_split apart.symm (filter_subset _ _) (filter_subset _ _) ?_
  intro x h
  obtain ⟨hs,a⟩ := mem_nb.mp h
  by_cases e : G.Adj p x
  · exact mem_union_left _ (mem_nb.mpr ⟨hs,e⟩)
  · exact mem_union_right _ (mem_nonN.mpr
      ⟨hs,by rintro rfl;exact (mem_nonN.mp hz).2.2 a.symm,e⟩)

namespace Fork

variable (f : Fork G S p q)
include f

theorem rev : Fork G S q p := by
  obtain ⟨u,v,w⟩ := mem_nonN.mp f.hq
  exact ⟨f.tri,f.order,f.indep,f.six,u,mem_nonN.mpr ⟨f.hp,v.symm,fun e => w e.symm⟩,
    by rw [common_flip];exact f.common⟩

theorem whole : link G S p q ∪ side G S p q = nb G S p := by
  refine Subset.antisymm (union_subset link_sub side_sub) ?_
  intro y hy
  obtain ⟨u,v⟩ := mem_nb.mp hy
  have ne : y ≠ q := by rintro rfl;exact (mem_nonN.mp f.hq).2.2 v
  by_cases e : G.Adj q y
  · exact mem_union_left _ (mem_link.mpr ⟨u,v,e⟩)
  · exact mem_union_right _ (mem_side.mpr ⟨⟨u,ne,e⟩,v⟩)

theorem three : (side G S p q).card = 3 := by
  have h : (nb G S p).card = 6 := f.six _ f.hp
  rw [←f.whole,card_union_of_disjoint side_separate,f.common] at h
  omega

theorem sixteen : (nonN G S p).card = 16 := by
  have e := card_nonN (G:=G) f.hp
  rw [f.order,f.six p f.hp] at e
  omega

theorem dozen : (middle G S p q).card = 12 := by
  have e := card_nonN (G:=G) f.rev.hq
  have u : dS G (nonN G S q) p = 3 := f.three
  rw [u,f.rev.sixteen] at e
  unfold middle
  omega

theorem half : E2 G (nonN G S p) = 66 := by
  have all : E2 G S = 138 := by
    rw [E2,sum_congr rfl f.six,sum_const,smul_eq_mul,f.order]
  have e := E2_nonN f.tri f.hp
  rw [sum_congr rfl (fun y hy => f.six y (mem_nb.mp hy).1),
    sum_const,smul_eq_mul,show (nb G S p).card = 6 from f.six _ f.hp,all] at e
  omega

theorem count_side : E2 G (middle G S p q) +
    2*∑ u ∈ side G S p q, dS G (middle G S p q) u = 60 := by
  have eq := degree_budget f.tri f.rev.hq
  have d : dS G (nonN G S q) p = 3 := f.three
  rw [d,f.rev.half] at eq
  unfold middle side
  omega

theorem across (hx : x ∈ side G S p q) :
    dS G (side G S q p) x + dS G (middle G S p q) x = 5 := by
  have a := next_degree f.tri f.hp (side_sub hx)
  have h := (mem_side.mp hx).1
  have u : dS G (nonN G S p) x =
      dS G (side G S q p) x + dS G (middle G S q p) x := by
    refine dS_split apart.symm (filter_subset _ _) (filter_subset _ _) ?_
    intro y hy
    obtain ⟨sy,v⟩ := mem_nb.mp hy
    by_cases gy : G.Adj q y
    · exact mem_union_left _ (mem_nb.mpr ⟨sy,gy⟩)
    · exact mem_union_right _ (mem_nonN.mpr
        ⟨sy,by rintro rfl;exact h.2.2 v.symm,gy⟩)
  rw [middle_flip] at u
  rw [f.six _ h.1,u] at a
  omega

theorem limits (hx : x ∈ side G S p q) :
    2 ≤ dS G (middle G S p q) x ∧ dS G (middle G S p q) x ≤ 4 := by
  have a := f.across hx
  have b : dS G (side G S q p) x ≤ 3 := (card_le_card (filter_subset _ _)).trans_eq f.rev.three
  have d := dS_le (k:=5) f.tri (indepLt_nonN f.rev.hp f.indep) x
  have e := next_degree f.tri f.rev.hq hx
  unfold middle
  unfold middle at a
  omega

end Fork

end LeapsInBounds.Proofs.Seven
