import LeapsInBounds.Proofs.TriplePencil
import Mathlib.Algebra.BigOperators.Fin

namespace LeapsInBounds.Proofs.TripleLinks
open Finset LeapsInBounds.CoveringDesign LeapsInBounds.Proofs.CoveringDesignCounts
set_option maxHeartbeats 1600000

variable {B : Family} {x y z a b : Point} {U V W T D E : Block}

abbrev Label := Equiv.Perm Point
def paint (f : Label) (U : Block) := U.map f.toEmbedding

@[simp] theorem paint_card (f : Label) (U : Block) : (paint f U).card = U.card := card_map _
@[simp] theorem paint_mem (f : Label) (p : Point) (U : Block) :
    p ∈ paint f U ↔ f.symm p ∈ U := mem_map_equiv

theorem paint_inj (f : Label) : Function.Injective (paint f) := map_injective _
theorem paint_inter (f : Label) (U V : Block) :
    (paint f U ∩ paint f V).card = (U ∩ V).card := by rw [paint,paint,← map_inter,card_map]
theorem paint_trans (f g : Label) (U : Block) :
    paint (f.trans g) U = paint g (paint f U) := by ext; simp

theorem paint_back (f : Label) (U : Block) : paint f (paint f.symm U) = U := by ext; simp
theorem paint_front (f : Label) (U : Block) : paint f.symm (paint f U) = U := by ext; simp

def tagged (B : Family) (f : Label) (U : Block) : Prop := paint f U ∈ B
def root (B : Family) (f : Label) : Prop := Cover B ∧ tight B (f 0)
def Q0 : Block := {0,1,2,3,4}
def Q1 : Block := {0,1,2,5,6}
def Q2 : Block := {0,1,7,8,9}
def Q3 : Block := {0,1,10,11,12}
def Q4 : Block := {0,2,7,8,12}
def Q5 : Block := {0,2,10,11,9}
def Q6 : Block := {0,3,5,7,10}
def Q7 : Block := {0,4,6,7,11}
def Q8 : Block := {0,4,6,8,10}
def Q9 : Block := {0,3,5,8,11}
def Q10 : Block := {0,3,6,9,12}
def Q11 : Block := {0,4,5,9,12}

structure Frame (B : Family) (x y z : Point) (U V W T : Block) (f : Label) : Prop where
  zero : f 0 = x
  one : f 1 = y
  two : f 2 = z
  u : paint f Q0 = U
  v : paint f Q1 = V
  w : paint f Q2 = W
  t : paint f Q3 = T
  d : tagged B f Q4
  e : tagged B f Q5

theorem layout (r : Tail B x y U V W T) (s : Tail B x z U V D E) (t : Twin B U V x y z)
    (h : Cover B) (tx : tight B x) (m : (tri U V W ∩ tri U V D).card = 2) :
    ∃ e f g i j k : Point, tri U V W = {e,f,g} ∧ tri U V T = {i,j,k} ∧
      tri U V D = {e,f,k} ∧ tri U V E = {i,j,g} := by
  have w := r.partition s t h tx
  have d := s.partition r t.turn h tx
  have p := r.rev.partition s t h tx
  rw [inter_comm (tri U V D),inter_comm (tri U V D)] at d
  obtain ⟨e,f,_,a⟩ := card_eq_two.mp m
  obtain ⟨g,b⟩ := card_eq_one.mp (show (tri U V W ∩ tri U V E).card = 1 by omega)
  obtain ⟨k,c⟩ := card_eq_one.mp (show (tri U V T ∩ tri U V D).card = 1 by omega)
  obtain ⟨i,j,_,u⟩ := card_eq_two.mp (show (tri U V T ∩ tri U V E).card = 2 by omega)
  have l1 := (parts (s.sum t.turn h tx) (s.separate t.turn h tx)
    (show tri U V W ⊆ rem6 U V from inter_subset_right)).1
  have l2 := (parts (s.sum t.turn h tx) (s.separate t.turn h tx)
    (show tri U V T ⊆ rem6 U V from inter_subset_right)).1
  have l3 := (parts (r.sum t h tx) (r.separate t h tx)
    (show tri U V D ⊆ rem6 U V from inter_subset_right)).1
  have l4 := (parts (r.sum t h tx) (r.separate t h tx)
    (show tri U V E ⊆ rem6 U V from inter_subset_right)).1
  rw [a,b] at l1
  rw [c,u] at l2
  rw [inter_comm (tri U V D),inter_comm (tri U V D),a,c] at l3
  rw [inter_comm (tri U V E),inter_comm (tri U V E),b,u] at l4
  refine ⟨e,f,g,i,j,k,l1.symm.trans ?_,l2.symm.trans ?_,l3.symm.trans ?_,l4.symm.trans ?_⟩
  all_goals ext; simp only [mem_union,mem_insert,mem_singleton]; tauto

private theorem join3 (u v w p q : Point) :
    ({u,v} : Block) ∪ {w,p,q} = {u,v,w,p,q} := by ext; simp only [mem_union,mem_insert,mem_singleton]; tauto

theorem label_exist (h : Cover B) (tx : tight B x) (t : Twin B U V x y z)
    (r : Tail B x y U V W T) : ∃ f : Label, Frame B x y z U V W T f := by
  obtain ⟨D,E,s,m⟩ := align r t h tx
  obtain ⟨e,f,g,i,j,k,w,p,d,l⟩ := layout r s t h tx m
  obtain ⟨a,b,_,u⟩ := card_eq_two.mp (t.left h tx)
  obtain ⟨c,d',_,v⟩ := card_eq_two.mp (t.rev.left h tx)
  have ub : U = {x,y,z,a,b} := by
    have a1 := t.meet_eq h tx
    ext j
    have a2 : j ∈ (U ∩ V) ∪ (U \ V) ↔ j ∈ U := by simp only [mem_union,mem_inter,mem_sdiff]; tauto
    rw [← a2,a1,u]
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  have vb : V = {x,y,z,c,d'} := by
    have a1 := t.rev.meet_eq h tx
    ext j
    have a2 : j ∈ (V ∩ U) ∪ (V \ U) ↔ j ∈ V := by simp only [mem_union,mem_inter,mem_sdiff]; tauto
    rw [← a2,a1,v]
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  have wb := r.recover t h tx
  have tb := r.rev.recover t h tx
  have db := s.recover t.turn h tx
  have eb := s.rev.recover t.turn h tx
  rw [w,join3] at wb
  rw [p,join3] at tb
  rw [d,join3] at db
  rw [l,join3] at eb
  let F : Point → Point := ![x,y,z,a,b,c,d',e,f,g,i,j,k]
  have sur : Function.Surjective F := by
    intro n
    have cov : n ∈ U ∨ n ∈ V ∨ n ∈ tri U V W ∨ n ∈ tri U V T := by
      rw [← mem_union,r.sum t h tx]
      simp only [rem6,mem_sdiff,mem_univ,mem_union]
      tauto
    by_cases nu : n ∈ U
    · rw [ub] at nu
      simp only [mem_insert,mem_singleton] at nu
      rcases nu with a|a|a|a|a
      · exact ⟨0,a.symm⟩
      · exact ⟨1,a.symm⟩
      · exact ⟨2,a.symm⟩
      · exact ⟨3,a.symm⟩
      · exact ⟨4,a.symm⟩
    by_cases nv : n ∈ V
    · have b1 : n ∈ V \ U := mem_sdiff.mpr ⟨nv,nu⟩
      rw [v] at b1
      simp only [mem_insert,mem_singleton] at b1
      rcases b1 with j|j
      · exact ⟨5,j.symm⟩
      · exact ⟨6,j.symm⟩
    rw [w,p] at cov
    simp only [nu,nv,false_or,mem_insert,mem_singleton] at cov
    rcases cov with (j|j|j)|(j|j|j)
    · exact ⟨7,j.symm⟩
    · exact ⟨8,j.symm⟩
    · exact ⟨9,j.symm⟩
    · exact ⟨10,j.symm⟩
    · exact ⟨11,j.symm⟩
    · exact ⟨12,j.symm⟩
  let G : Label := Equiv.ofBijective F ((Fintype.bijective_iff_surjective_and_card F).mpr ⟨sur,rfl⟩)
  refine ⟨G,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  · simp only [paint,Q0,map_insert,map_singleton]
    exact ub.symm
  · simp only [paint,Q1,map_insert,map_singleton]
    exact vb.symm
  · simp only [paint,Q2,map_insert,map_singleton]
    exact wb
  · simp only [paint,Q3,map_insert,map_singleton]
    exact tb
  · simp only [tagged,paint,Q4,map_insert,map_singleton]
    exact db.symm ▸ (mem_both.mp s.w).1
  · simp only [tagged,paint,Q5,map_insert,map_singleton]
    exact eb.symm ▸ (mem_both.mp s.t).1

end LeapsInBounds.Proofs.TripleLinks
