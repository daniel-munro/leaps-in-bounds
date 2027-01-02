import LeapsInBounds.Proofs.TripleLocal

namespace LeapsInBounds.Proofs.TripleLinks
open Finset LeapsInBounds.CoveringDesign LeapsInBounds.Proofs.CoveringDesignCounts
set_option maxHeartbeats 1600000

variable {B : Family} {x y z a b : Point} {U V W T D E : Block}

variable {f : Label}
attribute [local instance 2500] Finset.decidableDforallFinset
set_option maxRecDepth 100000

theorem prepared (h : Cover B) (tx : tight B x) (t : Twin B U V x y z)
    (r : Tail B x y U V W T) (m : Frame B x y z U V W T f) :
    root B f ∧ good B f := by
  refine ⟨⟨h,by rwa [m.zero]⟩,?_⟩
  intro A ha
  refine ⟨?_,(by have z0 : ∀ D ∈ sixSet, (0:Point) ∈ D := by decide +kernel
                 exact z0 A ha)⟩
  simp only [sixSet,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [tagged,m.u]; exact t.u
  · rw [tagged,m.v]; exact t.v
  · rw [tagged,m.w]; exact (mem_both.mp r.w).1
  · rw [tagged,m.t]; exact (mem_both.mp r.t).1
  · exact m.d
  · exact m.e

structure Kept (e : Label) : Prop where
  p : e 0 = 0
  q : e 1 = 1
  r : e 2 = 2
  a : paint e Q0 = Q0
  b : paint e Q1 = Q1
  c : paint e Q2 = Q2
  d : paint e Q3 = Q3
  u : paint e Q4 = Q4
  v : paint e Q5 = Q5

theorem adjust (h : Cover B) (tx : tight B x) (t : Twin B U V x y z)
    (r : Tail B x y U V W T) (m : Frame B x y z U V W T f) {K : Block} (p : Has B f K)
    (e : Label) (s : Kept e) (l : paint e Q6 = K) :
    ∃ g : Label, Frame B x y z U V W T g ∧ whole B g := by
  have m' : Frame B x y z U V W T (e.trans f) := by
    refine ⟨by simpa only [Equiv.trans_apply,s.p] using m.zero,
      by simpa only [Equiv.trans_apply,s.q] using m.one,
      by simpa only [Equiv.trans_apply,s.r] using m.two,?_,?_,?_,?_,?_,?_⟩
    · rw [paint_trans,s.a,m.u]
    · rw [paint_trans,s.b,m.v]
    · rw [paint_trans,s.c,m.w]
    · rw [paint_trans,s.d,m.t]
    · rw [tagged,paint_trans,s.u]; exact m.d
    · rw [tagged,paint_trans,s.v]; exact m.e
  obtain ⟨b,q⟩ := prepared h tx t r m'
  refine ⟨_,m',done_link b q ⟨?_,by decide +kernel⟩⟩
  rw [tagged,paint_trans,l]
  exact p.1

theorem normal (h : Cover B) (tx : tight B x) (t : Twin B U V x y z)
    (r : Tail B x y U V W T) :
    ∃ g : Label, Frame B x y z U V W T g ∧ whole B g := by
  obtain ⟨f,m⟩ := label_exist h tx t r
  obtain ⟨b,q⟩ := prepared h tx t r m
  rcases pivot b q with p|p|p|p
  · exact ⟨f,m,done_link b q p⟩
  · exact adjust h tx t r m p (Equiv.swap 3 4) (by constructor <;> decide +kernel) (by decide +kernel)
  · exact adjust h tx t r m p (Equiv.swap 5 6) (by constructor <;> decide +kernel) (by decide +kernel)
  · exact adjust h tx t r m p ((Equiv.swap 3 4).trans (Equiv.swap 5 6))
      (by constructor <;> decide +kernel) (by decide +kernel)

def Compatible (g : Label) : Prop :=
  g 0 = 1 ∧ g 1 = 0 ∧ g 2 = 2 ∧ paint g Q0 = Q0 ∧ paint g Q1 = Q1 ∧
    paint g Q2 = Q2 ∧ paint g Q3 = Q3

theorem together (h : Cover B) (tx : tight B x) (ty : tight B y) (yx : y ≠ x) :
    ∃ f g : Label, whole B f ∧ whole B (g.trans f) ∧ Compatible g := by
  obtain ⟨z,zx,zy,v,_⟩ := mate h tx yx
  obtain ⟨U,V,t⟩ := twin_of_repeat yx zx zy v.ge
  obtain ⟨W,T,r⟩ := t.tail h tx
  obtain ⟨f,m,p⟩ := normal h tx t r
  obtain ⟨i,n,q⟩ := normal h ty t.swap r.swap
  refine ⟨f,i.trans f.symm,p,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have eq : (i.trans f.symm).trans f = i := by ext; simp
    rwa [eq]
  · simp only [Equiv.trans_apply,n.zero,← m.one,Equiv.symm_apply_apply]
  · simp only [Equiv.trans_apply,n.one,← m.zero,Equiv.symm_apply_apply]
  · simp only [Equiv.trans_apply,n.two,← m.two,Equiv.symm_apply_apply]
  · rw [paint_trans,n.u,← m.u,paint_front]
  · rw [paint_trans,n.v,← m.v,paint_front]
  · rw [paint_trans,n.w,← m.w,paint_front]
  · rw [paint_trans,n.t,← m.t,paint_front]

end LeapsInBounds.Proofs.TripleLinks
