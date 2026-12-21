module

public import LeapsInBounds.Proofs.B315.Incidences

@[expose] public section

namespace LeapsInBounds.Proofs.B315
open Finset LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 2500000

/-! Label a high link by its four highs a,b,c,d with the lows x,y,z,w
interleaved. -/
section

structure Fan (A : M) (o a b c d x y z w : V) : Prop where
  ax : Active A o a x
  bx : Active A o b x
  by' : Active A o b y
  cy : Active A o c y
  cz : Active A o c z
  dz : Active A o d z
  dw : Active A o d w
  aw : Active A o a w
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d
  xy : x ≠ y
  xz : x ≠ z
  xw : x ≠ w
  yz : y ≠ z
  yw : y ≠ w
  zw : z ≠ w

variable {A : M} {o a b c d x y z w r s u v p : V}

theorem Fan.turn (f : Fan A o a b c d x y z w) : Fan A o b c d a y z w x :=
  ⟨f.by',f.cy,f.cz,f.dz,f.dw,f.aw,f.ax,f.bx,
    f.bc,f.bd,f.ab.symm,f.cd,f.ac.symm,f.ad.symm,
    f.yz,f.yw,f.xy.symm,f.zw,f.xz.symm,f.xw.symm⟩

theorem Fan.flip (f : Fan A o a b c d x y z w) : Fan A o a d c b w z y x :=
  ⟨f.aw,f.dw,f.dz,f.cz,f.cy,f.by',f.bx,f.ax,
    f.ad,f.ac,f.ab,f.cd.symm,f.bd.symm,f.bc.symm,
    f.zw.symm,f.yw.symm,f.xw.symm,f.yz.symm,f.xz.symm,f.xy.symm⟩

def rim (a b c d x y z w : V) : Finset V := {a,b,c,d,x,y,z,w}

theorem Fan.size (f : Fan A o a b c d x y z w) : (rim a b c d x y z w).card = 8 := by
  have hl {u v : V} (hu : deg A u = 12) (hv : deg A v = 11) : u ≠ v := by
    rintro rfl
    omega
  simp [rim,card_insert_of_notMem,f.ab,f.ac,f.ad,f.bc,f.bd,f.cd,f.xy,f.xz,f.xw,f.yz,f.yw,f.zw,
    hl f.ax.db f.ax.dx,hl f.ax.db f.cy.dx,hl f.ax.db f.cz.dx,hl f.ax.db f.aw.dx,
    hl f.bx.db f.ax.dx,hl f.bx.db f.cy.dx,hl f.bx.db f.cz.dx,hl f.bx.db f.aw.dx,
    hl f.cy.db f.ax.dx,hl f.cy.db f.cy.dx,hl f.cy.db f.cz.dx,hl f.cy.db f.aw.dx,
    hl f.dz.db f.ax.dx,hl f.dz.db f.cy.dx,hl f.dz.db f.cz.dx,hl f.dz.db f.aw.dx]

theorem Fan.sub (f : Fan A o a b c d x y z w) : rim a b c d x y z w ⊆ redNeighbors A o := by
  have m {u v : V} (e : Active A o u v) := And.intro
    (mem_redNeighbors.mpr e.ab.1) (mem_redNeighbors.mpr e.ax.1)
  simp only [rim,insert_subset_iff,singleton_subset_iff]
  exact ⟨(m f.ax).1,(m f.bx).1,(m f.cy).1,(m f.dz).1,(m f.ax).2,(m f.cy).2,(m f.cz).2,(m f.aw).2⟩

variable (q : Quiet A)
include q

theorem Active.fan (g : Active A o a x) :
    ∃ b c d y z w, Fan A o a b c d x y z w := by
  obtain ⟨f,n,f0,f1,c,_⟩ := (upperLink q o).cycle q.h (a:=a) (b:=x) (.inl g)
  subst a x
  obtain ⟨p,ne,t,_⟩ := (g.reverse q.h).around q.h q.g q.no
  have k := (c.twinEdge q g.db ne.symm (rev q.h t.ab.1) t.bx.1).1
  subst n
  have hi (i : ℕ) (e : i%2=0) : deg A (f i)=12 := by rw [c.alternate g.db,e]; decide
  have last := (c.edge 7).swap
  rw [show 7+1=0+8 by rfl,c.periodic] at last
  refine ⟨f 2,f 4,f 6,f 3,f 5,f 7,g,(c.edge 1).swap.high (hi 2 rfl),
    (c.edge 2).high (hi 2 rfl),(c.edge 3).swap.high (hi 4 rfl),
    (c.edge 4).high (hi 4 rfl),(c.edge 5).swap.high (hi 6 rfl),
    (c.edge 6).high (hi 6 rfl),last.high g.db,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals intro eq; have := c.distinct (by decide) (by decide) eq; contradiction

theorem advance {E : V → V → Prop} (l : Link A o E)
    (ab : E a b) (bc : E b c) (bd : E b d) (ca : c ≠ a) (da : d ≠ a) : d = c :=
  (l.fork q.h (l.swap ab) bc ca.symm (l.ray (l.swap bd)).1 (l.edge bd)).resolve_left da

theorem Fan.double (f : Fan A o a b c d x y z w) (po : p ≠ o) (pa : A p a = 1)
    (px : A p x = 1) : Active A p c z := by
  have l := upperLink q o
  obtain ⟨h,n,h0,h1,t,_⟩ := l.cycle q.h (a:=a) (b:=x) (.inl f.ax)
  subst a x
  obtain ⟨_,e,g⟩ := t.twinEdge q f.ax.db po pa px
  have b2 : b=h 2 := advance q l (t.edge 0) (t.edge 1) (.inr f.bx) (t.skip 0).symm f.ab.symm
  subst b
  have y3 : y=h 3 := advance q l (t.edge 1) (t.edge 2) (.inl f.by') (t.skip 1).symm f.xy.symm
  subst y
  have c4 : c=h 4 := advance q l (t.edge 2) (t.edge 3) (.inr f.cy) (t.skip 2).symm f.bc.symm
  subst c
  have z5 : z=h 5 := advance q l (t.edge 3) (t.edge 4) (.inl f.cz) (t.skip 3).symm f.yz.symm
  subst z
  exact ((f.cz.reverse q.h).nextHigh q po e g).1.reverse q.h

end

/-! An octagon uses eight of the twelve places and cannot have a second
active component alongside it. -/
section

variable {A : M} {o a b c d x y z w r s u v p : V} (q : Quiet A)
include q

theorem Fan.highEnds (f : Fan A o a b c d x y z w) (op : A o p = 1) (ap : A a p = 1) :
    p = x ∨ p = w :=
  onlyPages q.h f.ax.ab f.ax.ax.1 f.ax.bx.1 f.aw.ax.1 f.aw.bx.1 f.xw op ap

theorem Fan.lowEnds (f : Fan A o a b c d x y z w) (op : A o p = 1) (xp : A x p = 1) :
    p = a ∨ p = b :=
  onlyPages q.h f.ax.ax f.ax.ab.1 (rev q.h f.ax.bx.1) f.bx.ab.1
    (rev q.h f.bx.bx.1) f.ab op xp

theorem Fan.closed (f : Fan A o a b c d x y z w) (r : upper A o u v)
    (m : u ∈ rim a b c d x y z w) : v ∈ rim a b c d x y z w := by
  have ov := r.data.2.1.1
  have uv := (upperLink q o).edge r
  simp only [rim,mem_insert,mem_singleton] at m ⊢
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have := f.highEnds q ov uv; rcases this with rfl|rfl <;> simp
  · have := f.turn.highEnds q ov uv; rcases this with rfl|rfl <;> simp
  · have := f.turn.turn.highEnds q ov uv; rcases this with rfl|rfl <;> simp
  · have := f.turn.turn.turn.highEnds q ov uv; rcases this with rfl|rfl <;> simp
  · have := f.lowEnds q ov uv; rcases this with rfl|rfl <;> simp
  · have := f.turn.lowEnds q ov uv; rcases this with rfl|rfl <;> simp
  · have := f.turn.turn.lowEnds q ov uv; rcases this with rfl|rfl <;> simp
  · have := f.turn.turn.turn.lowEnds q ov uv; rcases this with rfl|rfl <;> simp

theorem Fan.contains (f : Fan A o a b c d x y z w) (r : Active A o u v) :
    u ∈ rim a b c d x y z w ∧ v ∈ rim a b c d x y z w := by
  obtain ⟨b',c',d',y',z',w',k⟩ := r.fan q
  let H := rim a b c d x y z w
  let K := rim u b' c' d' v y' z' w'
  have sub : H ∪ K ⊆ redNeighbors A o := union_subset f.sub k.sub
  have n := card_le_card sub
  have e := card_union_add_card_inter H K
  rw [show H.card = 8 from f.size,show K.card = 8 from k.size] at e
  have := card_redNeighbors q.h o
  have := r.da
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (H ∩ K).card by omega)
  obtain ⟨l,hk⟩ := mem_inter.mp hi
  have iff {a b} (e : Active A o a b) : a ∈ H ↔ b ∈ H :=
    ⟨f.closed q (.inl e),f.closed q (.inr e)⟩
  have uj := iff k.ax
  have bj := iff k.bx
  have by' := iff k.by'
  have cy := iff k.cy
  have cz := iff k.cz
  have dz := iff k.dz
  have dw := iff k.dw
  change u ∈ H ∧ v ∈ H
  simp only [K,rim,mem_insert,mem_singleton] at hk
  have b1 := bj.trans uj.symm
  have y1 := by'.symm.trans b1
  have c1 := cy.trans y1
  have z1 := cz.symm.trans c1
  have d1 := dz.trans z1
  have w1 := dw.symm.trans d1
  have u1 : u ∈ H := by
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact l
    · exact b1.mp l
    · exact c1.mp l
    · exact d1.mp l
    · exact uj.mpr l
    · exact y1.mp l
    · exact z1.mp l
    exact w1.mp l
  exact ⟨u1,uj.mp u1⟩

theorem Fan.highs (f : Fan A o a b c d x y z w) :
    HH A o u ↔ u = a ∨ u = b ∨ u = c ∨ u = d := by
  constructor
  · rintro ⟨v,r⟩
    have m := (f.contains q r).1
    simp only [rim,mem_insert,mem_singleton] at m
    rcases m with h|h|h|h|h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    all_goals have t := r.db; rw [h] at t; have := f.ax.dx; have := f.cy.dx
              have := f.cz.dx; have := f.dw.dx; omega
  rintro (rfl|rfl|rfl|rfl)
  · exact ⟨_,f.ax⟩
  · exact ⟨_,f.bx⟩
  · exact ⟨_,f.cy⟩
  exact ⟨_,f.dw⟩

theorem Fan.lows (f : Fan A o a b c d x y z w) :
    HL A o u ↔ u = x ∨ u = y ∨ u = z ∨ u = w := by
  constructor
  · rintro ⟨v,r⟩
    have m := (f.contains q r).2
    simp only [rim,mem_insert,mem_singleton] at m
    rcases m with h|h|h|h|h
    all_goals try exact h
    all_goals have t := r.dx; rw [h] at t; have := f.ax.db; have := f.cy.db
              have := f.bx.db; have := f.dw.db; omega
  rintro (rfl|rfl|rfl|rfl)
  · exact ⟨_,f.ax⟩
  · exact ⟨_,f.cy⟩
  · exact ⟨_,f.cz⟩
  exact ⟨_,f.dw⟩

end

/-! The four active high neighbors occur in opposite pairs having
identical active high neighborhoods. -/
section

def Mate (A : M) (u v : V) := u ≠ v ∧ ∀ z, HH A u z ↔ HH A v z

variable {A : M} {o a b c d x y z w r s u v p : V}

theorem Mate.flip (m : Mate A a b) : Mate A b a :=
  ⟨m.1.symm,fun z => (m.2 z).symm⟩

noncomputable def highSet (A : M) (o : V) : Finset V := by
  classical
  exact univ.filter (HH A o)

noncomputable def lowSet (A : M) (o : V) : Finset V := by
  classical
  exact univ.filter (HL A o)

@[simp] theorem in_high : a ∈ highSet A o ↔ HH A o a := by simp [highSet]
@[simp] theorem in_low : a ∈ lowSet A o ↔ HL A o a := by simp [lowSet]

variable (q : Quiet A)
include q

theorem Active.sizes (t : Active A o a x) :
    (highSet A o).card = 4 ∧ (lowSet A o).card = 4 := by
  obtain ⟨b,c,d,y,z,w,f⟩ := t.fan q
  have h : highSet A o = {a,b,c,d} := by ext; simp only [in_high,f.highs q,mem_insert,mem_singleton]
  have l : lowSet A o = {x,y,z,w} := by ext; simp only [in_low,f.lows q,mem_insert,mem_singleton]
  rw [h,l]
  simp [card_insert_of_notMem,f.ab,f.ac,f.ad,f.bc,f.bd,f.cd,f.xy,f.xz,f.xw,f.yz,f.yw,f.zw]

theorem Fan.unique (f : Fan A o a b c d x y z w) (u : HH A a r) (v : HH A b r)
    (ne : r ≠ o) : ∀ s, HH A a s → HH A b s → s ≠ o → s = r := by
  obtain ⟨i,j,k,l,m,n,g⟩ := (f.ax.reverse q.h).fan q
  have aux (s : V) (as' : HH A a s) (bs : HH A b s) (so : s ≠ o) : s = j := by
    rcases (g.highs q).mp as' with e|e|e|e
    · exact False.elim (so e)
    · subst s
      have t := f.ax.clean q f.bx f.ab.symm g.ab.symm (red_ne q.h g.bx.bx.1) g.bx.ab.1 bs.data.1.1
      have := rev q.h g.bx.bx.1
      omega
    · exact e
    subst s
    have nw : n = w := (f.highEnds q g.aw.bx.1 g.aw.ax.1).resolve_left g.xw.symm
    subst n
    have t := upper.after q (o:=o) (a:=w) (b:=a) (c:=x) (x:=b)
      (.inr f.aw) (.inl f.ax) (.inr f.bx) f.xw.symm f.ab g.ad.symm g.dw.bx.1 (rev q.h g.dw.ab.1)
    have := rev q.h bs.data.1.1
    omega
  exact fun s as' bs so => (aux s as' bs so).trans (aux r u v ne).symm

theorem Fan.fourth (f : Fan A o a b c d x y z w) :
    ∃ v, v ≠ o ∧ HH A a v ∧ HH A b v ∧ HH A d v := by
  obtain ⟨i,j,k,l,m,n,g⟩ := (f.ax.reverse q.h).fan q
  have nw : n = w := (f.highEnds q g.aw.bx.1 g.aw.ax.1).resolve_left g.xw.symm
  subst n
  have bj := g.double q f.ab.symm (rev q.h f.bx.ab.1) f.bx.bx.1
  have dj := g.flip.double q f.ad.symm (rev q.h f.dw.ab.1) f.dw.bx.1
  exact ⟨j,g.ac.symm,⟨_,g.cy⟩,⟨_,bj⟩,⟨_,dj⟩⟩

theorem Fan.mate (f : Fan A o a b c d x y z w) (u : HH A a r) (v : HH A b r)
    (ne : r ≠ o) : Mate A o r := by
  obtain ⟨i,ni,ai,bi,di⟩ := f.fourth q
  have e := f.unique q u v ne i ai bi ni
  subst i
  obtain ⟨j,nj,bj,cj,aj⟩ := f.turn.fourth q
  have e := f.unique q u v ne j aj bj nj
  subst j
  have sub : highSet A o ⊆ highSet A r := by
    intro h m
    rw [in_high] at m ⊢
    rcases (f.highs q).mp m with rfl|rfl|rfl|rfl
    · exact u.flip q
    · exact v.flip q
    · exact cj.flip q
    exact di.flip q
  have co := (f.ax.sizes q).1
  have cr := ((u.flip q).choose_spec.sizes q).1
  have eq := eq_of_subset_of_card_le sub (by omega)
  exact ⟨ne.symm,fun z => by rw [←in_high,←in_high,eq]⟩

theorem Fan.opposite (f : Fan A o a b c d x y z w) : Mate A a c := by
  obtain ⟨i,j,k,l,m,n,g⟩ := (f.ax.reverse q.h).fan q
  have v := f.double q g.ab.symm (rev q.h g.bx.ab.1) g.bx.bx.1
  exact g.mate q ⟨_,f.cy⟩ ⟨_,v⟩ f.ac.symm

theorem Mate.unique (m : Mate A a b) (t : Mate A a c) (r : HH A a o) : b = c := by
  obtain ⟨x,e⟩ := r
  obtain ⟨i,j,k,l,u,v,f⟩ := e.fan q
  have i1 : HH A a i := ⟨_,f.bx⟩
  exact f.unique q (((t.2 o).mp ⟨_,e⟩).flip q) (((t.2 i).mp i1).flip q)
    t.1.symm b (((m.2 o).mp ⟨_,e⟩).flip q) (((m.2 i).mp i1).flip q) m.1.symm

end

/-! A block consists of two high vertices with the same active high
neighbors. Its eight low neighbors are retained by passage to the next block. -/
section
variable {A : M} {o a b c d x y z w u v : V} (q : Quiet A)

structure Duo (A : M) where
  a : V
  b : V
  mate : Mate A a b
  active : ∃ o, HH A a o

namespace Duo

def has (p : Duo A) (u : V) := u=p.a ∨ u=p.b
noncomputable def crew (p : Duo A) := lowSet A p.a ∪ lowSet A p.b
def pick (p : Duo A) (x : V) := if A p.a x=1 then p.a else p.b

theorem taken (p : Duo A) (x : V) : p.has (p.pick x) := by unfold pick has; split <;> simp

theorem has_a (p : Duo A) : p.has p.a := Or.inl rfl
theorem has_b (p : Duo A) : p.has p.b := Or.inr rfl

theorem relate (p : Duo A) (h : p.has u) (t : V) : HH A u t ↔ HH A p.a t := by
  rcases h with rfl|rfl
  · rfl
  exact (p.mate.2 _).symm

theorem flip (p : Duo A) (h : p.has u) : u = p.a ∨ Mate A p.a u := by
  rcases h with h|rfl
  · exact .inl h
  exact .inr p.mate

theorem onCrew (p : Duo A) (h : p.has u) (l : HL A u x) : x ∈ p.crew := by
  simp only [crew,mem_union,in_low]
  rcases h with rfl|rfl
  · exact .inl l
  exact .inr l

end Duo

include q

theorem HL.side (e : HL A a x) (h : HH A a b) (bx : A b x = 1) : Active A a b x := by
  obtain ⟨o,g⟩ := e
  by_cases be : b=o
  · exact be.symm ▸ g
  exact (g.nextHigh q be (rev q.h h.data.1.1) bx).1

theorem duoAt (e : HH A a b) : ∃ p : Duo A, p.a = a := by
  obtain ⟨x,g⟩ := e
  obtain ⟨i,j,k,l,m,n,f⟩ := (g.reverse q.h).fan q
  exact ⟨⟨a,j,f.opposite q,⟨_,x,g⟩⟩,rfl⟩

theorem Mate.miss (m : Mate A a c) (l : HL A a x) : A c x = 0 := by
  obtain ⟨o,t⟩ := l
  obtain ⟨b,d,e,y,z,w,f⟩ := (t.reverse q.h).fan q
  have h := m.unique q (f.opposite q) (show HH A a o from ⟨x,t⟩)
  subst c
  exact (q.h.binary d x).resolve_right fun dx => (f.lowEnds q f.cy.ab.1 (rev q.h dx)).elim
    f.ac.symm f.bc.symm

namespace Duo

theorem separate (p : Duo A) : Disjoint (lowSet A p.a) (lowSet A p.b) := by
  apply disjoint_left.mpr
  intro x hx hy
  have := p.mate.miss q (in_low.mp hx)
  have := (in_low.mp hy).data.1.1
  omega

theorem cards (p : Duo A) : p.crew.card = 8 ∧ (lowSet A p.a).card = 4 ∧
    (lowSet A p.b).card = 4 := by
  obtain ⟨o,h⟩ := p.active
  have a := (h.choose_spec.sizes q).2
  have b := (((p.mate.2 o).mp h).choose_spec.sizes q).2
  exact ⟨by rw [crew,card_union_of_disjoint (p.separate q),a,b],a,b⟩

theorem chosen (p : Duo A) (mem : x ∈ p.crew) : HL A (p.pick x) x := by
  simp only [crew,mem_union,in_low] at mem
  unfold pick
  rcases mem with e|e
  · rw [ite_eq_left e.data.1.1]; exact e
  rw [ite_eq_right (by have := p.mate.flip.miss q e; omega)]
  exact e

theorem bit (p : Duo A) (mem : x ∈ p.crew) : A p.a x + A p.b x = 1 := by
  simp only [crew,mem_union,in_low] at mem
  rcases mem with e|e
  · rw [e.data.1.1,p.mate.miss q e]; decide
  rw [e.data.1.1,p.mate.flip.miss q e]; decide

theorem pick_iff (p : Duo A) (mem : x ∈ p.crew) (hu : p.has u) :
    p.pick x = u ↔ A u x = 1 := by
  constructor
  · rintro rfl
    exact (p.chosen q mem).data.1.1
  intro e
  rcases hu with rfl|rfl
  · exact ite_eq_left e
  exact ite_eq_right (by have := p.bit q mem; omega)

theorem adjacent (p r : Duo A) (link : HH A p.a r.a) (hp : p.has u) (hr : r.has v) :
    HH A u v :=
  (p.relate hp v).mpr (((r.relate hr p.a).mpr (link.flip q)).flip q)

theorem neighbor (r : Duo A) (link : HH A o r.a) : lowSet A o ⊆ r.crew := by
  obtain ⟨x,e⟩ := link
  obtain ⟨b,c,d,y,z,w,f⟩ := e.fan q
  have eq := (f.opposite q).unique q r.mate r.active.choose_spec
  subst c
  intro v hv
  rcases (f.lows q).mp (in_low.mp hv) with rfl|rfl|rfl|rfl
  · exact r.onCrew r.has_a ⟨_,f.ax.reverse q.h⟩
  · exact r.onCrew r.has_b ⟨_,f.cy.reverse q.h⟩
  · exact r.onCrew r.has_b ⟨_,f.cz.reverse q.h⟩
  exact r.onCrew r.has_a ⟨_,f.aw.reverse q.h⟩

theorem same (p r : Duo A) (link : HH A p.a r.a) : p.crew = r.crew := by
  exact eq_of_subset_of_card_le (union_subset (r.neighbor q link)
    (r.neighbor q ((p.mate.2 _).mp link))) (by rw [(p.cards q).1,(r.cards q).1])

theorem disjoint (p r : Duo A) (ne : p.a ≠ r.a) (px : HL A p.a x) (rx : HL A r.a x)
    (hp : p.has u) (hr : r.has v) : u ≠ v := by
  have l := p.mate.miss q px
  have k := r.mate.miss q rx
  have := px.data.1.1
  have := rx.data.1.1
  rcases hp with rfl|rfl <;> rcases hr with rfl|rfl
  · exact ne
  · intro e; rw [←e] at k; omega
  · intro e; rw [e] at l; omega
  intro e
  have m : Mate A p.b r.a := by rw [e]; exact r.mate.flip
  exact ne (p.mate.flip.unique q m (show HH A p.b p.active.choose from
    (p.mate.2 _).mp p.active.choose_spec))

end Duo
end

/-! The high neighbors of a low vertex lie on a circuit of blocks. -/
section

structure Strip (A : M) where
  x : V
  n : ℕ
  p : ℕ → Duo A
  ring : Circuit (lower A x) (fun i => (p i).a) n
  length : n ≤ 11

variable {A : M} {o a b c d x y z u v : V} (q : Quiet A)
include q

theorem Active.strip (t : Active A a b x) : Nonempty (Strip A) := by
  obtain ⟨f,n,_,_,r,le⟩ := (lowerLink q x).cycle q.h (a:=a) (b:=b) t
  have aux (i : ℕ) : ∃ p : Duo A, p.a = f i :=
    duoAt q (show HH A (f i) (f (i+1)) from ⟨x,r.edge i⟩)
  choose p hp using aux
  have h : (fun i => (p i).a) = f := funext hp
  exact ⟨⟨x,n,p,by rw [h]; exact r,by have := t.dx; omega⟩⟩

theorem Active.noBack (ab : Active A a b x) (ac : Active A a c x)
    (bc : b ≠ c) (xy : x ≠ y) (ay : A a y = 1) (by' : A b y = 1) :
    A c y = 0 ∧ ∀ d, d ≠ a → A c d = 1 → A d x = 1 → A d y = 0 := by
  obtain ⟨s,n,t,_,_,_,ex⟩ := ab.around q.h q.g q.no
  have cs := (onlyPages q.h ab.ax ab.ab.1 (rev q.h ab.bx.1) t.ab.1
    (rev q.h t.bx.1) n ac.ab.1 (rev q.h ac.bx.1)).resolve_left bc.symm
  subst s
  have z := ex y xy.symm ay by'
  refine ⟨rev q.h z.1,?_⟩
  intro d da cd dx
  apply (q.h.binary d y).resolve_right
  intro dy
  have m := (z.2 d (rev q.h dy) cd).resolve_left da
  have := (mem_blueNeighbors.mp (mem_inter.mp m).1).2
  have := rev q.h dx
  omega

namespace Strip

variable (s : Strip A)
omit q in
theorem atX (i : ℕ) : Active A (s.p i).a (s.p (i+1)).a s.x := s.ring.edge i
omit q in
theorem lowX (i : ℕ) : HL A (s.p i).a s.x := ⟨_,s.atX i⟩
omit q in
theorem edge (i : ℕ) : HH A (s.p i).a (s.p (i+1)).a := ⟨_,s.atX i⟩
omit q in
theorem skip (i : ℕ) : (s.p i).a ≠ (s.p (i+2)).a := s.ring.skip i

noncomputable def L (s : Strip A) := (s.p 0).crew
def bit (s : Strip A) (i : ℕ) (u : V) := A (s.p i).a u
def take (s : Strip A) (i : ℕ) (u : V) := (s.p i).pick u

theorem crew (i : ℕ) : (s.p i).crew = s.L := by
  induction i with
  | zero => rfl
  | succ i ih => exact ((s.p i).same q _ (s.edge i)).symm.trans ih

theorem cardL : s.L.card = 8 := ((s.p 0).cards q).1

omit q in
theorem xmem : s.x ∈ s.L := (s.p 0).onCrew (s.p 0).has_a (s.lowX 0)

omit q in
theorem first (i : ℕ) : s.bit i s.x = 1 := (s.atX i).ax.1

theorem hl (hx : x ∈ s.L) (i : ℕ) : HL A (s.take i x) x :=
  (s.p i).chosen q (by rw [s.crew q]; exact hx)

theorem degL (hx : x ∈ s.L) : deg A x = 11 := (s.hl q hx 0).data.2.2

theorem lowEdge (hx : x ∈ s.L) (i : ℕ) : Active A (s.take i x) (s.take (i+1) x) x :=
  (s.hl q hx i).side q ((s.p i).adjacent q _ (s.edge i)
    ((s.p i).taken x) ((s.p (i+1)).taken x)) (s.hl q hx _).data.1.1

theorem notBack (x : V) (i : ℕ) : s.take i x ≠ s.take (i+2) x :=
  (s.p i).disjoint q _ (s.skip i) (s.lowX i) (s.lowX (i+2))
    ((s.p i).taken x) ((s.p (i+2)).taken x)

theorem binary (i : ℕ) (x : V) : s.bit i x = 0 ∨ s.bit i x = 1 := q.h.binary _ _

omit q in
theorem sameTake {n : ℕ} (e : s.bit n x = s.bit n y) : s.take n x = s.take n y := by
  unfold take Duo.pick
  unfold bit at e
  rw [e]

theorem exclude (hx : x ∈ s.L) (hy : y ∈ s.L) (ne : x ≠ y) (i : ℕ)
    (a : s.bit i x = s.bit i y) (b : s.bit (i+1) x = s.bit (i+1) y) :
    s.bit (i+2) x ≠ s.bit (i+2) y ∧ s.bit (i+3) x ≠ s.bit (i+3) y := by
  have red (j : ℕ) (n : s.bit j x = s.bit j y) : A (s.take j x) y = 1 := by
    rw [s.sameTake n]
    exact (s.hl q hy j).data.1.1
  have r := ((s.lowEdge q hx i).reverse q.h).noBack q (s.lowEdge q hx (i+1))
    (s.notBack q x i) ne (red _ b) (red _ a)
  exact ⟨fun e => absurd (red _ e) (by rw [r.1]; decide),
    fun e => absurd (red _ e) (by rw [r.2 _ (s.notBack q x (i+1)).symm
      (s.lowEdge q hx (i+2)).ab.1 (s.hl q hx (i+3)).data.1.1]; decide)⟩

theorem back (hx : x ∈ s.L) (hy : y ∈ s.L) (ne : x ≠ y) (i : ℕ)
    (a : s.bit (i+2) x = s.bit (i+2) y) (b : s.bit (i+3) x = s.bit (i+3) y) :
    s.bit i x ≠ s.bit i y ∧ s.bit (i+1) x ≠ s.bit (i+1) y := by
  have red (j : ℕ) (n : s.bit j x = s.bit j y) : A (s.take j x) y = 1 := by
    rw [s.sameTake n]
    exact (s.hl q hy j).data.1.1
  have r := (s.lowEdge q hx (i+2)).noBack q ((s.lowEdge q hx (i+1)).reverse q.h)
    (s.notBack q x (i+1)).symm ne (red _ a) (red _ b)
  exact ⟨fun e => absurd (red _ e) (by rw [r.2 _ (s.notBack q x i)
      (rev q.h (s.lowEdge q hx i).ab.1) (s.hl q hx i).data.1.1]; decide),
    fun e => absurd (red _ e) (by rw [r.1]; decide)⟩

end Strip
end

/-! Three consecutive choices label the eight lows bijectively. The
fourth is forced by parity, giving period four. -/
namespace Strip
variable {A : M} {x y : V} (q : Quiet A) (s : Strip A)

def tag (s : Strip A) (i : ℕ) (x : V) : ℕ :=
  (s.bit i x + 2*s.bit (i+1) x + 4*s.bit (i+2) x).toNat

include q

theorem limit (i : ℕ) (x : V) : s.tag i x < 8 := by
  unfold tag
  have := s.binary q i x
  have := s.binary q (i+1) x
  have := s.binary q (i+2) x
  omega

theorem unique (i : ℕ) (hx : x ∈ s.L) (hy : y ∈ s.L)
    (e : s.tag i x = s.tag i y) : x = y := by
  unfold tag at e
  have := s.binary q i x
  have := s.binary q (i+1) x
  have := s.binary q (i+2) x
  have := s.binary q i y
  have := s.binary q (i+1) y
  have := s.binary q (i+2) y
  by_contra ne
  exact (s.exclude q hx hy ne i (by omega) (by omega)).1 (by omega)

theorem tags (i : ℕ) : s.L.image (s.tag i) = range 8 := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro k hk
    obtain ⟨x,_,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (s.limit q i x)
  rw [card_range,card_image_of_injOn (fun _ hx _ hy => s.unique q i hx hy),s.cardL q]

theorem prescribed (i : ℕ) (a b c : ℤ)
    (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) (hc : c=0 ∨ c=1) :
    ∃ x ∈ s.L, s.bit i x = a ∧ s.bit (i+1) x = b ∧ s.bit (i+2) x = c := by
  have h : (a+2*b+4*c).toNat ∈ range 8 := mem_range.mpr (by omega)
  rw [←s.tags q i] at h
  obtain ⟨x,hx,e⟩ := mem_image.mp h
  have := s.binary q i x
  have := s.binary q (i+1) x
  have := s.binary q (i+2) x
  unfold tag at e
  exact ⟨x,hx,by omega⟩

theorem even4 (i : ℕ) (hx : x ∈ s.L) :
    2 ∣ s.bit i x + s.bit (i+1) x + s.bit (i+2) x + s.bit (i+3) x := by
  obtain ⟨u,hu,u0,u1,u2⟩ := s.prescribed q i _ 1 1 (s.binary q i x) (.inr rfl) (.inr rfl)
  obtain ⟨v,hv,v0,v1,v2⟩ := s.prescribed q i _ _ 1 (s.binary q i x)
    (s.binary q (i+1) x) (.inr rfl)
  have vary {a b : V} (ha : a ∈ s.L) (hb : b ∈ s.L)
      (one : (s.bit i a=s.bit i b ∧ s.bit (i+1) a=s.bit (i+1) b) ∨
        (s.bit i a=s.bit i b ∧ s.bit (i+2) a=s.bit (i+2) b) ∨
        (s.bit (i+1) a=s.bit (i+1) b ∧ s.bit (i+2) a=s.bit (i+2) b)) (ne : a ≠ b) :
      s.bit (i+3) a ≠ s.bit (i+3) b := by
    intro e
    rcases one with t|t|t
    · exact (s.exclude q ha hb ne i t.1 t.2).2 e
    · exact (s.back q ha hb ne i t.2 e).1 t.1
    exact (s.back q ha hb ne i t.2 e).2 t.1
  have t0 := s.first i
  have t1 := s.first (i+1)
  have t2 := s.first (i+2)
  have t3 := s.first (i+3)
  have au : 2 ∣ s.bit i u + s.bit (i+3) u := by
    by_cases e : u=s.x
    · rw [e,t0,t3]; decide
    have w := vary hu s.xmem (.inr (.inr ⟨u1.trans t1.symm,u2.trans t2.symm⟩)) e
    have r := (s.exclude q hu s.xmem e (i+1) (u1.trans t1.symm) (u2.trans t2.symm)).1
    have l : s.bit i u ≠ s.bit i s.x := fun eq =>
      e (s.unique q i hu s.xmem (by simp [tag,eq,t1,t2,u1,u2]))
    have := s.binary q i u
    have := s.binary q (i+3) u
    omega
  have av : 2 ∣ s.bit (i+1) v + s.bit (i+3) v - 1 - s.bit (i+3) u := by
    by_cases e : v=u
    · rw [e,u1]; omega
    have w := vary hv hu (.inr (.inl ⟨v0.trans u0.symm,v2.trans u2.symm⟩)) e
    have l : s.bit (i+1) v ≠ s.bit (i+1) u := fun eq =>
      e (s.unique q i hv hu (by simp [tag,v0,u0,eq,v2,u2]))
    have := s.binary q (i+1) v
    have := s.binary q (i+3) u
    have := s.binary q (i+3) v
    omega
  have ax : 2 ∣ s.bit (i+2) x + s.bit (i+3) x - 1 - s.bit (i+3) v := by
    by_cases e : x=v
    · rw [e,v2]; omega
    have w := s.exclude q hx hv e i v0.symm v1.symm
    have := s.binary q (i+2) x
    have := s.binary q (i+3) v
    have := s.binary q (i+3) x
    omega
  omega

theorem repeat4 (i : ℕ) (hx : x ∈ s.L) : s.bit (i+4) x = s.bit i x := by
  have h := s.even4 q i hx
  have l : 2 ∣ s.bit (i+1) x + s.bit (i+2) x + s.bit (i+3) x + s.bit (i+4) x :=
    s.even4 q (i+1) hx
  have := s.binary q (i+4) x
  have := s.binary q i x
  omega

end Strip

/-! Eight blocks, with equal low incidences repeated four apart. -/
namespace Strip

variable {A : M} {u v x y : V} (q : Quiet A) (s : Strip A)
include q

theorem bitMod (m : u ∈ s.L) (i : ℕ) : s.bit i u = s.bit (i%4) u := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases h : i < 4
    · rw [Nat.mod_eq_of_lt h]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ i by omega)
    rw [Nat.add_comm 4,s.repeat4 q j m,ih j (by omega)]
    rw [show (j+4)%4 = j%4 by omega]

theorem probes : ∃ u ∈ s.L, ∃ v ∈ s.L,
    ∀ i, s.bit i u = ↑(i%4/2) ∧ s.bit i v = ↑(i%2) := by
  obtain ⟨u,hu,a,b,c⟩ := s.prescribed q 0 0 0 1 (.inl rfl) (.inl rfl) (.inr rfl)
  obtain ⟨v,hv,e,g,k⟩ := s.prescribed q 0 0 1 0 (.inl rfl) (.inr rfl) (.inl rfl)
  have u3 : s.bit 3 u = 1 := by
    have := s.even4 q 0 hu
    have := s.binary q 3 u
    norm_num at *
    omega
  have v3 : s.bit 3 v = 1 := by
    have := s.even4 q 0 hv
    have := s.binary q 3 v
    norm_num at *
    omega
  refine ⟨u,hu,v,hv,fun i => ?_⟩
  rw [s.bitMod q hu i,s.bitMod q hv i]
  norm_num at b c g k
  rcases show i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=3 by omega with h|h|h|h <;>
    rw [h] <;> omega

theorem eight : s.n = 8 := by
  obtain ⟨u,_,v,_,pr⟩ := s.probes q
  have boot : (s.p s.n).a = (s.p 0).a := by simpa using s.ring.periodic 0
  have h1 := pr s.n
  have h2 := pr 0
  unfold bit at h1 h2
  rw [boot] at h1
  have h := s.ring.long
  have k := s.length
  suffices s.n ≠ 4 by omega
  intro n
  have ab := s.atX 0
  have da := s.atX 3
  rw [show 3+1=4 by rfl,←n,boot] at da
  have ac : (s.p 2).a ≠ (s.p 0).a := (s.skip 0).symm
  have t := ab.clean q (da.reverse q.h) (s.skip 1).symm ac
    (red_ne q.h (s.atX 2).ax.1) (s.atX 1).ab.1 (rev q.h (s.atX 2).ab.1)
  have r : A s.x (s.p 2).a = 1 := rev q.h (s.atX 2).ax.1
  omega

theorem shift (i : ℕ) : (s.p (i+8)).a = (s.p i).a := by
  rw [←s.eight q]
  exact s.ring.periodic i

theorem separate {i j : ℕ} (hi : i < 8) (hj : j < 8) (ne : i ≠ j)
    (hu : (s.p i).has u) (hv : (s.p j).has v) : u ≠ v := by
  apply (s.p i).disjoint q (s.p j) _ (s.lowX i) (s.lowX j) hu hv
  intro e
  exact ne (s.ring.distinct (by rw [s.eight q]; exact hi) (by rw [s.eight q]; exact hj) e)

theorem bits_both (i : ℕ) (m : u ∈ s.L) :
    A (s.p i).a u + A (s.p i).b u = 1 := (s.p i).bit q (by rw [s.crew q]; exact m)

theorem distinct_mod {i j : ℕ} (hi : (s.p i).has u) (hj : (s.p j).has v)
    (e : ∀ x ∈ s.L, A u x = A v x) : i%4 = j%4 := by
  obtain ⟨r,hr,t,ht,p⟩ := s.probes q
  have xi : A (s.p i).a s.x = 1 := s.first i
  have xj : A (s.p j).a s.x = 1 := s.first j
  have a := e s.x s.xmem
  have b := e r hr
  have c := e t ht
  have pi := p i
  have pj := p j
  unfold bit at pi pj
  have := s.bits_both q i s.xmem
  have := s.bits_both q j s.xmem
  have := s.bits_both q i hr
  have := s.bits_both q j hr
  have := s.bits_both q i ht
  have := s.bits_both q j ht
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> omega

end Strip

end LeapsInBounds.Proofs.B315
