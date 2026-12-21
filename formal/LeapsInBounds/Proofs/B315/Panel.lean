module

public import LeapsInBounds.Proofs.B315.Ground

@[expose] public section

namespace LeapsInBounds.Proofs.B315
open Finset LeapsInBounds.Proofs.BookRamseyWeighted
open Edge
set_option maxHeartbeats 2500000

/-! A saturated all-high triangle, its three opposite pages, and its four missed vertices. -/
section
structure Law (A : M) : Prop where
  h : Avoid A
  g : Range A

variable {A : M} {o x y z X Y Z r s u v w a b c d e i j k : V} (q : Law A)

structure Panel (A : M) (x y z X Y Z : V) : Prop where
  dx : deg A x = 12
  dy : deg A y = 12
  dz : deg A z = 12
  l : Ridge A y z x X
  m : Ridge A z x y Y
  r : Ridge A x y z Z

def blank (A : M) (x y z : V) := univ.filter (fun v => A x v=0 ∧ A y v=0 ∧ A z v=0)

theorem memBlank : v ∈ blank A x y z ↔ A x v=0 ∧ A y v=0 ∧ A z v=0 := by simp [blank]

theorem Panel.turn (p : Panel A x y z X Y Z) : Panel A y z x Y Z X :=
  ⟨p.dy,p.dz,p.dx,p.m,p.r,p.l⟩

theorem Panel.flip (q : Law A) (p : Panel A x y z X Y Z) : Panel A x z y X Z Y :=
  ⟨p.dx,p.dz,p.dy,p.l.reverse q.h,p.r.reverse q.h,p.m.reverse q.h⟩

theorem Panel.gap (p : Panel A x y z X Y Z) (g : v ∈ blank A x y z) :
    A X v=1 ∧ A Y v=1 ∧ A Z v=1 := by
  obtain ⟨a,b,c⟩ := memBlank.mp g
  exact ⟨p.l.cover v b c a,p.m.cover v c a b,p.r.cover v a b c⟩

include q

theorem panel (t : Tile A) : ∃ x y z X Y Z, Panel A x y z X Y Z := by
  obtain ⟨x,y,z,xy,xz,yz,dx,dy,dz⟩ := t
  obtain ⟨Z,r⟩ := ridgeOfThree q.h q.g.low xy xz yz (by omega) (by omega)
  obtain ⟨X,l⟩ := ridgeOfThree q.h q.g.low r.bx (rev q.h xy.1) (rev q.h xz) (by omega) (by omega)
  obtain ⟨Y,m⟩ := ridgeOfThree q.h q.g.low (flipFull q.h r.ax) (rev q.h yz) xy.1 (by omega) (by omega)
  exact ⟨x,y,z,X,Y,Z,dx,dy,dz,l,m,r⟩

namespace Panel
variable (p : Panel A x y z X Y Z)
include p

theorem four : (blank A x y z).card = 4 := by
  have eq : blank A x y z = Hole A x y z := by
    ext v
    simp only [memBlank,Hole,mem_inter,mem_blueNeighbors,mem_blueCommon]
    constructor
    · rintro ⟨a,b,c⟩
      have xv : x ≠ v := by rintro rfl; have := p.l.ax.1; omega
      have yv : y ≠ v := by rintro rfl; have := p.r.ab.1; omega
      have zv : z ≠ v := by rintro rfl; have := p.r.ax.1; omega
      exact ⟨⟨zv,c⟩,⟨xv,a⟩,⟨yv,b⟩⟩
    exact fun f => ⟨f.2.1.2,f.2.2.2,f.1.2⟩
  rw [eq]
  have := (p.r.swap q.h).holes q.h
  have := p.dz
  omega

theorem capDeg : 11 ≤ deg A X ∧ deg A X ≤ 12 := by
  have := full_sum q.h q.g.low p.l.ay
  have := p.dy
  exact ⟨(p.l.swap q.h).pageLower q.h q.g p.dy,by omega⟩

theorem shared : insert z (blank A x y z) ⊆ redCommon A X Y := by
  apply insert_subset (mem_redCommon.mpr ⟨rev q.h p.l.by'.1,rev q.h p.m.ay.1⟩)
  exact fun _ hu => mem_redCommon.mpr ⟨(p.gap hu).1,(p.gap hu).2.1⟩

omit q in
theorem outside : z ∉ blank A x y z := fun h => by
  have := (memBlank.mp h).1
  have := p.r.ax.1
  omega

theorem joint : X ≠ Y ∧ A X Y = 0 ∧ 5 ≤ common A X Y ∧
    common A X Y ≤ deg A X + deg A Y - 18 ∧ 23 ≤ deg A X + deg A Y := by
  have ne : X ≠ Y := by rintro rfl; have := p.l.blue; have := p.m.by'.1; omega
  have := card_le_card (p.shared q)
  rw [card_insert_of_notMem p.outside,p.four q] at this
  have := card_redCommon q.h X Y
  have bl := (q.h.binary X Y).resolve_right (fun e => by have := q.h.red_cap _ _ e; omega)
  have m := blueBound q.h ne bl
  exact ⟨ne,bl,by omega,m,by omega⟩

theorem apart : A X Y=0 := (p.joint q).2.1

theorem extra (ne : v ≠ z) (out : v ∉ blank A x y z)
    (a : A X v = 1) (b : A Y v = 1) :
    deg A X = 12 ∧ deg A Y = 12 ∧ common A X Y = 6 ∧
    ∀ w, A X w = 1 → A Y w = 1 → w=v ∨ w=z ∨ w ∈ blank A x y z := by
  have sub := insert_subset (mem_redCommon.mpr ⟨a,b⟩) (p.shared q)
  have nn : v ∉ insert z (blank A x y z) := by simp [ne,out]
  have le := card_le_card sub
  have card : (insert v (insert z (blank A x y z))).card = 6 := by
    rw [card_insert_of_notMem nn,card_insert_of_notMem p.outside,p.four q]
  have := p.capDeg q
  have := p.turn.capDeg q
  have := p.joint q
  have := card_redCommon q.h X Y
  have eq := eq_of_subset_of_card_le sub (by omega)
  refine ⟨by omega,by omega,by omega,fun w xw yw => ?_⟩
  have h := mem_redCommon.mpr ⟨xw,yw⟩
  rwa [←eq,mem_insert,mem_insert] at h

theorem independent (a : u ∈ blank A x y z) (b : v ∈ blank A x y z) : A u v = 0 := by
  apply (q.h.binary _ _).resolve_right
  intro e
  obtain ⟨d,f,g⟩ := p.gap a
  obtain ⟨h,i,j⟩ := p.gap b
  have := (onlyPages q.h (fullOfPages q.h e (rev q.h d) (rev q.h h)
    (rev q.h f) (rev q.h i) (p.joint q).1) (rev q.h d) (rev q.h h) (rev q.h f)
    (rev q.h i) (p.joint q).1 (rev q.h g) (rev q.h j))
  exact this.elim (p.turn.turn.joint q).1 (p.turn.joint q).1.symm

end Panel

end

/-! Equality on a degree-sum 24 spine. Five high spokes cannot form a cycle. -/
section
variable {A : M} {o x y z X Y Z r s u v w a b c d e i j k : V} (q : Law A)

include q
theorem Ridge.clean (g : Ridge A o b a c) (no : w ≠ o) (nb : w ≠ b)
    (aw : A a w=1) (cw : A c w=1) : A b w=0 := by
  let L (v : V) := A o v + A b v - A o v*A b v + (A a v + A c v - A a v*A c v) +
    (if v=o then (1:ℤ) else 0) + (if v=b then (1:ℤ) else 0)
  let R (v : V) := 1 + A o v*A a v + A b v*A a v + A o v*A c v + A b v*A c v
  have point (v : V) : L v ≤ R v := by
    by_cases vo : v=o
    · subst v
      norm_num [L,R,q.h.loopless,rev q.h g.ab.1,rev q.h g.ax.1,rev q.h g.ay.1,red_ne q.h g.ab.1]
    by_cases vb : v=b
    · subst v
      norm_num [L,R,q.h.loopless,g.ab.1,rev q.h g.bx.1,rev q.h g.by'.1,vo]
    rcases q.h.binary o v with f|f <;> rcases q.h.binary b v with h|h <;>
      rcases q.h.binary a v with i|i <;> rcases q.h.binary c v with j|j <;>
        norm_num [L,R,f,h,i,j,vo,vb]
  have sum : ∑ v, L v = ∑ v, R v := by
    have row (x : V) : ∑ v, A x v = deg A x := rfl
    simp only [L,R,sum_add_distrib,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,←cross q.h,row]
    rw [g.sum,g.ab.2,g.eq,g.ax.2,g.bx.2,g.ay.2,g.by'.2]
    omega
  have t := (sum_eq_sum_iff_of_le (s:=univ) (fun v _ => point v)).mp sum w (mem_univ w)
  apply (q.h.binary _ _).resolve_right
  intro bw
  norm_num [L,R,no,nb,aw,cw,bw] at t
  have := q.h.binary o w
  omega

theorem Ridge.row (g : Ridge A o b a c) (ow : A o w=0) (wo : w≠o) :
    1 ≤ A a w + A b w + A c w ∧ A a w + A b w + A c w ≤ 2 := by
  have wb : w≠b := by rintro rfl; have := g.ab.1; omega
  have h := g.clean q (w:=w) wo wb
  have k := g.cover w ow
  have := q.h.binary a w
  have := q.h.binary b w
  have := q.h.binary c w
  omega

theorem Ridge.noLink (g : Ridge A o b a c) (ow : A o w=1) :
    A a w * A b w = 0 := by
  rcases q.h.binary b w with f|f
  · exact mul_eq_zero_of_right _ f
  rcases onlyPages q.h g.ab g.ax.1 g.bx.1 g.ay.1 g.by'.1 g.ne ow f with rfl|rfl
  · rw [q.h.loopless,zero_mul]
  rw [g.blue,zero_mul]

omit q in
theorem ring5count (a b c d e : ℤ)
    (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) (hc : c=0 ∨ c=1) (hd : d=0 ∨ d=1)
    (he : e=0 ∨ e=1) (p : 1 ≤ a+b+c ∧ a+b+c ≤ 2) (r : 1 ≤ b+c+d ∧ b+c+d ≤ 2)
    (s : 1 ≤ c+d+e ∧ c+d+e ≤ 2) (t : 1 ≤ d+e+a ∧ d+e+a ≤ 2)
    (u : 1 ≤ e+a+b ∧ e+a+b ≤ 2) :
    2 ≤ a+b+c+d+e-(a*b+b*c+c*d+d*e+e*a) := by
  rcases ha with h|h <;> rcases hb with g|g <;> rcases hc with i|i <;>
    rcases hd with j|j <;> rcases he with k|k <;> rw [h,g,i,j,k] <;> norm_num <;> omega

theorem noFive (h : deg A o=12) (p : Ridge A o b a c) (r : Ridge A o c b d)
    (s : Ridge A o d c e) (t : Ridge A o e d a) (u : Ridge A o a e b) : False := by
  let L (v : V) := 2 * (1 - A o v - (if v=o then (1:ℤ) else 0)) +
    (A o v*A a v + A o v*A b v + A o v*A c v + A o v*A d v + A o v*A e v)
  let R (v : V) := A a v + A b v + A c v + A d v + A e v -
    (A a v*A b v + A b v*A c v + A c v*A d v + A d v*A e v + A e v*A a v)
  have le (v : V) : L v ≤ R v := by
    by_cases vo : v=o
    · subst v
      norm_num [L,R,q.h.loopless,rev q.h p.ax.1,rev q.h p.ab.1,rev q.h r.ab.1,
        rev q.h s.ab.1,rev q.h t.ab.1]
    rcases q.h.binary o v with f|f
    · simpa [L,R,f,vo] using ring5count _ _ _ _ _ (q.h.binary a v) (q.h.binary b v)
        (q.h.binary c v) (q.h.binary d v) (q.h.binary e v) (p.row q f vo) (r.row q f vo)
        (s.row q f vo) (t.row q f vo) (u.row q f vo)
    simp only [L,R,p.noLink q f,r.noLink q f,s.noLink q f,t.noLink q f,u.noLink q f]
    simp [f,vo]
  have m := sum_le_sum (s:=univ) fun v _ => le v
  have row (x : V) : ∑ v, A x v = deg A x := rfl
  simp only [L,R,sum_add_distrib,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,←cross q.h,row,←mul_sum] at m
  have := p.sum
  have := r.sum
  have := s.sum
  have := t.sum
  have := u.sum
  rw [u.ab.2,p.ab.2,r.ab.2,s.ab.2,t.ab.2,u.by'.2,p.by'.2,r.by'.2,s.by'.2,t.by'.2] at m
  omega

end

/-! In a panel, adjacent high pages give another panel. The two tips at one root cannot coincide. -/
section
variable {A : M} {o x y z X Y Z r s u v w a b c d e i j k : V} (q : Law A)

include q

theorem lawRidge (e : Full A x y) (dx : deg A x=12) (dy : deg A y=12)
    (dz : deg A z=12) (xz : A x z=1) (yz : A y z=1) (xv : A x v=1) (yv : A y v=1)
    (n : z ≠ v) : Ridge A x y z v := by
  obtain ⟨w,g⟩ := ridgeOfThree q.h q.g.low e xz yz (by omega) (by omega)
  have h := (onlyPages q.h e xz yz g.ay.1 g.by'.1 g.ne xv yv).resolve_left n.symm
  subst v
  exact g

namespace Panel
variable (p : Panel A x y z X Y Z)
include p

theorem hop (dy : deg A Y=12) (n : z ≠ r)
    (xr : A x r=1) (Yr : A Y r=1) : ∃ s, Panel A x Y z s y r := by
  obtain ⟨s,h⟩ := ridgeOfThree q.h q.g.low (flipFull q.h p.m.ay)
    (rev q.h p.m.by'.1) p.m.ab.1 (by have := p.dz; omega) (by rw [p.dx]; decide)
  exact ⟨s,p.dx,dy,p.dz,h,p.m.swap q.h,
    lawRidge q p.m.by' p.dx dy p.dz p.r.ax.1 (rev q.h p.m.ay.1) xr Yr n⟩

theorem go (dy : deg A Y=12) : ∃ r s, Panel A x Y z s y r := by
  obtain ⟨r,n,xr,Yr,_⟩ := otherPage q.h p.m.by' p.r.ax.1 (rev q.h p.m.ay.1)
  exact ⟨r,p.hop q dy n xr Yr⟩

theorem left (dx : deg A X=12) : ∃ r s, Panel A X y z x s r := by
  obtain ⟨r,s,t⟩ := p.turn.turn.go q dx
  exact ⟨s,r,t.turn⟩

theorem noSame (n : z ≠ r) (xr : A x r=1) (Yr : A Y r=1) : A Z r=0 := by
  apply (q.h.binary _ _).resolve_right
  intro Zr
  obtain ⟨dY,dZ,_,_⟩ := p.turn.extra q (red_ne q.h xr).symm
    (by intro h; have := (memBlank.mp h).2.2; omega) Yr Zr
  obtain ⟨s,t⟩ := p.hop q dY n xr Yr
  have yr := t.m.blue
  have ny : y ≠ r := by rintro rfl; have := rev q.h p.m.blue; omega
  obtain ⟨u,k⟩ := (p.flip q).hop q dZ ny xr Zr
  obtain ⟨_,dr,_,_⟩ := t.turn.extra q (red_ne q.h p.r.ay.1).symm
    (by intro h; have := (memBlank.mp h).2.2; have := p.r.ay.1; omega)
    p.r.by'.1 (rev q.h Zr)
  exact noFive q p.dx (p.m.reverse q.h) t.r
    (lawRidge q t.r.ay p.dx dr dY t.r.ab.1 (rev q.h Yr) p.r.ay.1
      (rev q.h Zr) (p.turn.joint q).1)
    (k.r.swap q.h) (p.r.swap q.h)

theorem off (t : Panel A x Y z s y r) :
    A x r=1 ∧ A y r=0 ∧ A z r=0 ∧ A Y r=1 ∧ A Z r=0 := by
  exact ⟨t.r.ay.1,t.turn.apart q,t.r.blue,t.r.by'.1,p.noSame q t.r.ne t.r.ay.1 t.r.by'.1⟩

end Panel

end

/-! Inclusion-exclusion on the three roots. Count the neighbors a vertex has among the misses. -/
section
variable {A : M} {o x y z X Y Z r s u v w a b c d e i j k : V} (q : Law A)

include q

theorem Ridge.sumPair (g : Ridge A x y z w) (f : V → ℤ) :
    (∑ t, f t * (A x t*A y t)) = f z + f w := by
  have eq : ({z,w} : Finset V).sum f = ∑ t, f t * (A x t*A y t) := by
    let F (t : V) := f t * (A x t*A y t)
    apply Eq.trans (b:=({z,w} : Finset V).sum F)
    · apply sum_congr rfl
      intro t ht
      rcases mem_insert.mp ht with rfl|m
      · simp [F,g.ax.1,g.bx.1]
      rw [mem_singleton.mp m]
      simp [F,g.ay.1,g.by'.1]
    apply sum_subset (subset_univ _)
    intro t _ n
    rcases q.h.binary x t with a|a <;> rcases q.h.binary y t with b|b <;>
      simp [a,b]
    rw [mem_insert,mem_singleton] at n
    exact False.elim (n (onlyPages q.h g.ab g.ax.1 g.bx.1 g.ay.1 g.by'.1 g.ne a b))
  rw [←eq,sum_pair g.ne]

namespace Panel
variable (p : Panel A x y z X Y Z)
include p

theorem count (u : V) :
    (∑ v ∈ blank A x y z, A u v) + common A u x + common A u y + common A u z =
    deg A u + (A u z + A u Z) + (A u x + A u X) + (A u y + A u Y) := by
  have e (v : V) : (if A x v=0 ∧ A y v=0 ∧ A z v=0 then A u v else 0)
      + A u v*A x v + A u v*A y v + A u v*A z v =
      A u v + A u v*(A x v*A y v) + A u v*(A y v*A z v) + A u v*(A z v*A x v) := by
    rcases q.h.binary x v with a|a <;> rcases q.h.binary y v with b|b <;>
      rcases q.h.binary z v with c|c <;> simp [a,b,c]
    rcases onlyPages q.h p.r.ab p.r.ax.1 p.r.bx.1 p.r.ay.1 p.r.by'.1 p.r.ne a b with h|h <;> subst v
    · have := q.h.loopless z; omega
    have := p.r.blue
    omega
  have c := sum_congr (s₁:=univ) rfl fun v _ => e v
  simp only [sum_add_distrib,←cross q.h,p.r.sumPair q,p.l.sumPair q,p.m.sumPair q] at c
  rw [blank,sum_filter]
  exact c

omit p in
theorem one (u : V) (e : (∑ v ∈ blank A x y z, A u v) = 1) :
    ∃ v ∈ blank A x y z, A u v = 1 ∧ ∀ w ∈ blank A x y z, A u w=1 → w=v := by
  have c : ((blank A x y z).filter (fun w => A u w=1)).card = 1 := by
    have l : (∑ v ∈ blank A x y z, A u v) = (↑((blank A x y z).filter (fun w => A u w=1)).card : ℤ) := by
      rw [←sum_boole]
      exact sum_congr rfl fun w _ => by rcases q.h.binary u w with a|a <;> simp [a]
    omega
  obtain ⟨v,h⟩ := card_eq_one.mp c
  have t (w : V) : w ∈ blank A x y z ∧ A u w=1 ↔ w=v := by rw [←mem_filter (p:=fun w => A u w=1),h,mem_singleton]
  exact ⟨v,((t v).mpr rfl).1,((t v).mpr rfl).2,fun w hw l => (t w).mp ⟨hw,l⟩⟩

theorem cost (t : Panel A x Y z s y r) :
    (∑ v ∈ blank A x y z, A r v) + common A y r = 6 + A X r := by
  have m := p.count q r
  obtain ⟨a,b,c,d,e⟩ := p.off q t
  simp only [q.h.symm r x,q.h.symm r y,q.h.symm r z,q.h.symm r X,q.h.symm r Y,q.h.symm r Z,
    a,b,c,d,e,comm q.h r x,comm q.h r y,comm q.h r z,t.r.ay.2,t.r.eq,t.dz] at m
  omega

end Panel

end

/-! An additional common neighbor of two caps cannot lie in a single-root class. -/
section
variable {A : M} {o x y z X Y Z r s u v w a b c d e i j k : V} (q : Law A)

include q
namespace Panel
variable (p : Panel A x y z X Y Z)
include p

theorem clash (t : Panel A x Y r a b z) (u : Panel A s X r a b y) : False := by
  have ds : Disjoint (blank A x Y r) (blank A s X r) := by
    apply disjoint_left.mpr
    intro v m n
    have zv := (t.gap m).2.2
    have yv := (u.gap n).2.2
    have := (memBlank.mp m).1
    have := (memBlank.mp n).2.1
    rcases onlyPages q.h p.l.ab p.l.ax.1 p.l.bx.1 p.l.ay.1 p.l.by'.1 p.l.ne yv zv with h|h
    · subst v; have := (memBlank.mp m).2.1; have := rev q.h p.m.by'.1; omega
    subst v; have := (memBlank.mp n).1; have := u.r.ab.1; omega
  have le := card_le_card (union_subset (fun _ m =>
      mem_redCommon.mpr ⟨(t.gap m).1,(t.gap m).2.1⟩)
    (fun _ n => mem_redCommon.mpr ⟨(u.gap n).1,(u.gap n).2.1⟩))
  rw [card_union_of_disjoint ds,t.four q,u.four q] at le
  have := (t.joint q).2.2.2.1
  have := (t.capDeg q).2
  have := (t.turn.capDeg q).2
  have := card_redCommon q.h a b
  omega

theorem across (t : Panel A x Y z k y r) (dr : deg A r=12)
    (g : a ∈ blank A x y z) (ra : A r a=1) : ∃ b, Panel A x Y r a b z := by
  obtain ⟨v,b,u⟩ := t.turn.go q dr
  have eq : a=v := (onlyPages q.h t.r.by' (rev q.h t.r.ab.1) (rev q.h t.r.ay.1)
    u.r.ay.1 u.r.by'.1 u.r.ne (p.gap g).2.1 ra).resolve_left
    (by rintro rfl; have := (memBlank.mp g).2.1; have := p.l.ax.1; omega)
  subst v
  exact ⟨b,u.turn.turn⟩

theorem noArrow (t : Panel A x Y z k y r) : A X r=0 := by
  apply (q.h.binary _ _).resolve_right
  intro Xr
  obtain ⟨xr,yr,zr,Yr,Zr⟩ := p.off q t
  obtain ⟨dX,_,_,ex⟩ := p.extra q t.r.ne.symm (by intro m; have := (memBlank.mp m).1; omega) Xr Yr
  obtain ⟨s,j,u⟩ := p.left q dX
  obtain ⟨ys,xs,zs,Xs,Zs⟩ := (p.turn.flip q).off q (u.turn.flip q)
  have Ys := (q.h.binary Y s).resolve_right fun b => by
    rcases ex _ Xs b with e|e|e
    · subst s; omega
    · subst s; exact u.r.ne rfl
    have := (memBlank.mp e).2.1; omega
  have rs := (t.gap (v:=s) (memBlank.mpr ⟨xs,Ys,zs⟩)).2.2
  obtain ⟨_,dr,n,_⟩ := t.turn.extra q p.l.ne.symm
    (by intro m; have := (memBlank.mp m).2.1; have := p.l.by'.1; omega)
    p.l.ay.1 (rev q.h Xr)
  have ry : r ≠ y := by rintro rfl; have := rev q.h p.m.blue; omega
  obtain ⟨ds,_,_,_⟩ := u.turn.turn.extra q ry
    (by intro m; have := (memBlank.mp m).2.1; omega) (rev q.h rs) xr
  obtain ⟨a,g,ra,_⟩ := Panel.one (x:=x) (y:=y) (z:=z) q r (by have := p.cost q t; omega)
  obtain ⟨b,f⟩ := p.across q t dr g ra
  have Xa := (p.gap g).1
  have sa : s≠a := by rintro rfl; have := (memBlank.mp g).2.1; omega
  have fe := fullOfPages q.h Xr Xs rs Xa ra sa
  have xb := f.m.by'.1
  have rb := f.m.ay.1
  have Xb := (q.h.binary X b).resolve_right fun x' => by
    rcases onlyPages q.h fe Xs rs Xa ra sa x' rb with e|e
    · subst b; omega
    subst b; have := (memBlank.mp g).1; omega
  have zb := rev q.h (f.turn.apart q)
  have yb := (q.h.binary y b).resolve_right fun y' => by
    rcases onlyPages q.h p.r.ab p.r.ax.1 p.r.bx.1 p.r.ay.1 p.r.by'.1 p.r.ne xb y' with e|e
    · subst b; have := rev q.h rb; omega
    subst b; have := rev q.h rb; omega
  have sb := (u.gap (v:=b) (memBlank.mpr ⟨Xb,yb,zb⟩)).2.2
  have g1 := lawRidge q fe dX dr ds Xs rs Xa ra sa
  have g3 := lawRidge q (flipFull q.h u.r.ay) ds dX dr (rev q.h rs) Xr
    (rev q.h ys) (rev q.h p.l.ay.1) ry
  have g2 := lawRidge q (flipFull q.h g3.ax) dr ds dX (rev q.h Xr) (rev q.h Xs)
    rb sb (by intro eq; subst b; have := p.l.ay.1; omega)
  exact p.clash q f ⟨ds,dX,dr,g1,g2,g3⟩

end Panel

end

/-! Two different outer pages share exactly the remaining root and all four misses. -/
section
variable {A : M} {o x y z X Y Z r s u v w a b c d e i j k : V} (q : Law A)

include q
namespace Panel
variable (p : Panel A x y z X Y Z)
include p

theorem commonPlace (Xv : A X v=1) (Yv : A Y v=1) : v=z ∨ v ∈ blank A x y z := by
  by_contra! no
  obtain ⟨dX,dY,_,_⟩ := p.extra q no.1 no.2 Xv Yv
  have a := (q.h.binary x v).resolve_right (fun xv => by
    obtain ⟨s,t⟩ := p.hop q dY no.1.symm xv Yv
    have := p.noArrow q t
    omega)
  have b := (q.h.binary y v).resolve_right (fun yv => by
    have f := p.turn.flip q
    obtain ⟨s,t⟩ := f.hop q dX no.1.symm yv Xv
    have := f.noArrow q t
    omega)
  have c := (q.h.binary z v).resolve_right (fun zv => by
    have n : y ≠ v := by intro e; subst v; have := rev q.h p.m.blue; omega
    have := p.turn.turn.noSame q n zv Xv
    omega)
  exact no.2 (memBlank.mpr ⟨a,b,c⟩)

theorem five : common A X Y = 5 := by
  rw [←card_redCommon q.h]
  have eq : redCommon A X Y = insert z (blank A x y z) := by
    refine Subset.antisymm ?_ (p.shared q)
    intro v hv
    rw [mem_insert]
    exact p.commonPlace q (mem_redCommon.mp hv).1 (mem_redCommon.mp hv).2
  rw [eq,card_insert_of_notMem p.outside,p.four q]
  rfl

theorem matched (t : Panel A x Y z s y r) :
    ∃ v ∈ blank A x y z, A r v = 1 ∧ ∀ w ∈ blank A x y z, A r w=1 → w=v := by
  apply Panel.one (x:=x) (y:=y) (z:=z) q
  have := p.cost q t
  have := p.noArrow q t
  have := t.turn.five q
  omega

theorem different (t : Panel A x Y z s y r) (g : u ∈ blank A x y z) (ru : A r u=1) :
    A s u=0 := by
  apply (q.h.binary _ _).resolve_right
  intro su
  have h := (t.turn.turn.commonPlace q ru su)
  rcases h with e|e
  · subst u; have := (memBlank.mp g).1; have := p.m.by'.1; omega
  have := (p.gap g).2.1
  have := (memBlank.mp e).2.2
  omega

theorem missed (g : u ∈ blank A x y z) :
    common A u x + common A u y + common A u z = deg A u + 3 ∧
    common A u x ≤ deg A u - 6 ∧ common A u y ≤ deg A u - 6 ∧
    common A u z ≤ deg A u - 6 := by
  have f := p.count q u
  have e : ∑ w ∈ blank A x y z, A u w = 0 := sum_eq_zero (fun _ h => p.independent q g h)
  obtain ⟨a,b,c⟩ := memBlank.mp g
  obtain ⟨r,s,t⟩ := p.gap g
  rw [e,rev q.h a,rev q.h b,rev q.h c,rev q.h r,rev q.h s,rev q.h t] at f
  have k := p.dx
  have l := p.dy
  have m := p.dz
  have ux : u≠x := by intro d; subst u; have := p.l.ax.1; omega
  have uy : u≠y := by intro d; subst u; have := p.r.ab.1; omega
  have uz : u≠z := by intro d; subst u; have := p.r.ax.1; omega
  have := blueBound q.h ux (rev q.h a)
  have := blueBound q.h uy (rev q.h b)
  have := blueBound q.h uz (rev q.h c)
  omega

end Panel

end

/-! A missed point cannot serve two different high targets. -/
section
variable {A : M} {o x y z X Y Z r s u v w a b c d e i j k : V} (q : Law A)

include q
namespace Panel
variable (p : Panel A x y z X Y Z)
include p

theorem charge (t : Panel A x Y z s y r) (g : u ∈ blank A x y z) (ru : A r u=1) :
    common A u y ≤ 4 := by
  obtain ⟨xr,yr,zr,Yr,Zr⟩ := p.off q t
  obtain ⟨xu,_,zu⟩ := memBlank.mp g
  have Yu := (p.gap g).2.1
  have L (w : V) : A u w*A y w + (if w=r then (1:ℤ) else 0) + (if w=Y then 1 else 0) ≤
      A u w*A Y w + A u w*A r w + (if w=X then 1 else 0) + (if w=Z then 1 else 0) := by
    by_cases wr : w=r
    · subst w
      simp only [yr,rev q.h ru,Yr,mul_zero,mul_one,q.h.loopless,ite_true,
        ite_eq_right (red_ne q.h Yr).symm]
      split_ifs <;> omega
    by_cases wY : w=Y
    · subst w
      simp only [p.m.blue,rev q.h Yu,rev q.h Yr,q.h.loopless,ite_true,ite_eq_right wr,
        mul_zero,mul_one]
      split_ifs <;> omega
    rw [ite_eq_right wr,ite_eq_right wY]
    have aux (uw : A u w=1) (yw : A y w=1) (wX : w ≠ X) (wZ : w ≠ Z) (Yw : A Y w=0) :
        A r w=1 := by
      have a := (q.h.binary x w).resolve_right fun xw => by
        have h := (onlyPages q.h p.r.ab p.r.ax.1 p.r.bx.1 p.r.ay.1 p.r.by'.1 p.r.ne
          xw yw).resolve_right wZ
        subst w; have := rev q.h uw; omega
      have b := (q.h.binary z w).resolve_right fun zw => by
        have h := (onlyPages q.h p.l.ab p.l.ax.1 p.l.bx.1 p.l.ay.1 p.l.by'.1 p.l.ne
          yw zw).resolve_right wX
        subst w; have := rev q.h uw; omega
      exact (t.gap (v:=w) (memBlank.mpr ⟨a,Yw,b⟩)).2.2
    have := q.h.binary y w
    have := q.h.binary Y w
    have := q.h.binary r w
    rcases q.h.binary u w with uw|uw
    · simp only [uw,zero_mul]; split_ifs <;> omega
    simp only [uw,one_mul]
    by_cases nx : w=X
    · rw [ite_eq_left nx]; split <;> omega
    by_cases nz : w=Z
    · rw [ite_eq_left nz]; split <;> omega
    rw [ite_eq_right nx,ite_eq_right nz]
    rcases q.h.binary y w with yw|yw <;> rcases q.h.binary Y w with h|h <;> try omega
    have := aux uw yw nx nz h
    omega
  have sum := sum_le_sum (s:=univ) fun w _ => L w
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,←cross q.h] at sum
  have := q.h.red_cap _ _ (rev q.h Yu)
  have := q.h.red_cap _ _ (rev q.h ru)
  omega

theorem fee (t : Panel A x Y z s y r) (g : u ∈ blank A x y z) (hit : A r u=1 ∨ A s u=1) :
    common A u y ≤ 4 := by
  rcases hit with h|h
  · exact p.charge q t g h
  obtain ⟨a,b,c⟩ := memBlank.mp g
  exact (p.turn.turn.flip q).charge q (t.turn.turn.flip q) (memBlank.mpr ⟨c,b,a⟩) h

end Panel

end

/-! The four missed vertices and the four tips of the two high pages correspond one to one. -/
section
variable {A : M} {o x y z X Y Z r s u v w a b c d e i j k : V} (q : Law A)

omit q in
theorem rotateBlank : blank A x y z = blank A y z x := by
  ext w
  simp only [memBlank]
  exact ⟨fun m => ⟨m.2.1,m.2.2,m.1⟩,fun m => ⟨m.2.2,m.1,m.2.1⟩⟩

omit q in
theorem flipBlank : blank A x y z = blank A z y x := by
  ext w
  simp only [memBlank]
  exact ⟨fun m => ⟨m.2.2,m.2.1,m.1⟩,fun m => ⟨m.2.2,m.2.1,m.1⟩⟩

include q
namespace Panel
variable (p : Panel A x y z X Y Z)
include p

theorem double (t : Panel A x Y z s y r) :
    ((∑ v ∈ blank A x y z, A r v)=1 ∧ (∑ v ∈ blank A x y z, A s v)=1) ∧
    ∀ v ∈ blank A x y z, A r v + A s v ≤ 1 ∧
      (A r v + A s v ≥ 1 → common A v y ≤ 4) := by
  constructor
  · constructor
    · have := p.cost q t
      have := p.noArrow q t
      have := t.turn.five q
      omega
    have f := p.turn.turn.flip q
    have g := t.turn.turn.flip q
    rw [flipBlank]
    have := f.cost q g
    have := f.noArrow q g
    have := g.turn.five q
    omega
  intro v hv
  have a := q.h.binary r v
  have b := q.h.binary s v
  constructor
  · rcases a with e|e
    · omega
    have := p.different q t hv e
    omega
  intro h
  exact p.fee q t hv (by omega)

theorem matching (l : Panel A X y z x a b) (r : Panel A x y Z c d z) :
    ∀ v ∈ blank A x y z, A a v + A b v + (A c v + A d v) = 1 ∧ 5 ≤ common A v y := by
  have L := p.turn.turn.double q l.turn.turn
  have R := p.turn.double q r.turn
  rw [rotateBlank (x:=z) (y:=x) (z:=y)] at L
  rw [← rotateBlank (x:=x) (y:=y) (z:=z)] at R
  let f (v : V) := A a v + A b v + (A c v + A d v)
  have sum : ∑ v ∈ blank A x y z, f v = ∑ _v ∈ blank A x y z, (1:ℤ) := by
    simp only [f,sum_add_distrib,L.1.1,L.1.2,R.1.1,R.1.2,sum_const,p.four q]
    rfl
  have both (v : V) (hv : v ∈ blank A x y z) :
      f v ≤ 1 ∧ (1 ≤ f v → 5 ≤ common A v y) := by
    obtain ⟨al,bl⟩ := L.2 v hv
    obtain ⟨ar,br⟩ := R.2 v hv
    have m := p.missed q hv
    unfold f
    by_cases h : A a v + A b v ≥ 1
    · have x := bl (by omega)
      by_cases k : A c v + A d v ≥ 1
      · have z := br k; omega
      omega
    by_cases k : A c v + A d v ≥ 1
    · have z := br k; omega
    omega
  intro v hv
  have e := (sum_eq_sum_iff_of_le (s:=blank A x y z) (fun u h => (both u h).1)).mp sum v hv
  exact ⟨e,(both v hv).2 e.ge⟩

theorem lowMiddle (l : Panel A X y z x a b) (r : Panel A x y Z c d z) :
    deg A Y = 11 := by
  have h := p.turn.capDeg q
  by_contra no
  obtain ⟨u,v,t⟩ := p.go q (by omega)
  obtain ⟨w,hw,e,_⟩ := p.matched q t
  have := (p.matching q l r w hw).2
  have := p.charge q t hw e
  omega

theorem low (dX : deg A X=12) (dZ : deg A Z=12) : deg A Y=11 := by
  obtain ⟨b,a,l⟩ := p.left q dX
  obtain ⟨c,d,r⟩ := p.turn.go q dZ
  exact p.lowMiddle q l r.turn.turn

end Panel

end

end LeapsInBounds.Proofs.B315
