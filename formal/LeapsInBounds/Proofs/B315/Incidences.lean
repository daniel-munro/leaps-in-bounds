module

public import LeapsInBounds.Proofs.B315.Ground

@[expose] public section

namespace LeapsInBounds.Proofs.B315
open Finset LeapsInBounds.Proofs.BookRamseyWeighted
open Edge
set_option maxHeartbeats 2500000

/-! Under the no-tile hypothesis, a full edge between two degree-12 vertices
with a page of degree at least 10 forces a closed family of faces. -/
section

structure Active (A : M) (a b x : V) : Prop where
  ab : Full A a b
  ax : Full A a x
  bx : Full A b x
  da : deg A a = 12
  db : deg A b = 12
  dx : deg A x = 11

variable {A : M} {a b x y s : V} (h : Avoid A)
theorem Active.reverse (h : Avoid A) (g : Active A a b x) : Active A b a x :=
  ⟨flipFull h g.ab,g.bx,g.ax,g.db,g.da,g.dx⟩

variable (bounds : Range A) (no : ¬Tile A)
include h bounds no

theorem Ridge.eleven (r : Ridge A a b x y) (da : deg A a = 12) :
    Active A a b x := by
  have db : deg A b = 12 := by have := r.sum; omega
  have l := r.pageLower h bounds da
  have u := full_sum h bounds.low r.ax
  have ex : deg A x ≠ 12 := fun dx =>
    no ⟨a,b,x,r.ab,r.ax.1,r.bx.1,da,db,dx⟩
  exact ⟨r.ab,r.ax,r.bx,da,db,by omega⟩

theorem active_of_full (ab : Full A a b) (da : deg A a = 12) (db : deg A b = 12)
    (ax : A a x = 1) (bx : A b x = 1) (lo : 10 ≤ deg A x) : Active A a b x := by
  obtain ⟨y,r⟩ := ridgeOfThree h bounds.low ab ax bx (by omega) lo
  exact r.eleven h bounds no da

theorem Active.across (g : Active A a b x) :
    ∃ y, Ridge A a b x y ∧ Active A a b y ∧ common A x y = 4 := by
  obtain ⟨y,r⟩ := ridgeOfThree h bounds.low g.ab g.ax.1 g.bx.1
    (by rw [g.da,g.db]; decide) (by rw [g.dx]; decide)
  have u := (r.swap h).eleven h bounds no g.da
  exact ⟨y,r,u,by rw [r.eq,g.dx,u.dx]; decide⟩

theorem Active.around (g : Active A a b x) :
    ∃ s, b ≠ s ∧ Active A a s x ∧ A b s = 0 ∧ common A b s = 6 ∧
      (∑ z, miss A a x b s z) = 1 ∧
      ∀ y, y ≠ x → A a y = 1 → A b y = 1 →
        A y s = 0 ∧ ∀ z, A y z = 1 → A s z = 1 → z = a ∨ z ∈ Hole A a b x := by
  obtain ⟨y,r,hg,_⟩ := g.across h bounds no
  obtain ⟨s,ne,sa,sx,_,_⟩ := (r.swap h).further h
  obtain ⟨bs,ys,d,as',xs,bs',m,q⟩ := (r.swap h).next h bounds g.da hg.dx g.dx ne sa sx
  refine ⟨s,ne.symm,⟨as',g.ax,flipFull h xs,g.da,d,g.dx⟩,bs,bs',m,?_⟩
  intro t nt at' bt
  have eq := (onlyPages h g.ab g.ax.1 g.bx.1 r.ay.1 r.by'.1 r.ne at' bt).resolve_left nt
  subst t
  exact ⟨ys,q⟩

end

/-! A four-clique containing two degree-12 vertices forces a tile.
A weighted sum avoids enumerating the partition of the 30 remaining points. -/
section

structure Quad (A : M) (a b x y : V) : Prop where
  ab : A a b = 1
  ax : A a x = 1
  ay : A a y = 1
  bx : A b x = 1
  by' : A b y = 1
  xy : A x y = 1
  da : deg A a = 12
  db : deg A b = 12
  dx : deg A x = 9
  dy : deg A y = 9

def oneAt (u v : V) : ℤ := if u = v then 1 else 0

theorem oneAt_sum (v : V) : ∑ i, oneAt i v = 1 := by simp [oneAt]

variable {A : M} {a b x y z : V} (h : Avoid A)
include h

theorem Quad.flip (g : Quad A a b x y) : Quad A b a x y :=
  ⟨rev h g.ab,g.bx,g.by',g.ax,g.ay,g.xy,g.db,g.da,g.dx,g.dy⟩

theorem twoBlock (ab : A a b = 1) (ax : A a x = 1) (ay : A a y = 1)
    (bx : A b x = 1) (by' : A b y = 1) (xy : A x y = 1) (zx : z ≠ x) (zy : z ≠ y) :
    A a z + A b z ≤ 1 := by
  have ne := red_ne h xy
  have e := fullOfPages h ab ax bx ay by' ne
  rcases h.binary a z with p|p <;> rcases h.binary b z with q|q
  all_goals try omega
  exact False.elim ((onlyPages h e ax bx ay by' ne p q).elim zx zy)

theorem Quad.weight (g : Quad A a b x y) (z : V) :
    A a z + A b z + A x z + A y z =
      1 + 2*oneAt z a + 2*oneAt z b + 2*oneAt z x + 2*oneAt z y := by
  have pt (w : V) : A a w + A b w + A x w + A y w ≤
      1 + 2*oneAt w a + 2*oneAt w b + 2*oneAt w x + 2*oneAt w y := by
    have ab := red_ne h g.ab
    have ax := red_ne h g.ax
    have ay := red_ne h g.ay
    have bx := red_ne h g.bx
    have by' := red_ne h g.by'
    have xy := red_ne h g.xy
    have head := rev h g.ab
    have p := rev h g.ax
    have q := rev h g.bx
    have r := rev h g.ay
    have s := rev h g.by'
    have t := rev h g.xy
    by_cases wa : w = a
    · subst w; norm_num [oneAt,h.loopless,head,p,r,ab,ax,ay]
    by_cases wb : w = b
    · subst w; norm_num [oneAt,h.loopless,g.ab,q,s,wa,bx,by']
    by_cases wx : w = x
    · subst w; norm_num [oneAt,h.loopless,g.ax,g.bx,t,wa,wb,xy]
    by_cases wy : w = y
    · subst w; norm_num [oneAt,h.loopless,g.ay,g.by',g.xy,wa,wb,wx]
    simp only [oneAt,wa,wb,wx,wy,ite_false,mul_zero,add_zero]
    have := twoBlock h g.ab g.ax g.ay g.bx g.by' g.xy wx wy
    have := twoBlock h g.ax g.ab g.ay q g.xy g.by' wb wy
    have := twoBlock h g.ay g.ab g.ax s t g.bx wb wx
    have := twoBlock h g.bx head g.by' p g.xy g.ay wa wy
    have := twoBlock h g.by' head g.bx r t g.ax wa wx
    have := twoBlock h g.xy p q r s g.ab wa wb
    omega
  apply (sum_eq_sum_iff_of_le (s := univ) (fun w _ => pt w)).mp _ z (mem_univ z)
  have D (v : V) : ∑ w, A v w = deg A v := rfl
  simp only [sum_add_distrib,← mul_sum,oneAt_sum,D,g.da,g.db,g.dx,g.dy]
  norm_num

theorem Quad.count (g : Quad A a b x y) (z : V) :
    common A a z + common A b z + common A x z + common A y z =
      deg A z + 2 * (A a z + A b z + A x z + A y z) := by
  have p (w : V) :
      A a w * A z w + A b w * A z w + A x w * A z w + A y w * A z w =
      A z w + 2 * ((if w = a then A a z else 0) + (if w = b then A b z else 0) +
        (if w = x then A x z else 0) + (if w = y then A y z else 0)) := by
    rw [← add_mul,← add_mul,← add_mul,g.weight h w]
    have term (v : V) : oneAt w v * A z w = if w = v then A v z else 0 := by
      by_cases e : w = v
      · subst w; simp [oneAt,h.symm v z]
      simp [oneAt,e]
    simp only [add_mul,mul_assoc,term,one_mul]
    ring
  have s := sum_congr (s₁ := univ) rfl fun w _ => p w
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,ite_true,← cross h] at s
  exact s

theorem Quad.external (g : Quad A a b x y) (az : A a z = 1) (zb : z ≠ b)
    (zx : z ≠ x) (zy : z ≠ y) :
    A b z = 0 ∧ A x z = 0 ∧ A y z = 0 ∧ 12 ≤ deg A z ∧
      (deg A z = 12 → Full A a z) := by
  have za := (red_ne h az).symm
  have s := g.weight h z
  simp only [oneAt,za,zb,zx,zy,ite_false,mul_zero,add_zero] at s
  have := h.binary b z
  have := h.binary x z
  have := h.binary y z
  have bz : A b z = 0 := by omega
  have xz : A x z = 0 := by omega
  have yz : A y z = 0 := by omega
  have p := blueBound h zb.symm bz
  have q := blueBound h zx.symm xz
  have r := blueBound h zy.symm yz
  have := g.db
  have := g.dx
  have := g.dy
  have := g.count h z
  have := h.red_cap a z az
  exact ⟨bz,xz,yz,by omega,fun d => ⟨az,by omega⟩⟩

end

section

variable {A : M} {a b x y z : V} (h : Avoid A)
include h

theorem selfCommon (z : V) : common A z z = deg A z := by
  rw [← card_redCommon h,redCommon,inter_self,card_redNeighbors h]

theorem singlePage (lo : ∀ i, 9 ≤ deg A i) (ab : A a b = 1)
    (d : 25 ≤ deg A a + deg A b) : common A a b ≤ 1 := by
  have := h.red_cap a b ab
  by_contra! no
  have := full_sum h lo (show Full A a b from ⟨ab,by omega⟩)
  omega

theorem Quad.extSecond (g : Quad A a b x y) (az : A a z = 1)
    (zb : z ≠ b) (zx : z ≠ x) (zy : z ≠ y)
    {w : V} (zw : A z w = 1) : w ≠ b ∧ w ≠ x ∧ w ≠ y := by
  obtain ⟨u,v,t,_⟩ := g.external h az zb zx zy
  have e := rev h zw
  exact ⟨by rintro rfl; omega,by rintro rfl; omega,by rintro rfl; omega⟩

variable (bounds : Range A) (no : ¬Tile A)
include bounds no

theorem Quad.maximal (g : Quad A a b x y) (az : A a z = 1)
    (zb : z ≠ b) (zx : z ≠ x) (zy : z ≠ y) : deg A z = 13 := by
  obtain ⟨_,_,_,dz,eq⟩ := g.external h az zb zx zy
  have := bounds.high z
  by_contra n
  have d : deg A z = 12 := by omega
  have e := eq d
  have := card_redCommon h a z
  have := e.2
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (redCommon A a z).card by omega)
  obtain ⟨aw,zw⟩ := mem_redCommon.mp hw
  obtain ⟨wb,wx,wy⟩ := g.extSecond h az zb zx zy zw
  obtain ⟨_,_,_,dw,_⟩ := g.external h aw wb wx wy
  have c := active_of_full h bounds no e g.da d aw zw (by omega)
  have := c.dx
  omega

theorem Quad.empty (g : Quad A a b x y) (az : A a z = 1)
    (zb : z ≠ b) (zx : z ≠ x) (zy : z ≠ y) : common A a z ≤ 0 := by
  by_contra! positive
  have := card_redCommon h a z
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (redCommon A a z).card by omega)
  obtain ⟨aw,zw⟩ := mem_redCommon.mp hw
  obtain ⟨wb,wx,wy⟩ := g.extSecond h az zb zx zy zw
  have da := g.da
  have dz := g.maximal h bounds no az zb zx zy
  have dw := g.maximal h bounds no aw wb wx wy
  have := singlePage h bounds.low az (by omega)
  have := singlePage h bounds.low aw (by omega)
  have := singlePage h bounds.low zw (by omega)
  have := triangleBound h az aw zw
  omega

theorem Quad.cost (g : Quad A a b x y) (z : V) :
    common A a z + common A b z - (A a z * deg A z + A b z * deg A z) ≤
      2*deg A z - 12 - 20*(A a z + A b z) +
        10*(oneAt z a + oneAt z b) + 20*(oneAt z x + oneAt z y) := by
  have ab := red_ne h g.ab
  have ax := red_ne h g.ax
  have ay := red_ne h g.ay
  have bx := red_ne h g.bx
  have by' := red_ne h g.by'
  have xy := red_ne h g.xy
  by_cases za : z = a
  · subst z
    have := h.red_cap b a (rev h g.ab)
    norm_num [oneAt,ab,ax,ay,selfCommon h,g.da,h.loopless,rev h g.ab]
    omega
  by_cases zb : z = b
  · subst z
    have := h.red_cap a b g.ab
    norm_num [oneAt,za,bx,by',selfCommon h,g.db,h.loopless,g.ab]
    omega
  by_cases zx : z = x
  · subst z
    have := h.red_cap a x g.ax
    have := h.red_cap b x g.bx
    norm_num [oneAt,za,zb,xy,g.dx,g.ax,g.bx]
    omega
  by_cases zy : z = y
  · subst z
    have := h.red_cap a y g.ay
    have := h.red_cap b y g.by'
    norm_num [oneAt,za,zb,zx,g.dy,g.ay,g.by']
    omega
  simp only [oneAt,za,zb,zx,zy,ite_false,add_zero,mul_zero]
  have := g.da
  have := g.db
  rcases h.binary a z with az|az
  · have ca := blueBound h (Ne.symm za) az
    rcases h.binary b z with bz|bz
    · have cb := blueBound h (Ne.symm zb) bz
      simp only [az,bz,zero_mul]
      omega
    have := (g.flip h).maximal h bounds no bz za zx zy
    have := (g.flip h).empty h bounds no bz za zx zy
    simp only [az,bz,zero_mul,one_mul]
    omega
  have bz := (g.external h az zb zx zy).1
  have cb := blueBound h (Ne.symm zb) bz
  have := g.maximal h bounds no az zb zx zy
  have := g.empty h bounds no az zb zx zy
  simp only [az,bz,zero_mul,one_mul]
  omega

theorem noQuad (g : Quad A a b x y) : False := by
  have s := sum_le_sum (s := univ) fun z _ => g.cost h bounds no z
  have D (v : V) : ∑ w, A v w = deg A v := rfl
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,oneAt_sum,D,g.da,g.db,
    common_row_sum] at s
  norm_num at s
  have r := bounds.nine x g.dx
  change (0 : ℤ) ≤ 2 * mass A - 408 - 480 + 20 + 40 at s
  omega

theorem active_of_high (e : HighEdge A) : ∃ a b x, Active A a b x := by
  obtain ⟨a,b,ab,da,db⟩ := e
  have := card_redCommon h a b
  have := ab.2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (redCommon A a b).card by omega)
  obtain ⟨ax,bx⟩ := mem_redCommon.mp hx
  obtain ⟨y,ne,ay,by',_⟩ := otherPage h ab ax bx
  rcases h.binary x y with bl|red
  · have r := ridge h ab ax bx ay by' ne bl (by omega)
    exact ⟨a,b,x,r.eleven h bounds no da⟩
  have t := k4_deg h ab.1 ax ay bx by' red
  norm_num at t
  have := bounds.low x
  have := bounds.low y
  exact False.elim (noQuad h bounds no
    (show Quad A a b x y from ⟨ab.1,ax,ay,bx,by',red,da,db,by omega,by omega⟩))

end

/-! Follow the two pages of each spoke, continuing without immediate reversal. -/
section

structure Quiet (A : M) : Prop where
  h : Avoid A
  g : Range A
  no : ¬Tile A

structure Link (A : M) (o : V) (E : V → V → Prop) : Prop where
  swap : ∀ {u v}, E u v → E v u
  ray : ∀ {u v}, E u v → Full A o u
  edge : ∀ {u v}, E u v → A u v = 1
  step : ∀ {u v}, E u v → ∃ w, w ≠ u ∧ E v w

structure Path (E : V → V → Prop) (f : ℕ → V) : Prop where
  edge : ∀ i, E (f i) (f (i+1))
  skip : ∀ i, f i ≠ f (i+2)

structure Circuit (E : V → V → Prop) (f : ℕ → V) (n : ℕ) : Prop extends Path E f where
  long : 3 ≤ n
  distinct : ∀ {i j}, i < n → j < n → f i = f j → i = j
  periodic : ∀ i, f (i+n) = f i

variable {A : M} {o a b x y u v : V} {E : V → V → Prop} {f : ℕ → V} {n : ℕ}

theorem Link.walk (l : Link A o E) (e : E a b) : ∃ f, f 0 = a ∧ f 1 = b ∧ Path E f := by
  classical
  let T := {p : V × V // E p.1 p.2}
  let step : T → T := fun p => ⟨(p.1.2,(l.step p.2).choose),(l.step p.2).choose_spec.2⟩
  let q (i : ℕ) := Nat.rec (motive:=fun _ => T) ⟨(a,b),e⟩ (fun _ t => step t) i
  exact ⟨fun i => (q i).1.1,rfl,rfl,fun i => (q i).2,fun i => (l.step (q i).2).choose_spec.1.symm⟩

variable (h : Avoid A) (l : Link A o E)
include h l

theorem Link.fork (x1 : E u a) (x2 : E u b) (ne : a ≠ b)
    (oy : A o y = 1) (uy : A u y = 1) : y = a ∨ y = b :=
  onlyPages h (l.ray x1) (l.ray (l.swap x1)).1 (l.edge x1)
    (l.ray (l.swap x2)).1 (l.edge x2) ne oy uy

theorem Link.pages (p : Path E f) (i : ℕ) (oy : A o y = 1) (uy : A (f (i+1)) y = 1) :
    y = f i ∨ y = f (i+2) :=
  l.fork h (l.swap (p.edge i)) (p.edge (i+1)) (p.skip i) oy uy

theorem Link.first (p : Path E f) (ds : ∀ {i j}, i < n → j < n → f i = f j → i = j)
    (k : ℕ) (kn : k < n) (e : f n = f k) :
    3 ≤ n ∧ f n = f 0 ∧ f (n+1) = f 1 := by
  have far : k+3 ≤ n := by
    have ne := red_ne h (l.edge (p.edge k))
    have ne2 := p.skip k
    by_contra! small
    rcases show n = k+1 ∨ n = k+2 by omega with rfl|rfl
    · exact ne e.symm
    exact ne2 e.symm
  have start : k = 0 := by
    cases k with
    | zero => rfl
    | succ j =>
      have t := l.swap (p.edge (n-1))
      rw [show n-1+1=n by omega,e] at t
      have r := l.pages h p j (l.ray (l.swap t)).1 (l.edge t)
      rcases r with r|r
      · have := ds (by omega : n-1 < n) (by omega : j < n) r; omega
      · have := ds (by omega : n-1 < n) (by omega : j+2 < n) r; omega
  subst k
  refine ⟨far,e,?_⟩
  have v := l.swap (p.edge (n-1))
  rw [show n-1+1=n by omega,e] at v
  have ne : f (n-1) ≠ f 1 := fun eq => by have := ds (by omega) (by omega) eq; omega
  have w := p.edge n
  rw [e] at w
  refine (l.fork h v (p.edge 0) ne (l.ray (l.swap w)).1 (l.edge w)).resolve_left ?_
  have sn := p.skip (n-1)
  rw [show n-1+2=n+1 by omega] at sn
  exact sn.symm

theorem Link.cycle (e : E a b) :
    ∃ (f : ℕ → V) (n : ℕ), f 0 = a ∧ f 1 = b ∧ Circuit E f n ∧ (n:ℤ) ≤ deg A o := by
  classical
  obtain ⟨f,fa,fb,p⟩ := l.walk e
  have ex : ∃ n, ∃ k < n, f n = f k := by
    by_contra! bad
    have inj : Function.Injective f := by
      intro i j eq
      rcases lt_trichotomy i j with lt|eq|gt
      · exact (bad j i lt eq.symm).elim
      · exact eq
      exact (bad i j gt eq).elim
    exact (Set.infinite_range_of_injective inj) (Set.toFinite _)
  let n := Nat.find ex
  have ds {i j : ℕ} (hi : i < n) (hj : j < n) (e : f i = f j) : i = j := by
    rcases lt_trichotomy i j with a|a|a
    · exact (Nat.find_min ex hj ⟨i,a,e.symm⟩).elim
    · exact a
    exact (Nat.find_min ex hi ⟨j,a,e⟩).elim
  obtain ⟨k,kn,r⟩ := Nat.find_spec ex
  obtain ⟨long,fr,sr⟩ := l.first h p (n:=n) (@ds) k kn r
  have period (i : ℕ) : f (i+n) = f i ∧ f (i+n+1) = f (i+1) := by
    induction i with
    | zero => simpa using And.intro fr sr
    | succ i ih =>
      rw [show i.succ+n=i+n+1 by omega]
      refine ⟨ih.2,?_⟩
      have w := p.edge (i+n+1)
      rw [ih.2] at w
      have u := l.pages h p i (l.ray (l.swap w)).1 (l.edge w)
      exact u.resolve_left fun eq => p.skip (i+n) (ih.1.trans eq.symm)
  refine ⟨f,n,fa,fb,⟨p,long,@ds,fun i => (period i).1⟩,?_⟩
  have sub : (range n).image f ⊆ redNeighbors A o := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_redNeighbors.mpr (l.ray (p.edge i)).1
  have q := card_le_card sub
  rw [card_image_of_injOn (fun _ i _ j => ds (mem_range.mp i) (mem_range.mp j)),card_range] at q
  have := card_redNeighbors h o
  omega

end

/-! The alternating and all-high links, and equality in a mixed diamond. -/
section

def HH (A : M) (a b : V) := ∃ x, Active A a b x
def HL (A : M) (a x : V) := ∃ b, Active A a b x
def upper (A : M) (o a x : V) := Active A o a x ∨ Active A o x a
def lower (A : M) (x a b : V) := Active A a b x
variable {A : M} {o a b x y s z : V} (q : Quiet A)

theorem HH.flip (q : Quiet A) (e : HH A a b) : HH A b a :=
  e.imp fun _ h => h.reverse q.h

theorem HH.data (e : HH A a b) : Full A a b ∧ deg A a = 12 ∧ deg A b = 12 :=
  let g := e.choose_spec
  ⟨g.ab,g.da,g.db⟩

theorem HL.data (e : HL A a x) : Full A a x ∧ deg A a = 12 ∧ deg A x = 11 :=
  let g := e.choose_spec
  ⟨g.ax,g.da,g.dx⟩

theorem upper.swap (e : upper A o a x) : upper A o x a := Or.symm e
theorem upper.data (e : upper A o a x) :
    Full A o a ∧ Full A o x ∧ deg A o = 12 ∧ deg A a + deg A x = 23 := by
  rcases e with e|e
  · exact ⟨e.ab,e.ax,e.da,by rw [e.db,e.dx]; decide⟩
  exact ⟨e.ax,e.ab,e.da,by rw [e.db,e.dx]; decide⟩

theorem upper.high (e : upper A o a x) (d : deg A a = 12) : Active A o a x := by
  rcases e with e|e
  · exact e
  have := e.dx
  omega

include q

theorem upperLink (o : V) : Link A o (upper A o) := by
  refine ⟨fun e => e.swap,fun e => e.data.1,?_,?_⟩
  · rintro _ _ (e|e)
    · exact e.bx.1
    exact rev q.h e.bx.1
  rintro a x (e|e)
  · obtain ⟨s,n,h,_⟩ := e.around q.h q.g q.no
    exact ⟨s,n.symm,Or.inr h⟩
  obtain ⟨s,r,h,_⟩ := e.across q.h q.g q.no
  exact ⟨s,r.ne.symm,Or.inl h⟩

theorem lowerLink (x : V) : Link A x (lower A x) := by
  refine ⟨fun e => Active.reverse q.h e,fun e => flipFull q.h (Active.ax e),
    fun e => (Active.ab e).1,?_⟩
  intro a b e
  obtain ⟨s,n,h,_⟩ := (Active.reverse q.h e).around q.h q.g q.no
  exact ⟨s,n.symm,h⟩

theorem Active.nextHigh (e : Active A a b x) (ne : s ≠ b) (sa : A s a = 1)
    (sx : A s x = 1) : Active A a s x ∧ A b s = 0 ∧ common A b s = 6 ∧
      (∑ z, miss A a x b s z) = 1 := by
  obtain ⟨v,n,t,c,m,r,_⟩ := e.around q.h q.g q.no
  have h := (onlyPages q.h e.ax e.ab.1 (rev q.h e.bx.1) t.ab.1 (rev q.h t.bx.1)
    n (rev q.h sa) (rev q.h sx)).resolve_left ne
  subst s
  exact ⟨t,c,m,r⟩

theorem Active.nextLow (e : Active A a b x) (ne : y ≠ x) (ya : A y a = 1)
    (yb : A y b = 1) : Active A a b y ∧ Ridge A a b x y := by
  obtain ⟨v,r,t,_⟩ := e.across q.h q.g q.no
  have h := (onlyPages q.h e.ab e.ax.1 e.bx.1 t.ax.1 t.bx.1 r.ne
    (rev q.h ya) (rev q.h yb)).resolve_left ne
  subst y
  exact ⟨t,r⟩

theorem Active.clean (e : Active A a b x) (t : Active A a s x) (ne : s ≠ b)
    (za : z ≠ a) (zx : z ≠ x) (bz : A b z = 1) (sz : A s z = 1) :
    A a z = 0 ∧ A x z = 0 := by
  obtain ⟨_,bl,c,m⟩ := e.nextHigh q ne (rev q.h t.ab.1) t.bx.1
  let L (u : V) := A a u + A x u - A a u*A x u + (A b u + A s u - A b u*A s u) +
    (if u=a then (1:ℤ) else 0) + (if u=x then (1:ℤ) else 0) + miss A a x b s u
  let R (u : V) := 1 + A a u*A b u + A x u*A b u + A a u*A s u + A x u*A s u
  have point (u : V) : L u ≤ R u := by
    by_cases ua : u=a
    · subst u
      norm_num [L,R,miss,q.h.loopless,rev q.h e.ax.1,rev q.h e.ab.1,
        rev q.h t.ab.1,red_ne q.h e.ax.1]
    by_cases ux : u=x
    · subst u
      norm_num [L,R,miss,q.h.loopless,e.ax.1,e.bx.1,t.bx.1,ua]
    rcases q.h.binary a u with p|p <;> rcases q.h.binary x u with r|r <;>
      rcases q.h.binary b u with i|i <;> rcases q.h.binary s u with j|j <;>
        norm_num [L,R,miss,p,r,i,j,ua,ux]
  have sum : ∑ u, L u = ∑ u, R u := by
    have row (v : V) : ∑ u, A v u = deg A v := rfl
    simp only [L,R,sum_add_distrib,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,←cross q.h,row]
    rw [comm q.h x b,comm q.h x s,e.da,e.dx,e.db,t.db,e.ax.2,c,m,e.ab.2,e.bx.2,t.ab.2,t.bx.2]
    decide
  have atz := (sum_eq_sum_iff_of_le (s:=univ) (fun u _ => point u)).mp sum z (mem_univ z)
  rcases q.h.binary a z with p|p <;> rcases q.h.binary x z with r|r <;>
    norm_num [L,R,za,zx,p,r,bz,sz,miss] at atz
  exact ⟨by assumption,by assumption⟩

end

/-! Two consecutive ones on the linking cycle force two zeros on either
side. A companion low vertex covers the remaining zeros. -/
section
variable {A : M} {o a b c x y p s z : V} (q : Quiet A)
include q

theorem upper.other (e : upper A o a x) (po : p ≠ o) (pa : A p a = 1)
    (px : A p x = 1) : deg A p = 12 ∧ A o p = 0 ∧ upper A p a x := by
  rcases e with g|g
  · obtain ⟨t,u,_⟩ := (g.reverse q.h).nextHigh q po pa px
    exact ⟨t.db,u,.inl (t.reverse q.h)⟩
  obtain ⟨t,u,_⟩ := (g.reverse q.h).nextHigh q po px pa
  exact ⟨t.db,u,.inr (t.reverse q.h)⟩

theorem Active.exclude (e : Active A o a x) (t : Active A o b x) (ne : b ≠ a)
    (yn : y ≠ x) (oy : A o y = 1) (ay : A a y = 1)
    (po : p ≠ o) (py : A p y = 1) (pb : A p b = 1) :
    A p a = 0 ∧ A p x = 0 := by
  obtain ⟨s,n,u,_,_,_,last⟩ := e.around q.h q.g q.no
  have bs := (onlyPages q.h e.ax e.ab.1 (rev q.h e.bx.1) u.ab.1 (rev q.h u.bx.1)
    n t.ab.1 (rev q.h t.bx.1)).resolve_left ne
  subst s
  have mem := ((last y yn oy ay).2 p (rev q.h py) (rev q.h pb)).resolve_left po
  obtain ⟨hx,hb⟩ := mem_inter.mp mem
  exact ⟨rev q.h (mem_blueCommon.mp hb).2.2,rev q.h (mem_blueNeighbors.mp hx).2⟩

theorem upper.after (ab : upper A o a b) (bc : upper A o b c) (cx : upper A o c x)
    (ac : a ≠ c) (bx : b ≠ x) (po : p ≠ o) (pa : A p a = 1) (pb : A p b = 1) :
    A p c = 0 ∧ A p x = 0 := by
  have up := upperLink q o
  have pc : A p c = 0 := by
    apply (q.h.binary p c).resolve_right
    intro pc
    rcases ab with g|g
    · have v := bc.swap.high (by have := bc.data.2.2.2; have := g.dx; omega)
      have pn : p ≠ b := red_ne q.h pb
      have clean := g.clean q v ac.symm po pn (rev q.h pa) (rev q.h pc)
      exact (by have := rev q.h pb; omega)
    have t := bc.high g.db
    have u := ((g.reverse q.h).nextHigh q po pb pa).1
    have z := (g.reverse q.h).clean q u po (red_ne q.h t.bx.1).symm ac.symm t.ax.1 pc
    have := t.bx.1
    omega
  refine ⟨pc,(q.h.binary p x).resolve_right ?_⟩
  intro px
  rcases ab with g|g
  · have v := bc.swap.high (by have := bc.data.2.2.2; have := g.dx; omega)
    have j := v.exclude q g ac bx.symm cx.data.2.1.1 (up.edge cx) po px pa
    omega
  have v := bc.high g.db
  have t := cx.swap.high (by have := cx.data.2.2.2; have := v.dx; omega)
  have j := v.exclude q t bx.symm ac g.ax.1 g.bx.1 po pa px
  omega

theorem Active.companion (e : Active A o a x) (t : Active A a p x)
    : ∃ y, deg A y = 11 ∧ y ≠ o ∧
      ∀ z, A o z = 1 → A a z = 0 → A x z = 0 → A p z = 0 → A y z = 1 := by
  obtain ⟨y,r,g,_⟩ := t.across q.h q.g q.no
  refine ⟨y,g.dx,fun eq => by have := g.dx; rw [eq,e.da] at this; omega,?_⟩
  intro z _ az xz pz
  exact r.cover z az pz xz

end

/-! A high link must have length eight, and its opposite edges have the
same external page. -/
section

variable {A : M} {o p a b x : V} {f : ℕ → V} {n : ℕ}

theorem bits8 (w : ℕ → ℤ) (range : 5 ≤ n ∧ n ≤ 12 ∧ n%2=0) (z3 : w 3 = 0)
    (last : w (n-2) = 0) (ones : ∀ i, 3 ≤ i → i+2 < n → w i = 1 ∨ w (i+1) = 1)
    (next : ∀ i, w i = 1 → w (i+1) = 1 → w (i+2) = 0 ∧ w (i+3) = 0)
    (prev : ∀ i, w (i+3) = 1 → w (i+2) = 1 → w i = 0) :
    n = 8 ∧ w 4 = 1 ∧ w 5 = 1 := by
  have w4 : w 4 = 1 := (ones 3 (by decide) (by omega)).resolve_left (by omega)
  rcases show n=6 ∨ n=8 ∨ n=10 ∨ n=12 by omega with rfl|rfl|rfl|rfl
  · norm_num at last; omega
  · norm_num at last
    exact ⟨rfl,w4,(ones 5 (by decide) (by decide)).resolve_right (by norm_num; omega)⟩
  · norm_num at last
    have w7 := (ones 7 (by decide) (by decide)).resolve_right (by norm_num; omega)
    have w6 := (ones 5 (by decide) (by decide)).resolve_left (fun y => by
      have r : w 7 = 0 := (next 4 w4 y).2; omega)
    have := prev 4 w7 w6
    omega
  norm_num at last
  have w9 := (ones 9 (by decide) (by decide)).resolve_right (by norm_num; omega)
  have aux : w 6 = 1 ∨ w 7 = 1 := ones 6 (by decide) (by decide)
  have w6 : w 6 = 1 := (ones 5 (by decide) (by decide)).resolve_left (fun y => by
    have r : w 6 = 0 ∧ w 7 = 0 := next 4 w4 y; omega)
  have w8 := (ones 7 (by decide) (by decide)).resolve_left (fun y => by
    have := prev 4 y w6; omega)
  have := prev 6 w9 w8
  omega

theorem Path.alternate (p : Path (upper A o) f) (d : deg A (f 0) = 12) (i : ℕ) :
    deg A (f i) = 12 - (↑(i%2):ℤ) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    have := (p.edge i).data.2.2.2
    omega

variable (q : Quiet A)
include q

theorem Circuit.upperLong (c : Circuit (upper A o) f n) (d : deg A (f 0) = 12) :
    5 ≤ n ∧ n ≤ 12 ∧ n%2=0 := by
  have z := c.periodic 0
  rw [zero_add] at z
  have r := c.alternate d n
  rw [z] at r
  have lon := c.long
  have bound : n ≤ 12 := by
    have sub : (Finset.range n).image f ⊆ redNeighbors A o := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact mem_redNeighbors.mpr (c.edge i).data.1.1
    have w := card_le_card sub
    rw [card_image_of_injOn (fun _ i _ j => c.distinct (mem_range.mp i) (mem_range.mp j)),card_range] at w
    have := card_redNeighbors q.h o
    have := (c.edge 0).data.2.2.1
    omega
  suffices n ≠ 4 by omega
  rintro rfl
  have e := (c.edge 0).high d
  have t := (c.edge 1).swap.high (by have := c.alternate d 2; norm_num at this; exact this)
  have a : A (f 0) (f 3) = 1 := by
    have s := (upperLink q o).edge (c.edge 3).swap
    rw [show 3+1=4 by rfl,z] at s
    exact s
  have b := (upperLink q o).edge (c.edge 2)
  have oy := (c.edge 3).data.1.1
  have j := e.clean q t (c.skip 0).symm (red_ne q.h oy).symm (c.skip 1).symm a b
  omega

theorem Circuit.twinEdge (c : Circuit (upper A o) f n)
    (d : deg A (f 0) = 12) (po : p ≠ o) (p0 : A p (f 0) = 1) (p1 : A p (f 1) = 1) :
    n = 8 ∧ A p (f 4) = 1 ∧ A p (f 5) = 1 := by
  have e := (c.edge 0).high d
  have t := ((e.reverse q.h).nextHigh q po p0 p1).1
  obtain ⟨y,dy,yo,cover⟩ := e.companion q t
  have far := c.upperLong q d
  have prev (i : ℕ) (v : A p (f (i+3)) = 1) (u : A p (f (i+2)) = 1) :
      A p (f i) = 0 :=
    ((c.edge (i+2)).swap.after q (c.edge (i+1)).swap (c.edge i).swap
      (c.skip (i+1)).symm (c.skip i).symm po v u).2
  have end0 : f (n-2+2) = f 0 := by
    rw [show n-2+2=0+n by omega,c.periodic]
  have end1 : f (n-2+3) = f 1 := by
    rw [show n-2+3=1+n by omega,c.periodic]
  have force (j : ℕ) (lo : 3 ≤ j) (hi : j+1 < n) (u : A p (f j) ≠ 1) :
      A y (f j) = 1 := by
    have oz := (c.edge j).data.1.1
    have a : A (f 0) (f j) = 0 := by
      apply (q.h.binary _ _).resolve_right
      intro r
      have b := (c.edge (n-1)).swap
      rw [show n-1+1=0+n by omega,c.periodic] at b
      have ne : f (n-1) ≠ f 1 := fun m => by
        have := c.distinct (by omega) (by omega) m; omega
      rcases (upperLink q o).fork q.h b (c.edge 0) ne oz r with h|h <;>
        have := c.distinct (by omega) (by omega) h <;> omega
    have b : A (f 1) (f j) = 0 := by
      apply (q.h.binary _ _).resolve_right
      intro r
      rcases (upperLink q o).pages q.h c.toPath 0 oz r with h|h <;>
        have := c.distinct (by omega) (by omega) h <;> omega
    exact cover _ oz a b ((q.h.binary _ _).resolve_right u)
  apply bits8 (fun i => A p (f i)) far
  · exact ((c.edge 0).after q (c.edge 1) (c.edge 2) (c.skip 0) (c.skip 1) po p0 p1).2
  · exact prev (n-2) (by rw [end1]; exact p1) (by rw [end0]; exact p0)
  · intro i hi hn
    by_contra! neg
    have d' := ((c.edge i).other q yo (force i hi (by omega) neg.1)
      (force (i+1) (by omega) (by omega) neg.2)).1
    omega
  · intro i
    exact (c.edge i).after q (c.edge (i+1)) (c.edge (i+2)) (c.skip i) (c.skip (i+1)) po
  exact prev

end

end LeapsInBounds.Proofs.B315
