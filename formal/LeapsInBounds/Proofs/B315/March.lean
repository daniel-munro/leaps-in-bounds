module

public import LeapsInBounds.Proofs.B315.Panel

@[expose] public section

namespace LeapsInBounds.Proofs.B315
open Finset LeapsInBounds.Proofs.BookRamseyWeighted
open Edge
set_option maxHeartbeats 2500000

/-! Choose a direction along the high sides and continue from tile to tile. -/
section
variable {A : M} {o x y z X Y Z r s u v w a b c d e i j k : V} (q : Law A)

structure Step (A : M) where
  x : V
  y : V
  z : V
  X : V
  Y : V
  Z : V
  p : Panel A x y z X Y Z
  left : deg A X = 12
  mid : deg A Y = 11
  right : deg A Z = 12

structure Follows (t s : Step A) (g : Bool) : Prop where
  a : s.x = t.Z
  b : s.y = if g then t.x else t.y
  c : s.z = if g then t.y else t.x
  d : s.X = t.z

structure March (A : M) where
  t : ℕ → Step A
  bits : ℕ → Bool
  link : ∀ i, Follows (t i) (t (i+1)) (bits i)

include q

theorem Panel.targets (p : Panel A x y z X Y Z) (l : deg A X=12) :
    (deg A Y=11 ∧ deg A Z=12) ∨ (deg A Z=11 ∧ deg A Y=12) := by
  have := p.turn.capDeg q
  have := p.turn.turn.capDeg q
  have := (p.turn.joint q).2.2.2.2
  by_cases r : deg A Z = 12
  · exact .inl ⟨p.low q l r,r⟩
  exact .inr (by omega)

theorem start (h : Tile A) : Nonempty (Step A) := by
  obtain ⟨x,y,z,X,Y,Z,p⟩ := panel q h
  have l := (p.joint q).2.2.2.2
  have a := p.capDeg q
  have b := p.turn.capDeg q
  by_cases c : deg A X=12
  · rcases p.targets q c with t|t
    · exact ⟨⟨x,y,z,X,Y,Z,p,c,t.1,t.2⟩⟩
    exact ⟨⟨x,z,y,X,Z,Y,p.flip q,c,t.1,t.2⟩⟩
  have d : deg A Y=12 := by omega
  rcases p.turn.targets q d with t|t
  · exact False.elim (c t.2)
  exact ⟨⟨y,x,z,Y,X,Z,p.turn.flip q,d,t.1,t.2⟩⟩

theorem nextStep (t : Step A) : ∃ s : Step A, ∃ g, Follows t s g := by
  obtain ⟨v,w,p⟩ := t.p.turn.go q t.right
  have f := p.turn
  rcases f.targets q t.p.dz with h|h
  · exact ⟨⟨t.Z,t.x,t.y,t.z,v,w,f,t.p.dz,h.1,h.2⟩,true,⟨rfl,rfl,rfl,rfl⟩⟩
  exact ⟨⟨t.Z,t.y,t.x,t.z,w,v,f.flip q,t.p.dz,h.1,h.2⟩,false,⟨rfl,rfl,rfl,rfl⟩⟩

theorem walk (h : Tile A) : Nonempty (March A) := by
  obtain ⟨s⟩ := start q h
  choose next flag H using nextStep q
  let t := Nat.rec (motive:=fun _ => Step A) s (fun _ r => next r)
  exact ⟨⟨t,fun i => flag (t i),fun i => H (t i)⟩⟩

omit q in
theorem March.roll (a : March A) (n : ℕ) : ∃ b : March A, ∀ i, b.bits i = a.bits (n+i) :=
  ⟨⟨fun i => a.t (n+i),fun i => a.bits (n+i),fun i => a.link (n+i)⟩,fun _ => rfl⟩

end

/-! Every finite window admits labels, with identifications allowed. -/
section
variable {A : M} {o x y z X Y Z r s u v w a b c d e i j k : V} (q : Law A)

structure Frame (A : M) (x y z X Y Z : V) : Prop where
  p : Panel A x y z X Y Z
  left : deg A X = 12
  mid : deg A Y = 11
  right : deg A Z = 12

structure Key where
  x : ℕ
  y : ℕ
  z : ℕ
  X : ℕ
  Y : ℕ
  Z : ℕ
deriving Repr

def key (w : List Bool) : ℕ → Key
  | 0 => ⟨0,1,2,3,4,5⟩
  | i+1 =>
    let k := key w i
    let g := w[i]?.getD false
    ⟨k.Z,if g then k.x else k.y,if g then k.y else k.x,k.z,k.Y+2,k.Z+2⟩

def Draw (A : M) (f : ℕ → V) (w : List Bool) : Prop :=
  ∀ i, i ≤ w.length → let k := key w i
    Frame A (f k.x) (f k.y) (f k.z) (f k.X) (f k.Y) (f k.Z)

def Shows (m : March A) (w : List Bool) (n : ℕ) : Prop :=
  ∀ i, i < w.length → w[i]? = some (m.bits (n+i))

def Unseen (A : M) (w : List Bool) := ∀ m : March A, ∀ n, ¬Shows m w n

namespace March
variable (m : March A)

def label : ℕ → V
  | 0 => (m.t 0).x
  | 1 => (m.t 0).y
  | 2 => (m.t 0).z
  | 3 => (m.t 0).X
  | j+4 => if j%2=0 then (m.t (j/2)).Y else (m.t (j/2)).Z

theorem realization {w : List Bool} (g : Shows m w 0) : Draw A m.label w := by
  have ind (i : ℕ) (l : i ≤ w.length) : let k := key w i
      m.label k.x=(m.t i).x ∧ m.label k.y=(m.t i).y ∧
      m.label k.z=(m.t i).z ∧ m.label k.X=(m.t i).X ∧ k.Y=2*i+4 ∧ k.Z=2*i+1+4 := by
    induction i with
    | zero => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    | succ i ih =>
      obtain ⟨x,y,z,X,Y,Z⟩ := ih (by omega)
      have a := m.link i
      have b := g i l
      rw [Nat.zero_add] at b
      simp only [key,b,Option.getD_some,Z,Y,a.a,a.b,a.c,a.d,z]
      have r : m.label (2*i+1+4) = (m.t i).Z := by
        rw [label,ite_eq_right (by omega),show (2*i+1)/2=i by omega]
      cases m.bits i <;> simp [x,y,r] <;> omega
  intro i l
  obtain ⟨x,y,z,X,Y,Z⟩ := ind i l
  have r : m.label (2*i+1+4) = (m.t i).Z := by
    rw [label,ite_eq_right (by omega),show (2*i+1)/2=i by omega]
  have u : m.label (2*i+4) = (m.t i).Y := by
    rw [label,ite_eq_left (by omega),show (2*i)/2=i by omega]
  simp only [x,y,z,X,Y,Z,r,u]
  exact ⟨(m.t i).p,(m.t i).left,(m.t i).mid,(m.t i).right⟩

end March

theorem undrawn (w : List Bool) (e : ∀ f, Draw A f w → False) : Unseen A w := by
  intro m n s
  obtain ⟨r,k⟩ := m.roll n
  apply e r.label
  refine r.realization (fun i h => ?_)
  rw [Nat.zero_add,k]
  exact s i h

theorem Unseen.prefix {w t : List Bool} (h : Unseen A w) : Unseen A (w++t) := by
  intro m n u
  apply h m n
  intro i hi
  simpa only [List.getElem?_append_left hi] using u i (by simp; omega)

theorem Unseen.suffix {w t : List Bool} (h : Unseen A t) : Unseen A (w++t) := by
  intro m n u
  apply h m (n+w.length)
  intro i hi
  have := u (w.length+i) (by simp; omega)
  rwa [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,← Nat.add_assoc] at this

theorem extendRight {w : List Bool} (a : Unseen A (w++[false])) (b : Unseen A (w++[true])) :
    Unseen A w := by
  intro m n s
  have r : Shows m (w++[m.bits (n+w.length)]) n := by
    intro i hi
    by_cases h : i<w.length
    · rw [List.getElem?_append_left h]
      exact s i h
    have e : i=w.length := by simp at hi; omega
    rw [e,List.getElem?_append_right (by omega),Nat.sub_self]
    rfl
  cases h : m.bits (n+w.length)
  · rw [h] at r; exact a m n r
  · rw [h] at r; exact b m n r

end

/-! Matching expressed symmetrically in the two adjacent frames. -/
section
variable {A : M} {o x y z X Y Z r s u v w a b c d e i j k : V} (q : Law A)

structure Bij (A : M) (x y z a b c d : V) : Prop where
  one : ∀ v ∈ blank A x y z, A a v + A b v + (A c v + A d v) = 1
  uniq : ∀ t, t=a ∨ t=b ∨ t=c ∨ t=d →
    ∀ u v, u ∈ blank A x y z → v ∈ blank A x y z → A t u=1 → A t v=1 → u=v

theorem Bij.left (t : Bij A x y z a b c d) : Bij A x y z b a c d :=
  ⟨fun v g => by rw [add_comm (A b v),t.one v g],fun _ k => t.uniq _ (by tauto)⟩
theorem Bij.right (t : Bij A x y z a b c d) : Bij A x y z a b d c :=
  ⟨fun v g => by rw [add_comm (A d v),t.one v g],fun _ k => t.uniq _ (by tauto)⟩

include q

theorem matchLR (p : Panel A x y z X Y Z) (l : Panel A X y z x a b)
    (r : Panel A x y Z c d z) : Bij A x y z a b c d := by
  refine ⟨fun v g => (p.matching q l r v g).1,?_⟩
  intro w h
  have L := (p.turn.turn.double q l.turn.turn).1
  have R := (p.turn.double q r.turn).1
  rw [rotateBlank (x:=z) (y:=x) (z:=y)] at L
  rw [←rotateBlank (x:=x) (y:=y) (z:=z)] at R
  have s : (∑ v ∈ blank A x y z, A w v)=1 := by
    rcases h with h|h|h|h <;> subst w
    · exact L.1
    · exact L.2
    · exact R.1
    exact R.2
  obtain ⟨v,_,_,f⟩ := Panel.one (x:=x) (y:=y) (z:=z) q w s
  exact fun i j g k r t => (f i g r).trans (f j k t).symm

theorem matchLL (p : Panel A x y z X Y Z) (l : Panel A X z y x a b)
    (r : Panel A x y Z c d z) : Bij A x y z a b c d :=
  (matchLR q p (l.flip q) r).left

theorem matchRL (p : Panel A x y z X Y Z) (l : Panel A X y z x a b)
    (r : Panel A y x Z c d z) : Bij A x y z a b c d :=
  (matchLR q p l (r.turn.turn.flip q).turn).right

theorem matchRR (p : Panel A x y z X Y Z) (l : Panel A X z y x a b)
    (r : Panel A y x Z c d z) : Bij A x y z a b c d :=
  (matchRL q p (l.flip q) r).left

namespace Bij

variable (t : Bij A x y z a b c d)
include t

omit q in
theorem some (g : v ∈ blank A x y z) (m : A a v=0) (n : A b v=0) (o : A c v=0) (p : A d v=0) :
    False := by have := t.one v g; omega

theorem ab (g : v ∈ blank A x y z) (m : A a v=1) (n : A b v=1) :
    False := by have := t.one v g; have := q.h.binary c v; have := q.h.binary d v; omega

theorem ac (g : v ∈ blank A x y z) (m : A a v=1) (n : A c v=1) :
    False := by have := t.one v g; have := q.h.binary b v; have := q.h.binary d v; omega

theorem ad (g : v ∈ blank A x y z) (m : A a v=1) (n : A d v=1) :
    False := by have := t.one v g; have := q.h.binary b v; have := q.h.binary c v; omega

theorem bc (g : v ∈ blank A x y z) (m : A b v=1) (n : A c v=1) :
    False := by have := t.one v g; have := q.h.binary a v; have := q.h.binary d v; omega

theorem bd (g : v ∈ blank A x y z) (m : A b v=1) (n : A d v=1) :
    False := by have := t.one v g; have := q.h.binary a v; have := q.h.binary c v; omega

theorem cd (g : v ∈ blank A x y z) (m : A c v=1) (n : A d v=1) :
    False := by have := t.one v g; have := q.h.binary a v; have := q.h.binary b v; omega

omit q in
theorem uniqueA (h : u ∈ blank A x y z) (g : v ∈ blank A x y z)
    (m : A a u=1) (n : A a v=1) (ne : u ≠ v) : False :=
  ne (t.uniq _ (.inl rfl) _ _ h g m n)
end Bij

end

/-! The missed vertex seen by a tip on either side of a fixed pivot. -/
section
variable {A : M} {o x y z X Y Z r s u v w a b c d e i j k : V} (q : Law A)

noncomputable def tipPoint (A : M) (x y z t : V) : V :=
  if h : ∃ v ∈ blank A x y z, A t v=1 then h.choose else 0

theorem tipExists {t : V} (q : Law A)
    (e : (∑ v ∈ blank A x y z, A t v)=1) :
    tipPoint A x y z t ∈ blank A x y z ∧ A t (tipPoint A x y z t)=1 := by
  obtain ⟨v,g,a,_⟩ := Panel.one (x:=x) (y:=y) (z:=z) q t e
  have h : ∃ w ∈ blank A x y z, A t w=1 := ⟨v,g,a⟩
  rw [tipPoint,dite_eq_left h]
  exact h.choose_spec

include q

theorem leftPoint (p : Panel A x y z X Y Z) (l : Panel A X z y x a b) :
    tipPoint A x y z b ∈ blank A x y z ∧ A b (tipPoint A x y z b)=1 := by
  have L := (p.turn.turn.double q (l.flip q).turn.turn).1
  rw [rotateBlank (x:=z) (y:=x) (z:=y)] at L
  exact tipExists q L.1

theorem rightPoint (p : Panel A x y z X Y Z) (r : Panel A y x Z c d z) :
    tipPoint A x y z c ∈ blank A x y z ∧ A c (tipPoint A x y z c)=1 := by
  have R := (p.turn.double q (r.turn.turn.flip q).turn.turn).1
  rw [←rotateBlank (x:=x) (y:=y) (z:=z)] at R
  exact tipExists q R.2

theorem pointsBlue (x y a b c : V)
    (xa : A x a=1) (ya : A y a=1) (xb : A x b=1) (yb : A y b=1)
    (n : a≠b) (m : a≠c) (k : b≠c) (p : A x c=1) (r : A y c=1) : A x y=0 := by
  rcases q.h.binary x y with h|h
  · exact h
  exact False.elim ((onlyPages q.h (fullOfPages q.h h xa ya xb yb n) xa ya xb yb n p r).elim
    (Ne.symm m) (Ne.symm k))

end

/-! Ground implications used when tracing marked faces. Each instance is an ordinary theorem application. -/
section
variable {A : M} {o x y z X Y Z r s u v w a b c d e i j k : V} (q : Law A)

namespace Local
def yes (A : M) (x y : V) := A x y=1
def no (A : M) (x y : V) := A x y=0
def same (x y : V) := x=y
def diff (x y : V) := x≠y
def inside (A : M) (x y z v : V) := v ∈ blank A x y z
def away (A : M) (x y z v : V) := v ∉ blank A x y z

theorem closeR (a : yes A x y) (b : no A x y) : False := by unfold yes at a; unfold no at b; omega
theorem closeE (a : same x y) (b : diff x y) : False := b a
theorem closeG (a : inside A x y z v) (b : away A x y z v) : False := b a
theorem posR (q : Law A) (f : no A x y → False) : yes A x y := (q.h.binary x y).resolve_left f
theorem negR (q : Law A) (f : yes A x y → False) : no A x y := (q.h.binary x y).resolve_right f
theorem posE (f : diff x y → False) : same x y := by by_contra h; exact f h
theorem negE (f : same x y → False) : diff x y := f
theorem posG (f : away A x y z v → False) : inside A x y z v := by by_contra h; exact f h
theorem negG (f : inside A x y z v → False) : away A x y z v := f
theorem yesSym (q : Law A) (f : yes A x y) : yes A y x := rev q.h f
theorem noSym (q : Law A) (f : no A x y) : no A y x := rev q.h f
theorem eqSym (f : same x y) : same y x := Eq.symm f
theorem neSym (f : diff x y) : diff y x := Ne.symm f
theorem eqRefl (x : V) : same x x := rfl
theorem diag (q : Law A) (x : V) : no A x x := q.h.loopless x
theorem grade (d : deg A x=12) (l : deg A y=11) : diff x y := by intro e; subst y; omega
theorem agree (e : same x y) (a : yes A x v) (b : no A y v) : False := by
  have : x=y := e
  subst y
  exact closeR a b
theorem atFrame {f : ℕ → V} {w : List Bool} (p : Draw A f w) (i : ℕ)
    (h : decide (i ≤ w.length)=true) : let t:=key w i
    Frame A (f t.x) (f t.y) (f t.z) (f t.X) (f t.Y) (f t.Z) := p i (of_decide_eq_true h)

theorem gap (a : no A x v) (b : no A y v) (c : no A z v) (d : away A x y z v) : False :=
  d (memBlank.mpr ⟨a,b,c⟩)
theorem off1 (g : inside A x y z v) (a : yes A x v) : False := closeR a (memBlank.mp g).1
theorem off2 (g : inside A x y z v) (a : yes A y v) : False := closeR a (memBlank.mp g).2.1
theorem off3 (g : inside A x y z v) (a : yes A z v) : False := closeR a (memBlank.mp g).2.2
theorem to1 (p : Panel A x y z X Y Z) (g : inside A x y z v) (a : no A X v) : False :=
  closeR (p.gap g).1 a
theorem to2 (p : Panel A x y z X Y Z) (g : inside A x y z v) (a : no A Y v) : False :=
  closeR (p.gap g).2.1 a
theorem to3 (p : Panel A x y z X Y Z) (g : inside A x y z v) (a : no A Z v) : False :=
  closeR (p.gap g).2.2 a

include q
theorem full (p : Panel A x y z X Y Z) (a : yes A x v) (b : yes A y v)
    (c : diff z v) (d : diff Z v) : False :=
  (onlyPages q.h p.r.ab p.r.ax.1 p.r.bx.1 p.r.ay.1 p.r.by'.1 p.r.ne a b).elim
    (Ne.symm c) (Ne.symm d)

theorem cap3 (p : Panel A x y z X Y Z) (a : yes A X v) (b : yes A Y v)
    (c : diff z v) (d : away A x y z v) : False :=
  d ((p.commonPlace q a b).resolve_left (Ne.symm c))

theorem cap1 (p : Panel A x y z X Y Z) (a : yes A Y v) (b : yes A Z v)
    (c : diff x v) (d : away A x y z v) : False :=
  d (by rw [rotateBlank]; exact (p.turn.commonPlace q a b).resolve_left (Ne.symm c))

theorem cap2 (p : Panel A x y z X Y Z) (a : yes A Z v) (b : yes A X v)
    (c : diff y v) (d : away A x y z v) : False :=
  d (by rw [←rotateBlank]; exact (p.turn.turn.commonPlace q a b).resolve_left (Ne.symm c))

theorem separate (p : Panel A x y z X Y Z) (g : inside A x y z u) (f : inside A x y z v)
    (a : yes A u v) : False := closeR a (p.independent q g f)

omit q in
theorem adj (p : Panel A x y z X Y Z) : yes A x y := p.r.ab.1
omit q in
theorem opp (p : Panel A x y z X Y Z) : no A x X := p.l.blue
omit q in
theorem left (p : Panel A x y z X Y Z) : yes A x Y := p.m.by'.1
omit q in
theorem right (p : Panel A x y z X Y Z) : yes A x Z := p.r.ay.1
theorem free (p : Panel A x y z X Y Z) : no A X Y := p.apart q

end Local

end

/-! Reverse uniqueness for the four positions. -/
section
variable {A : M} {o x y z X Y Z r s u v w a b c d e i j k : V} (q : Law A)

namespace Bij
variable (t : Bij A x y z a b c d)
include t
theorem uniqueB (h : u ∈ blank A x y z) (g : v ∈ blank A x y z)
    (m : A b u=1) (n : A b v=1) (ne : u ≠ v) : False :=
  ne (t.uniq _ (.inr (.inl rfl)) _ _ h g m n)
theorem uniqueC (h : u ∈ blank A x y z) (g : v ∈ blank A x y z)
    (m : A c u=1) (n : A c v=1) (ne : u ≠ v) : False :=
  ne (t.uniq _ (.inr (.inr (.inl rfl))) _ _ h g m n)
theorem uniqueD (h : u ∈ blank A x y z) (g : v ∈ blank A x y z)
    (m : A d u=1) (n : A d v=1) (ne : u ≠ v) : False :=
  ne (t.uniq _ (.inr (.inr (.inr rfl))) _ _ h g m n)
end Bij

theorem unDrawn {w : List Bool} (u : ∀ f, Draw A f w → False) : Unseen A w := undrawn w u

end

/-! Each row function has an integer lower bound on its total. Nonpositive rows cannot have a positive total. -/
section
variable {A : M} {o x y z X Y Z r s u v w a b c d e i j k : V} (q : Law A)

structure Credit where
  row : V → ℤ
  val : ℤ
  le : val ≤ ∑ v, row v

namespace Credit

def plus (a b : Credit) : Credit := ⟨fun v => a.row v + b.row v,a.val+b.val,
  by rw [sum_add_distrib]; exact add_le_add a.le b.le⟩

def flat (n : ℤ) : Credit := ⟨fun _ => n,34*n,by simp⟩

def mark (x : V) (n : ℤ) : Credit := ⟨fun v => if x=v then n else 0,n,by simp⟩

def col (A : M) (x : V) (d n : ℤ) (dx : deg A x = d) : Credit :=
  ⟨fun v => n*A x v,n*d,by rw [←mul_sum,←dx]; exact le_rfl⟩

def cap (A : M) (x y : V) (c : ℤ) (n : ℕ) (h : common A x y ≤ c) (q : Law A) : Credit :=
  ⟨fun v => -(n:ℤ)*(A x v*A y v),-(n:ℤ)*c,by
    rw [←mul_sum,←cross q.h]
    exact mul_le_mul_of_nonpos_left h (by omega)⟩

def crossMiss (A : M) (x y : V) (d : ℤ) (dy : deg A y=d) (q : Law A) (ne : x≠y)
    (miss : A x y=0) : Credit :=
  ⟨fun v => A x v-A x v*A y v,18-d,by
    rw [sum_sub_distrib,←cross q.h]
    change 18-d ≤ deg A x-common A x y
    have := blueBound q.h ne miss
    omega⟩

theorem endgame (a : Credit) (p : decide (0 < a.val)=true)
    (b : ∀ v, a.row v ≤ 0) : False :=
  (not_lt.mpr (a.le.trans (sum_nonpos fun v _ => b v))) (of_decide_eq_true p)

theorem finalRow (a : Credit) (v : V) (k : ℤ) (h : a.row v ≤ k) (p : decide (k ≤ 0)=true) :
    a.row v ≤ 0 := h.trans (of_decide_eq_true p)

theorem split (a b : Credit) (v : V) (k l : ℤ) (h : a.row v ≤ k) (g : b.row v ≤ l) :
    (plus a b).row v ≤ k+l := add_le_add h g

theorem atPoint (a : Credit) (x v : V) (e : x=v) (h : a.row x ≤ 0) : a.row v ≤ 0 := e ▸ h
theorem flatRow (n : ℤ) (v : V) : (flat n).row v ≤ n := le_rfl
theorem here (x v : V) (n : ℤ) (e : x=v) : (mark x n).row v ≤ n := by simp [mark,e]
theorem there (x v : V) (n : ℤ) (e : x≠v) : (mark x n).row v ≤ 0 := by simp [mark,e]

theorem redCap (A : M) (q : Law A) (x y : V) (e : A x y=1) : common A x y ≤ 2 :=
  q.h.red_cap _ _ e

theorem lowCap (A : M) (q : Law A) (x y : V) (dx : deg A x=11) (dy : deg A y=11)
    (n : x ≠ y) : common A x y ≤ 4 := by
  rcases q.h.binary x y with b|r
  · have := blueBound q.h n b; omega
  have := q.h.red_cap _ _ r
  omega

variable (A : M) (x y : V)
theorem colRed (d n : ℤ) (dx : deg A x=d) (v : V) (p : A x v=1) :
    (col A x d n dx).row v ≤ n := by simp [col,p]
theorem colBlue (d n : ℤ) (dx : deg A x=d) (v : V) (p : A x v=0) :
    (col A x d n dx).row v ≤ 0 := by simp [col,p]

theorem capHit (c : ℤ) (n : ℕ) (h : common A x y ≤ c) (q : Law A)
    (v : V) (a : A x v=1) (b : A y v=1) : (cap A x y c n h q).row v ≤ -(n:ℤ) := by
  simp [cap,a,b]
theorem capSafe (c : ℤ) (n : ℕ) (h : common A x y ≤ c) (q : Law A)
    (v : V) : (cap A x y c n h q).row v ≤ 0 := by
  rcases q.h.binary x v with a|a <;> rcases q.h.binary y v with b|b <;> simp [cap,a,b]

theorem avoidFirst (d : ℤ) (dy : deg A y=d) (q : Law A) (ne : x≠y) (miss : A x y=0)
    (v : V) (a : A x v=0) : (crossMiss A x y d dy q ne miss).row v ≤ 0 := by
  simp [crossMiss,a]
theorem avoidSecond (d : ℤ) (dy : deg A y=d) (q : Law A) (ne : x≠y) (miss : A x y=0)
    (v : V) (a : A y v=1) : (crossMiss A x y d dy q ne miss).row v ≤ 0 := by
  simp [crossMiss,a]
theorem avoidSafe (d : ℤ) (dy : deg A y=d) (q : Law A) (ne : x≠y) (miss : A x y=0)
    (v : V) : (crossMiss A x y d dy q ne miss).row v ≤ 1 := by
  rcases q.h.binary x v with a|a <;> rcases q.h.binary y v with b|b <;> simp [crossMiss,a,b]

theorem colMax (d n : ℤ) (dx : deg A x=d) (q : Law A) (v : V) :
    (col A x d n dx).row v ≤ max n 0 := by
  rcases q.h.binary x v with a|a <;> simp [col,a]

theorem twoRows (a : Credit) (v : V) (P Q : Prop) (h : (P → False) → Q)
    (p : P → a.row v ≤ 0) (r : Q → a.row v ≤ 0) : a.row v ≤ 0 := by
  by_cases t : P
  · exact p t
  exact r (h t)

theorem empty (a : Credit) (v : V) (h : False) : a.row v ≤ 0 := h.elim

theorem pageLimit (A : M) (q : Law A) (x y a b v : V)
    (xa : A x a=1) (ya : A y a=1) (xb : A x b=1) (yb : A y b=1)
    (n : a≠b) (m : a≠v) (k : b≠v) (e : A x y=1) (p : A x v=1) (r : A y v=1) : False :=
  (onlyPages q.h (fullOfPages q.h e xa ya xb yb n) xa ya xb yb n p r).elim (Ne.symm m) (Ne.symm k)

end Credit

end

end LeapsInBounds.Proofs.B315
