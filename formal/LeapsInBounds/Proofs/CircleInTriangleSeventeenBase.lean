import LeapsInBounds.Proofs.CircleInTriangleBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
A strict improvement of the Melissen–Schuur arrangement gives 17 separated
points in a triangle of side 327680. This module establishes the reduction
to occupied cells, the inequalities used by the search and a local estimate.
Prepared by OpenAI Codex for Leaps in Bounds.
-/

namespace T17
open LeapsInBounds LeapsInBounds.CircleInTriangle LeapsInBounds.Proofs.CircleInTriangleBasic

structure Pt where
  x : ℝ
  y : ℝ
  z : ℝ

noncomputable def L : ℝ := 3 + √3
noncomputable def rho : ℝ := 327680 / L

def InTri (p : Pt) : Prop :=
  0 ≤ p.x ∧ 0 ≤ p.y ∧ 0 ≤ p.z ∧ p.x+p.y+p.z=327680

def Far (p q : Pt) : Prop :=
  2*rho^2 < (p.x-q.x)^2+(p.y-q.y)^2+(p.z-q.z)^2

structure Box where
  x : ℕ
  y : ℕ
  z : ℕ
  u : ℕ
  v : ℕ
  w : ℕ
deriving Inhabited

def Inside (b : Box) (p : Pt) : Prop :=
  b.x ≤ p.x ∧ b.y ≤ p.y ∧ b.z ≤ p.z ∧ p.x ≤ b.u ∧ p.y ≤ b.v ∧ p.z ≤ b.w

def ok2 (a b : ℕ) : Bool := decide (a*a+b*b ≤ 4795137577+a*b)

def close (s t : Box) : Bool :=
  ok2 (s.u-t.x) (t.v-s.y) && ok2 (s.u-t.x) (t.w-s.z) &&
  ok2 (s.v-t.y) (t.u-s.x) && ok2 (s.v-t.y) (t.w-s.z) &&
  ok2 (s.w-t.z) (t.u-s.x) && ok2 (s.w-t.z) (t.v-s.y)

theorem length_pos : 0 < L := by
  unfold L
  positivity

theorem rho_pos : 0 < rho := div_pos (by norm_num) length_pos

theorem rho_sq : (4795137577 : ℝ) ≤ rho^2 := by
  have h3 : √(3:ℝ) ≤ 1732050807569/1000000000000 := Real.sqrt_le_iff.mpr (by norm_num)
  have hr : (6924693189595:ℝ)/100000000 ≤ rho := by
    apply (le_div_iff₀ length_pos).mpr
    unfold L
    linarith only [h3]
  have hs := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 6924693189595/100000000) hr
  nlinarith only [hs]

theorem normalize {s : ℝ} {p : Fin 17 → Plane} (pack : IsPacking s p)
    (short : s < 6+4*√3) :
    ∃ f : Fin 17 → Pt, (∀ i, InTri (f i)) ∧ ∀ i j, i ≠ j → Far (f i) (f j) := by
  have pairBound (i j : Fin 17) (hij : i ≠ j) :
      6 ≤ (a (p i)-a (p j))^2 + (b (p i)-b (p j))^2 + (c s (p i)-c s (p j))^2 := by
    have hd := four_le_dist_sq pack hij
    rw [dist_sq s] at hd
    linarith only [hd]
  obtain ⟨a₀,b₀,c₀⟩ := nonneg (pack.2.1 0)
  obtain ⟨a₁,b₁,c₁⟩ := nonneg (pack.2.1 1)
  have sum₀ := a_add_b_add_c s (p 0)
  have sum₁ := a_add_b_add_c s (p 1)
  have hpos : 0 < h s := by
    have hnon : 0 ≤ h s := by linarith only [a₀,b₀,c₀,sum₀]
    rcases hnon.eq_or_lt with he | he
    · have hcap := core a₀ b₀ c₀ a₁ b₁ c₁ sum₀ sum₁
      rw [← he] at hcap
      linarith only [hcap, pairBound 0 1 (by decide)]
    · exact he
  have hsmall : h s < √3 * L := by
    by_contra! hbig
    have hside := le_side hbig
    unfold L at hside
    linarith only [short, hside]
  let t : ℝ := 327680 / h s
  have htpos : 0 < t := div_pos (by norm_num) hpos
  have hsum : t * h s = 327680 := div_mul_cancel₀ _ hpos.ne'
  have rsum : rho * L = 327680 := div_mul_cancel₀ _ length_pos.ne'
  have hscale : rho < √3*t := by
    have hscaled : rho*h s < (√3*t)*h s := calc
      rho*h s < rho*(√3*L) := mul_lt_mul_of_pos_left hsmall rho_pos
      _ = √3*(rho*L) := by ring
      _ = (√3*t)*h s := by rw [rsum, mul_assoc, hsum]
    exact lt_of_mul_lt_mul_right hscaled hpos.le
  have hsq : rho^2 < 3*t^2 := calc
    rho^2 < (√3*t)^2 := by
      have hsumpos := add_pos (mul_pos sqrt3_pos htpos) rho_pos
      nlinarith only [mul_pos (sub_pos.mpr hscale) hsumpos]
    _ = 3*t^2 := by rw [mul_pow, pow_two (√3), sqrt3_mul_self]
  refine ⟨fun i => ⟨t*a (p i), t*b (p i), t*c s (p i)⟩, ?_, ?_⟩
  · intro i
    obtain ⟨ha,hb,hc⟩ := nonneg (pack.2.1 i)
    refine ⟨mul_nonneg htpos.le ha, mul_nonneg htpos.le hb, mul_nonneg htpos.le hc, ?_⟩
    change t*a (p i) + t*b (p i) + t*c s (p i) = 327680
    rw [← mul_add, ← mul_add, a_add_b_add_c, hsum]
  · intro i j hij
    change 2*rho^2 < (t*a (p i)-t*a (p j))^2 + (t*b (p i)-t*b (p j))^2 +
      (t*c s (p i)-t*c s (p j))^2
    calc
      2*rho^2 < t^2*6 := by linarith only [hsq]
      _ ≤ t^2*_ := mul_le_mul_of_nonneg_left (pairBound i j hij) (sq_nonneg t)
      _ = _ := by ring

/-- Truncated subtraction of natural endpoints is still an upper bound
when the signed coordinate difference is negative. -/
private theorem endpoint_gap {p q : ℝ} {u l : ℕ}
    (hp : p ≤ (u : ℝ)) (hq : (l : ℝ) ≤ q) :
    p-q ≤ ((u-l : ℕ) : ℝ) := by
  by_cases h : l ≤ u
  · rw [Nat.cast_sub h]
    linarith
  · have e : u-l = 0 := by omega
    have h' : (u : ℝ) ≤ l := by exact_mod_cast (show u ≤ l by omega)
    rw [e,Nat.cast_zero]
    linarith

/-- For ordered differences x ≥ y ≥ z of zero sum, increase the two
extreme magnitudes to their box bounds. The linear part of this change
has coefficients x-y and y-z; the remaining quadratic form is positive
semidefinite for arbitrary changes. -/
private theorem ordered_distance {x y z : ℝ} {A B : ℕ}
    (hs : x+y+z=0) (hy : y ≤ x) (hz : z ≤ y)
    (ha : x ≤ (A : ℝ)) (hb : -z ≤ (B : ℝ)) (ok : ok2 A B = true) :
    x^2+y^2+z^2 ≤ 2*rho^2 := by
  have hn : A*A+B*B ≤ 4795137577+A*B := of_decide_eq_true ok
  have hr : (A : ℝ)*A+(B : ℝ)*B ≤ 4795137577+(A : ℝ)*B := by exact_mod_cast hn
  have ey : y = -x-z := by linarith
  subst y
  have hA : 0 ≤ (A : ℝ)-x := by linarith only [ha]
  have hB : 0 ≤ (B : ℝ)+z := by linarith only [hb]
  have dx : 0 ≤ 2*x+z := by linarith only [hy]
  have dz : 0 ≤ -2*z-x := by linarith only [hz]
  have quad : 0 ≤ ((A : ℝ)-x)^2 - ((A : ℝ)-x)*((B : ℝ)+z) + ((B : ℝ)+z)^2 := by
    nlinarith only [sq_nonneg (((A : ℝ)-x)-((B : ℝ)+z)),
      sq_nonneg ((A : ℝ)-x),sq_nonneg ((B : ℝ)+z)]
  nlinarith only [hr,rho_sq,quad,mul_nonneg dx hA,mul_nonneg dz hB]

theorem close_sound {s t : Box} {p q : Pt}
    (hp : InTri p) (hq : InTri q) (hs : Inside s p) (ht : Inside t q)
    (hc : close s t = true) : ¬ Far p q := by
  obtain ⟨lx,ly,lz,ux,uy,uz⟩ := hs
  obtain ⟨lx',ly',lz',ux',uy',uz'⟩ := ht
  let x := p.x-q.x
  let y := p.y-q.y
  let z := p.z-q.z
  have hsum : x+y+z=0 := by dsimp [x,y,z]; linarith only [hp.2.2.2,hq.2.2.2]
  have px : x ≤ ((s.u-t.x : ℕ) : ℝ) := endpoint_gap ux lx'
  have py : y ≤ ((s.v-t.y : ℕ) : ℝ) := endpoint_gap uy ly'
  have pz : z ≤ ((s.w-t.z : ℕ) : ℝ) := endpoint_gap uz lz'
  have nx : -x ≤ ((t.u-s.x : ℕ) : ℝ) := by dsimp [x]; linarith only [endpoint_gap ux' lx]
  have ny : -y ≤ ((t.v-s.y : ℕ) : ℝ) := by dsimp [y]; linarith only [endpoint_gap uy' ly]
  have nz : -z ≤ ((t.w-s.z : ℕ) : ℝ) := by dsimp [z]; linarith only [endpoint_gap uz' lz]
  simp only [close,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨oxy,oxz⟩,oyx⟩,oyz⟩,ozx⟩,ozy⟩ := hc
  intro far
  change 2*rho^2 < x^2+y^2+z^2 at far
  rcases le_total y x with hyx | hxy
  · rcases le_total z y with hzy | hyz
    · have h := ordered_distance hsum hyx hzy px nz oxz
      linarith only [far,h]
    · rcases le_total z x with hzx | hxz
      · have h := ordered_distance (by linarith only [hsum]) hzx hyz px ny oxy
        linarith only [far,h]
      · have h := ordered_distance (by linarith only [hsum]) hxz hyx pz ny ozy
        linarith only [far,h]
  · rcases le_total z x with hzx | hxz
    · have h := ordered_distance (by linarith only [hsum]) hxy hzx py nz oyz
      linarith only [far,h]
    · rcases le_total z y with hzy | hyz
      · have h := ordered_distance (by linarith only [hsum]) hzy hxz py nx oyx
        linarith only [far,h]
      · have h := ordered_distance (by linarith only [hsum]) hyz hxy pz nx ozx
        linarith only [far,h]

noncomputable def A : Pt := ⟨0,0,327680⟩
noncomputable def B : Pt := ⟨0,327680,0⟩
noncomputable def C : Pt := ⟨327680,0,0⟩

private lemma sector_bound {u v u' v' r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : 0 ≤ u') (hv' : 0 ≤ v') (hp : u^2 + u*v + v^2 ≤ r)
    (hq : u'^2 + u'*v' + v'^2 ≤ r) :
    (u-u')^2 + (u-u')*(v-v') + (v-v')^2 ≤ r := by
  have square_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a^2 ≤ b^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (add_nonneg ha (ha.trans hab))]
  have ordered {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
      (hp' : a^2 + a*b + b^2 ≤ r) (hq' : c^2 + c*d + d^2 ≤ r) (hca : c ≤ a) :
      (a-c)^2 + (a-c)*(b-d) + (b-d)^2 ≤ r := by
    have hx : 0 ≤ a-c := sub_nonneg.mpr hca
    have hxa : a-c ≤ a := by linarith
    have hxx := square_le hx hxa
    rcases le_total d b with hdb | hbd
    · have hy : 0 ≤ b-d := sub_nonneg.mpr hdb
      have hyb : b-d ≤ b := by linarith
      have hxy := mul_le_mul hxa hyb hy ha
      linarith only [hxx, hxy, square_le hy hyb, hp']
    · have hy : 0 ≤ d-b := sub_nonneg.mpr hbd
      have hyy := square_le hy (show d-b ≤ d by linarith)
      rcases le_total (a-c) (d-b) with hxy | hyx
      · nlinarith only [mul_nonneg hx (sub_nonneg.mpr hxy), hyy,
          sq_nonneg c, mul_nonneg hc hd, hq']
      · nlinarith only [mul_nonneg hy (sub_nonneg.mpr hyx), hxx,
          sq_nonneg b, mul_nonneg ha hb, hp']
  rcases le_total u' u with h | h
  · exact ordered hu hv hu' hv' hp hq h
  · nlinarith only [ordered hu' hv' hu hv hq hp h]

-- Express squared distance in the two coordinates that vanish at the vertex.
private lemma sector_diameter {x y z X Y Z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hs : x+y+z = 327680) (hS : X+Y+Z = 327680)
    (hp : x^2+y^2+(z-327680)^2 ≤ 2*rho^2)
    (hq : X^2+Y^2+(Z-327680)^2 ≤ 2*rho^2) :
    (x-X)^2+(y-Y)^2+(z-Z)^2 ≤ 2*rho^2 := by
  have ez : z = 327680-x-y := by linarith only [hs]
  have eZ : Z = 327680-X-Y := by linarith only [hS]
  rw [ez] at hp ⊢
  rw [eZ] at hq ⊢
  have base : x^2 + x*y + y^2 ≤ rho^2 := by nlinarith only [hp]
  have base' : X^2 + X*Y + Y^2 ≤ rho^2 := by nlinarith only [hq]
  nlinarith only [sector_bound hx hy hX hY base base']

private noncomputable def vertex (v : Fin 3) : Pt := ![A,B,C] v

private lemma sector_close (p q : Pt) (hp : InTri p) (hq : InTri q) (v : Fin 3)
    (np : ¬ Far p (vertex v)) (nq : ¬ Far q (vertex v)) : ¬ Far p q := by
  obtain ⟨px,py,pz,ps⟩ := hp
  obtain ⟨qx,qy,qz,qs⟩ := hq
  unfold Far at np nq ⊢
  have bp := le_of_not_gt np
  have bq := le_of_not_gt nq
  apply not_lt_of_ge
  fin_cases v
  · norm_num [vertex,A] at bp bq
    exact sector_diameter px py qx qy ps qs bp bq
  · norm_num [vertex,B] at bp bq
    have d := sector_diameter px pz qx qz
      (show p.x+p.z+p.y=327680 by linarith only [ps])
      (show q.x+q.z+q.y=327680 by linarith only [qs])
      (by linarith only [bp]) (by linarith only [bq])
    linarith only [d]
  · norm_num [vertex,C] at bp bq
    have d := sector_diameter py pz qy qz
      (show p.y+p.z+p.x=327680 by linarith only [ps])
      (show q.y+q.z+q.x=327680 by linarith only [qs])
      (by linarith only [bp]) (by linarith only [bq])
    linarith only [d]

theorem corners (f : Fin 17 → Pt) (h : ∀ i, InTri (f i))
    (far : ∀ i j, i ≠ j → Far (f i) (f j)) :
    ∃ g : Fin 14 → Pt,
      (∀ i, InTri (g i) ∧ Far (g i) A ∧ Far (g i) B ∧ Far (g i) C) ∧
      ∀ i j, i ≠ j → Far (g i) (g j) := by
  classical
  -- Pick at most one exception for each vertex. A vacant sector needs no
  -- exception; using index zero there can only shrink the retained set.
  let owner (v : Fin 3) : Fin 17 :=
    if e : ∃ i, ¬ Far (f i) (vertex v) then Classical.choose e else 0
  have owns (i : Fin 17) (v : Fin 3) (bad : ¬ Far (f i) (vertex v)) : i = owner v := by
    have e : ∃ j, ¬ Far (f j) (vertex v) := ⟨i,bad⟩
    simp only [owner,dite_eq_left e]
    by_contra ne
    exact sector_close (f i) (f (Classical.choose e)) (h i) (h _) v bad
      (Classical.choose_spec e) (far i _ ne)
  let excluded := Finset.univ.image owner
  let kept : Finset (Fin 17) := excludedᶜ
  have he : excluded.card ≤ 3 := by
    simpa [excluded] using (Finset.card_image_le (s := Finset.univ) (f := owner))
  have hk : 14 ≤ kept.card := by
    change 14 ≤ excludedᶜ.card
    rw [Finset.card_compl]
    have n : Fintype.card (Fin 17) = 17 := by simp
    omega
  let sub (i : Fin 14) : Fin (Fintype.card ↥kept) :=
    ⟨i.val, lt_of_lt_of_le i.isLt (by simpa using hk)⟩
  let pick := (Fintype.equivFin ↥kept).symm
  let index (i : Fin 14) := (pick (sub i)).val
  have inject : Function.Injective index := by
    intro i j eq
    have same : pick (sub i) = pick (sub j) := Subtype.ext eq
    have e := pick.injective same
    have ee := congrArg Fin.val e
    exact Fin.ext ee
  have good (i : Fin 14) (v : Fin 3) : Far (f (index i)) (vertex v) := by
    by_contra bad
    have outside : index i ∉ excluded := Finset.mem_compl.mp (pick (sub i)).property
    apply outside
    exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,(owns (index i) v bad).symm⟩
  exact ⟨fun i => f (index i), fun i => ⟨h _,good i 0,good i 1,good i 2⟩,
    fun i j ne => far _ _ (fun eq => ne (inject eq))⟩

def cube (a b c : ℕ) : Box := ⟨65536*a,65536*b,65536*c,65536*(a+1),65536*(b+1),65536*(c+1)⟩

def cell (i : ℕ) : Box := match i with
  | 0 => cube 0 0 4
  | 1 => cube 0 1 3
  | 2 => cube 0 2 2
  | 3 => cube 0 3 1
  | 4 => cube 0 4 0
  | 5 => cube 1 0 3
  | 6 => cube 1 1 2
  | 7 => cube 1 2 1
  | 8 => cube 1 3 0
  | 9 => cube 2 0 2
  | 10 => cube 2 1 1
  | 11 => cube 2 2 0
  | 12 => cube 3 0 1
  | 13 => cube 3 1 0
  | 14 => cube 4 0 0
  | 15 => cube 0 0 3
  | 16 => cube 0 1 2
  | 17 => cube 0 2 1
  | 18 => cube 0 3 0
  | 19 => cube 1 0 2
  | 20 => cube 1 1 1
  | 21 => cube 1 2 0
  | 22 => cube 2 0 1
  | 23 => cube 2 1 0
  | _ => cube 3 0 0

def tight (b : Box) : Box :=
  ⟨max b.x (327680-(b.v+b.w)), max b.y (327680-(b.u+b.w)), max b.z (327680-(b.u+b.v)),
   min b.u (327680-(b.y+b.z)), min b.v (327680-(b.x+b.z)), min b.w (327680-(b.x+b.y))⟩

private theorem trim_lower {n : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (he : 327680-(n : ℝ) ≤ x) : ((327680-n : ℕ) : ℝ) ≤ x := by
  by_cases hn : n ≤ 327680
  · simpa only [Nat.cast_sub hn, Nat.cast_ofNat] using he
  · simpa only [show 327680-n = 0 by omega, Nat.cast_zero] using hx

private theorem trim_upper {n : ℕ} {x : ℝ}
    (he : x ≤ 327680-(n : ℝ)) : x ≤ ((327680-n : ℕ) : ℝ) := by
  by_cases hn : n ≤ 327680
  · simpa only [Nat.cast_sub hn, Nat.cast_ofNat] using he
  · have hn' : (327680 : ℝ) ≤ n := by exact_mod_cast (show 327680 ≤ n by omega)
    rw [show 327680-n = 0 by omega, Nat.cast_zero]
    linarith only [he,hn']

theorem tight_sound {b : Box} {p : Pt} (hp : InTri p) (h : Inside b p) :
    Inside (tight b) p := by
  obtain ⟨nx,ny,nz,hs⟩ := hp
  obtain ⟨lx,ly,lz,ux,uy,uz⟩ := h
  simp only [Inside,tight,Nat.cast_max,Nat.cast_min,max_le_iff,le_min_iff]
  refine ⟨⟨lx,trim_lower nx ?_⟩,⟨ly,trim_lower ny ?_⟩,⟨lz,trim_lower nz ?_⟩,
    ⟨ux,trim_upper ?_⟩,⟨uy,trim_upper ?_⟩,⟨uz,trim_upper ?_⟩⟩
  all_goals push_cast
  · linarith only [hs,uy,uz]
  · linarith only [hs,ux,uz]
  · linarith only [hs,ux,uy]
  · linarith only [hs,ly,lz]
  · linarith only [hs,lx,lz]
  · linarith only [hs,lx,ly]

def side (b : Box) (k t : ℕ) : Box :=
  tight (match k with
    | 0 => { b with x := t }
    | 1 => { b with y := t }
    | 2 => { b with z := t }
    | 3 => { b with u := t }
    | 4 => { b with v := t }
    | _ => { b with w := t })

theorem split_sound {b : Box} {p : Pt} (hp : InTri p) (h : Inside b p) (k t : ℕ)
    (hk : k < 3) : Inside (side b k t) p ∨ Inside (side b (k+3) t) p := by
  obtain ⟨lx,ly,lz,ux,uy,uz⟩ := h
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl | rfl | rfl
  · rcases le_total (t : ℝ) p.x with ht | ht
    · exact Or.inl (tight_sound hp ⟨ht,ly,lz,ux,uy,uz⟩)
    · exact Or.inr (tight_sound hp ⟨lx,ly,lz,ht,uy,uz⟩)
  · rcases le_total (t : ℝ) p.y with ht | ht
    · exact Or.inl (tight_sound hp ⟨lx,ht,lz,ux,uy,uz⟩)
    · exact Or.inr (tight_sound hp ⟨lx,ly,lz,ux,ht,uz⟩)
  · rcases le_total (t : ℝ) p.z with ht | ht
    · exact Or.inl (tight_sound hp ⟨lx,ly,ht,ux,uy,uz⟩)
    · exact Or.inr (tight_sound hp ⟨lx,ly,lz,ux,uy,ht⟩)

def Small (p : Pt) (D : ℝ) :=
  -D ≤ p.x ∧ p.x ≤ D ∧ -D ≤ p.y ∧ p.y ≤ D ∧ -D ≤ p.z ∧ p.z ≤ D

theorem strain {p q a b e r : Pt} {D : ℝ} (hd : 0 ≤ D) (hs : D ≤ 1700)
    (ha : Small a D) (hb : Small b D) (sum : a.x+a.y+a.z=b.x+b.y+b.z)
    (norm : e.x^2+e.y^2+e.z^2=2)
    (gap : p.x-q.x=rho*e.x+a.x-b.x ∧ p.y-q.y=rho*e.y+a.y-b.y ∧
      p.z-q.z=rho*e.z+a.z-b.z)
    (approx : Small ⟨10000*e.x-r.x,10000*e.y-r.y,10000*e.z-r.z⟩ 1)
    (far : Far p q) :
    0 < 1000*D+r.x*(a.x-b.x)+r.y*(a.y-b.y)+r.z*(a.z-b.z) := by
  let X := a.x-b.x
  let Y := a.y-b.y
  let Z := a.z-b.z
  have zero : X+Y+Z = 0 := by dsimp [X,Y,Z]; linarith only [sum]
  obtain ⟨ax,ax',ay,ay',az,az'⟩ := ha
  obtain ⟨bx,bx',by₀,by₁,bz,bz'⟩ := hb
  have bounds {a₁ b₁ : ℝ} (al : -D ≤ a₁) (au : a₁ ≤ D)
      (bl : -D ≤ b₁) (bu : b₁ ≤ D) : -(2*D) ≤ a₁-b₁ ∧ a₁-b₁ ≤ 2*D := by
    constructor <;> linarith
  have hX : -(2*D) ≤ X ∧ X ≤ 2*D := bounds ax ax' bx bx'
  have hY : -(2*D) ≤ Y ∧ Y ≤ 2*D := bounds ay ay' by₀ by₁
  have hZ : -(2*D) ≤ Z ∧ Z ≤ 2*D := bounds az az' bz bz'
  have square {v : ℝ} (hv : -(2*D) ≤ v ∧ v ≤ 2*D) : v^2 ≤ 4*D^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hv.2) (show 0 ≤ 2*D+v by linarith only [hv.1])
    nlinarith only [h]
  have pair {x y z : ℝ} (he : x+y+z=0) (hxy : 0 ≤ x*y) (hz : z^2 ≤ 4*D^2) :
      x^2+y^2+z^2 ≤ 8*D^2 := by
    have ez : z = -(x+y) := by linarith only [he]
    rw [ez] at hz ⊢
    nlinarith only [hz,hxy]
  have signs : 0 ≤ X*Y ∨ 0 ≤ Y*Z ∨ 0 ≤ Z*X := by
    rcases le_total 0 X with hx | hx <;> rcases le_total 0 Y with hy | hy <;>
      rcases le_total 0 Z with hz | hz <;> first
      | exact .inl (mul_nonneg hx hy)
      | exact .inl (mul_nonneg_of_nonpos_of_nonpos hx hy)
      | exact .inr (.inl (mul_nonneg hy hz))
      | exact .inr (.inl (mul_nonneg_of_nonpos_of_nonpos hy hz))
      | exact .inr (.inr (mul_nonneg hz hx))
      | exact .inr (.inr (mul_nonneg_of_nonpos_of_nonpos hz hx))
  have squares : X^2+Y^2+Z^2 ≤ 8*D^2 := by
    rcases signs with xy | yz | zx
    · exact pair zero xy (square hZ)
    · linarith only [pair (show Y+Z+X=0 by linarith only [zero]) yz (square hX)]
    · linarith only [pair (show Z+X+Y=0 by linarith only [zero]) zx (square hY)]
  let dot := e.x*X+e.y*Y+e.z*Z
  have force : 0 < 2*rho*dot + (X^2+Y^2+Z^2) := by
    unfold Far at far
    rw [gap.1, gap.2.1, gap.2.2] at far
    dsimp [dot,X,Y,Z]
    nlinarith only [far, congrArg (fun v : ℝ => rho^2*v) norm]
  have rounding {v w : ℝ} (hv : -(2*D) ≤ v ∧ v ≤ 2*D) (lo : -1 ≤ w) (hi : w ≤ 1) :
      w*v ≤ 2*D := by
    rcases le_total 0 v with h | h
    · linarith only [mul_le_mul_of_nonneg_right hi h,hv.2]
    · linarith only [mul_le_mul_of_nonpos_right lo h,hv.1]
  obtain ⟨ex,ex',ey,ey',ez,ez'⟩ := approx
  have rx := rounding hX (w := 10000*e.x-r.x) ex ex'
  have ry := rounding hY (w := 10000*e.y-r.y) ey ey'
  have rz := rounding hZ (w := 10000*e.z-r.z) ez ez'
  have rlow : (69000 : ℝ) ≤ rho := by
    by_contra! h
    have hprod := mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 69000+rho by linarith only [rho_pos])
    nlinarith only [hprod,rho_sq]
  change 0 < 1000*D+r.x*X+r.y*Y+r.z*Z
  by_contra! fail
  have cap : 10000*dot ≤ -(994*D) := by
    dsimp [dot]
    linarith only [rx,ry,rz,fail]
  nlinarith only [force,squares,mul_le_mul_of_nonneg_left cap rho_pos.le,
    mul_le_mul_of_nonneg_right rlow hd,mul_le_mul_of_nonneg_right hs hd]

/-- Select the x strip, then the y strip within it. In an interior column,
    the z threshold separates the two adjacent orientations. -/
theorem tiling {p : Pt} (hp : InTri p) : ∃ i : Fin 25, Inside (cell i.val) p := by
  obtain ⟨hx,hy,hz,hs⟩ := hp
  let i : Fin 25 :=
    if 262144 ≤ p.x then 14
    else if 196608 ≤ p.x then 
      if 65536 ≤ p.y then 13 else
      if 65536 ≤ p.z then 12 else 24
    else if 131072 ≤ p.x then 
      if 131072 ≤ p.y then 11 else
      if 65536 ≤ p.y then if 65536 ≤ p.z then 10 else 23 else
      if 131072 ≤ p.z then 9 else 22
    else if 65536 ≤ p.x then 
      if 196608 ≤ p.y then 8 else
      if 131072 ≤ p.y then if 65536 ≤ p.z then 7 else 21 else
      if 65536 ≤ p.y then if 131072 ≤ p.z then 6 else 20 else
      if 196608 ≤ p.z then 5 else 19
    else 
      if 262144 ≤ p.y then 4 else
      if 196608 ≤ p.y then if 65536 ≤ p.z then 3 else 18 else
      if 131072 ≤ p.y then if 131072 ≤ p.z then 2 else 17 else
      if 65536 ≤ p.y then if 196608 ≤ p.z then 1 else 16 else
      if 262144 ≤ p.z then 0 else 15
  refine ⟨i, ?_⟩
  dsimp only [i]
  repeat' split
  all_goals
    norm_num [cell, cube, Inside]; (repeat' apply And.intro) <;> linarith

def start (i : ℕ) : Box := match i with
  | 0 => ⟨0,0,327680,0,0,327680⟩
  | 4 => ⟨0,327680,0,0,327680,0⟩
  | 14 => ⟨327680,0,0,327680,0,0⟩
  | n => cell n

def live (s i : ℕ) : Bool := decide (i < 25) && s.testBit i

structure Packing (s : ℕ) where
  p : ℕ → Pt
  valid : ∀ i, live s i = true → InTri (p i)
  init : ∀ i, live s i = true → Inside (start i) (p i)
  apart : ∀ i j, live s i = true → live s j = true → i ≠ j → Far (p i) (p j)

def Refuted (s : ℕ) : Prop := Packing s → False

structure Model where
  absent : Finset ℕ
  p : ℕ → Pt
  valid : ∀ i, i < 25 → i ∉ absent → InTri (p i)
  init : ∀ i, i < 25 → i ∉ absent → Inside (start i) (p i)
  apart : ∀ i j, i < 25 → i ∉ absent → j < 25 → j ∉ absent → i ≠ j → Far (p i) (p j)
  fixed : 0 ∉ absent ∧ 4 ∉ absent ∧ 14 ∉ absent

def xy (i : ℕ) : ℕ :=
  if h : i < 25 then ![0,5,9,12,14,1,6,10,13,2,7,11,3,8,4,15,19,22,24,16,20,23,17,21,18] ⟨i,h⟩ else i

def yz (i : ℕ) : ℕ :=
  if h : i < 25 then ![4,3,2,1,0,8,7,6,5,11,10,9,13,12,14,18,17,16,15,21,20,19,23,22,24] ⟨i,h⟩ else i

theorem xy_involutive : Function.Involutive xy := by
  intro i
  by_cases h : i < 25
  · exact (show ∀ j : Fin 25, xy (xy j.val) = j.val by decide) ⟨i,h⟩
  · simp [xy,h]

theorem yz_involutive : Function.Involutive yz := by
  intro i
  by_cases h : i < 25
  · exact (show ∀ j : Fin 25, yz (yz j.val) = j.val by decide) ⟨i,h⟩
  · simp [yz,h]

private def ptXY (p : Pt) : Pt := ⟨p.y,p.x,p.z⟩
private def ptYZ (p : Pt) : Pt := ⟨p.x,p.z,p.y⟩
private def boxXY (s : Box) : Box := ⟨s.y,s.x,s.z,s.v,s.u,s.w⟩
private def boxYZ (s : Box) : Box := ⟨s.x,s.z,s.y,s.u,s.w,s.v⟩

private theorem xy_start (i : Fin 25) : boxXY (start (xy i.val)) = start i.val := by
  fin_cases i <;> rfl

private theorem yz_start (i : Fin 25) : boxYZ (start (yz i.val)) = start i.val := by
  fin_cases i <;> rfl

/-- Every live source index maps to a live target index. This closed Boolean
can be discharged with rfl when both masks are concrete numerals. -/
def mapsSupport (f : ℕ → ℕ) (s t : ℕ) : Bool :=
  (List.range 25).all (fun i => !(live s i) || live t (f i))

private theorem transport_refutation {s t : ℕ}
    (f : ℕ → ℕ) (point : Pt → Pt) (box : Box → Box) (inv : Function.Involutive f)
    (initial : ∀ i : Fin 25, box (start (f i.val)) = start i.val)
    (tri : ∀ p, InTri p → InTri (point p))
    (inside : ∀ b p, Inside b p → Inside (box b) (point p))
    (far : ∀ p q, Far p q → Far (point p) (point q))
    (h : Refuted s) (test : mapsSupport f s t = true) : Refuted t := by
  intro pack
  have maps {i : ℕ} (hi : live s i = true) : live t (f i) = true := by
    have lt := ((show i < 25 ∧ s.testBit i = true by simpa [live] using hi)).1
    have used := List.all_eq_true.mp test i (List.mem_range.mpr lt)
    simpa [hi] using used
  apply h
  refine {
    p := fun i => point (pack.p (f i))
    valid := fun i hi => tri _ (pack.valid _ (maps hi))
    init := ?_
    apart := fun i j hi hj ne => far _ _ (pack.apart _ _ (maps hi) (maps hj) (inv.injective.ne ne))
  }
  intro i hi
  have lt := ((show i < 25 ∧ s.testBit i = true by simpa [live] using hi)).1
  have hp := inside _ _ (pack.init _ (maps hi))
  rw [initial ⟨i,lt⟩] at hp
  exact hp

theorem swapXY {s t : ℕ} (h : Refuted s) (test : mapsSupport xy s t = true) : Refuted t := by
  apply transport_refutation xy ptXY boxXY xy_involutive xy_start _ _ _ h test
  · rintro p ⟨nx,ny,nz,hs⟩
    exact ⟨ny,nx,nz,by change p.y+p.x+p.z=327680; linarith only [hs]⟩
  · rintro s p ⟨lx,ly,lz,ux,uy,uz⟩
    exact ⟨ly,lx,lz,uy,ux,uz⟩
  · intro p q hh
    simpa only [Far,ptXY,add_assoc,add_left_comm,add_comm] using hh

theorem swapYZ {s t : ℕ} (h : Refuted s) (test : mapsSupport yz s t = true) : Refuted t := by
  apply transport_refutation yz ptYZ boxYZ yz_involutive yz_start _ _ _ h test
  · rintro p ⟨nx,ny,nz,hs⟩
    exact ⟨nx,nz,ny,by change p.x+p.z+p.y=327680; linarith only [hs]⟩
  · rintro s p ⟨lx,ly,lz,ux,uy,uz⟩
    exact ⟨lx,lz,ly,ux,uz,uy⟩
  · intro p q hh
    simpa only [Far,ptYZ,add_assoc,add_left_comm,add_comm] using hh

private lemma far_swap {p q : Pt} (h : Far p q) : Far q p := by
  unfold Far at *
  nlinarith only [h]

private def vertexCode (v : Fin 3) : Fin 25 := ![0,4,14] v

private lemma layout_vertices_far {v w : Fin 3} (ne : v ≠ w) :
    Far (vertex v) (vertex w) := by
  have hr : rho < 327680 := by
    unfold rho
    apply (div_lt_iff₀ length_pos).mpr
    unfold L
    nlinarith only [Real.sqrt_nonneg (3:ℝ)]
  have bound : 2*rho^2 < 214748364800 := by
    nlinarith only [mul_pos (sub_pos.mpr hr) (show 0 < 327680+rho by linarith only [rho_pos])]
  fin_cases v <;> fin_cases w <;>
    first | exact False.elim (ne rfl) | norm_num [Far,vertex,A,B,C]; exact bound

private lemma layout_start {k : Fin 25} (h0 : k ≠ 0) (h4 : k ≠ 4) (h14 : k ≠ 14) :
    start k.val = cell k.val := by
  fin_cases k <;> first | rfl | exact False.elim (h0 rfl) |
    exact False.elim (h4 rfl) | exact False.elim (h14 rfl)

theorem layout (g : Fin 14 → Pt)
    (good : ∀ i, InTri (g i) ∧ Far (g i) A ∧ Far (g i) B ∧ Far (g i) C)
    (far : ∀ i j, i ≠ j → Far (g i) (g j)) :
    ∃ m : Model, m.absent.card = 8 := by
  classical
  choose code tile using fun i => tiling (good i).1
  let point : Fin 3 ⊕ Fin 14 → Pt := Sum.elim vertex g
  let idx : Fin 3 ⊕ Fin 14 → Fin 25 := Sum.elim vertexCode code
  have intri (j) : InTri (point j) := by
    cases j with
    | inl v => fin_cases v <;> norm_num [point,vertex,InTri,A,B,C]
    | inr i => exact (good i).1
  have tiled (j) : Inside (cell (idx j).val) (point j) := by
    cases j with
    | inl v => fin_cases v <;> norm_num [point,idx,vertex,vertexCode,Inside,cell,cube,A,B,C]
    | inr i => exact tile i
  have outside (i : Fin 14) (v : Fin 3) : Far (g i) (vertex v) := by
    fin_cases v
    · exact (good i).2.1
    · exact (good i).2.2.1
    · exact (good i).2.2.2
  have separated (i j) (ne : i ≠ j) : Far (point i) (point j) := by
    cases i with
    | inl v =>
      cases j with
      | inl w => exact layout_vertices_far (fun eq => ne (congrArg Sum.inl eq))
      | inr j => exact far_swap (outside j v)
    | inr i =>
      cases j with
      | inl w => exact outside i w
      | inr j => exact far i j (fun eq => ne (congrArg Sum.inr eq))
  have diag : ∀ k : Fin 25, close (cell k.val) (cell k.val) = true := by decide
  have inj : Function.Injective idx := by
    intro i j eq
    by_contra ne
    have ti := tiled i
    rw [eq] at ti
    exact close_sound (intri i) (intri j) ti (tiled j) (diag (idx j)) (separated i j ne)
  let idn (j : Fin 3 ⊕ Fin 14) := (idx j).val
  have injNat : Function.Injective idn := fun _ _ e => inj (Fin.ext e)
  have initAll (j) : Inside (start (idn j)) (point j) := by
    cases j with
    | inl v => fin_cases v <;> norm_num [start,idn,idx,point,vertex,vertexCode,Inside,A,B,C]
    | inr i =>
      have different (v : Fin 3) : code i ≠ vertexCode v := by
        intro eq
        have impossible : Sum.inr i = (Sum.inl v : Fin 3 ⊕ Fin 14) := inj eq
        cases impossible
      change Inside (start (code i).val) (g i)
      rw [layout_start (different 0) (different 1) (different 2)]
      exact tile i
  let occupied := Finset.univ.image idn
  let holes := Finset.range 25 \ occupied
  have inside : occupied ⊆ Finset.range 25 := by
    intro n hn
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (idx j).isLt
  have seventeen : occupied.card = 17 := by
    change (Finset.univ.image idn).card = 17
    rw [Finset.card_image_of_injective _ injNat]
    decide
  have eight : holes.card = 8 := by
    change (Finset.range 25 \ occupied).card = 8
    rw [Finset.card_sdiff_of_subset inside,Finset.card_range,seventeen]
  have corners_present (v : Fin 3) : idn (Sum.inl v) ∉ holes := by
    intro missing
    exact (Finset.mem_sdiff.mp missing).2
      (Finset.mem_image.mpr ⟨Sum.inl v, Finset.mem_univ _, rfl⟩)
  let rep := Function.invFun idn
  have back (n : ℕ) (hn : n < 25) (present : n ∉ holes) : idn (rep n) = n := by
    have occ : n ∈ occupied := by
      by_contra absent
      exact present (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hn,absent⟩)
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp occ
    exact congrArg idn (Function.leftInverse_invFun injNat j)
  let m : Model := {
    absent := holes
    p := fun n => point (rep n)
    valid := fun n _ _ => intri (rep n)
    init := by
      intro n hn present
      have box := initAll (rep n)
      rwa [back n hn present] at box
    apart := by
      intro n q hn pn hq pq ne
      apply separated
      intro eq
      exact ne ((back n hn pn).symm.trans ((congrArg idn eq).trans (back q hq pq)))
    fixed := ⟨corners_present 0,corners_present 1,corners_present 2⟩
  }
  exact ⟨m,eight⟩

end T17
