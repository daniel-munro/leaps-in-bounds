import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import LeapsInBounds.Proofs.CircleInTriangleBasic
import Mathlib.Algebra.BigOperators.Fin

/-!
# A subdivision for disk packings in an equilateral triangle

A smaller packing gives distinct triangular cells with strictly separated
points. Retain the real coordinates in each cell. The next two modules
supply the weighted comparisons, the exclusion trees, and the coverage proof
for the twenty-disk case.

Prepared by OpenAI Codex for Leaps in Bounds.
-/

/-! ## Angular -/

namespace T20.Subdivision

theorem sharp {T a : ℝ} (ha : 0 ≤ a) (ht : 2*a ≤ T)
    (hsep : 2 < T^2 + a^2 + (T-a)^2) : 15*T - 4*a > 15 := by
  by_contra! h
  have hp : 0 ≤ 15 + (15*T - 4*a) := by linarith
  have hm : 0 ≤ 15 - (15*T - 4*a) := by linarith
  -- The difference of the two squared forms is 105*a*(T-2*a) + a^2.
  nlinarith only [hsep, mul_nonneg hm hp, mul_nonneg ha (sub_nonneg.mpr ht),
    sq_nonneg a]

theorem cut {T a : ℝ} (ha : 0 ≤ a) (ht : 2*a ≤ T)
    (hsep : 2 < T^2 + a^2 + (T-a)^2) : 4*T - a > 4 := by
  linarith only [sharp ha ht hsep, ha]

theorem one_lt_extent {T a : ℝ} (ha : 0 ≤ a) (ht : 2*a ≤ T)
    (hsep : 2 < T^2 + a^2 + (T-a)^2) : 1 < T := by
  linarith only [sharp ha ht hsep, ha]

/-- Sorting three entries requires only these six permutations. -/
private theorem sort_three (x y z : ℝ) :
    ∃ l m h : ℝ, l ≤ m ∧ m ≤ h ∧
      (l, m, h) ∈ [(x,y,z), (x,z,y), (y,x,z), (y,z,x), (z,x,y), (z,y,x)] := by
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact ⟨x,y,z,hxy,hyz,by simp⟩
    · rcases le_total x z with hxz | hzx
      · exact ⟨x,z,y,hxz,hzy,by simp⟩
      · exact ⟨z,x,y,hzx,hxy,by simp⟩
  · rcases le_total x z with hxz | hzx
    · exact ⟨y,x,z,hyx,hxz,by simp⟩
    · rcases le_total y z with hyz | hzy
      · exact ⟨y,z,x,hyz,hzx,by simp⟩
      · exact ⟨z,y,x,hzy,hyx,by simp⟩

/-- Every zero-sum triple admits the angular coordinates after permuting its
entries and, if its middle entry is positive, reversing all signs. -/
theorem normalized_orientation {x y z : ℝ} (hsum : x + y + z = 0) :
    ∃ T a l m h : ℝ, 0 ≤ a ∧ 2*a ≤ T ∧
      (l, m, h) ∈ [(x,y,z), (x,z,y), (y,x,z), (y,z,x), (z,x,y), (z,y,x)] ∧
      ((T = h ∧ -a = m ∧ a-T = l) ∨ (T = -l ∧ -a = -m ∧ a-T = -h)) := by
  obtain ⟨l,m,h,hlm,hmh,hperm⟩ := sort_three x y z
  have hzero : l + m + h = 0 := by
    have hp := hperm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with he | he | he | he | he | he <;> cases he <;> linarith
  rcases le_total m 0 with hm | hm
  · exact ⟨h,-m,l,m,h,by linarith,by linarith,hperm,
      Or.inl ⟨rfl,by ring,by linarith⟩⟩
  · exact ⟨-l,m,l,m,h,hm,by linarith,hperm,
      Or.inr ⟨rfl,rfl,by linarith⟩⟩

end T20.Subdivision

/-! ## Branches -/

namespace T20.Subdivision

/-- The extent, linear cut, and sharper cut for the same ordered pair of
points and the same two coordinate indices. -/
def SeparationAt (u v : Fin 3 → ℝ) (t s : Fin 3) : Prop :=
  1 < u t - v t ∧
  4 < 4*(u t - v t) + (u s - v s) ∧
  15 < 15*(u t - v t) + 4*(u s - v s)

theorem separation_branches (x y : Fin 3 → ℝ)
    (hsum : x 0 + x 1 + x 2 = y 0 + y 1 + y 2)
    (hsep : 2 < (x 0-y 0)^2 + (x 1-y 1)^2 + (x 2-y 2)^2) :
    ∃ t s : Fin 3, t ≠ s ∧ (SeparationAt x y t s ∨ SeparationAt y x t s) := by
  let d (i : Fin 3) := x i - y i
  have hz : d 0 + d 1 + d 2 = 0 := by dsimp [d]; linarith only [hsum]
  obtain ⟨T,a,l,m,h,ha,ht,hperm,hor⟩ := normalized_orientation hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hperm
  have hnorm : 2 < l^2 + m^2 + h^2 := by
    change 2 < (d 0)^2 + (d 1)^2 + (d 2)^2 at hsep
    rcases hperm with he | he | he | he | he | he <;> cases he <;> linarith only [hsep]
  have hidx : ∃ il im ih : Fin 3, il ≠ im ∧ ih ≠ im ∧
      d il = l ∧ d im = m ∧ d ih = h := by
    rcases hperm with he | he | he | he | he | he
    · cases he; exact ⟨0,1,2,by decide,by decide,rfl,rfl,rfl⟩
    · cases he; exact ⟨0,2,1,by decide,by decide,rfl,rfl,rfl⟩
    · cases he; exact ⟨1,0,2,by decide,by decide,rfl,rfl,rfl⟩
    · cases he; exact ⟨1,2,0,by decide,by decide,rfl,rfl,rfl⟩
    · cases he; exact ⟨2,0,1,by decide,by decide,rfl,rfl,rfl⟩
    · cases he; exact ⟨2,1,0,by decide,by decide,rfl,rfl,rfl⟩
  obtain ⟨il,im,ih,hlm,hhm,el,em,eh⟩ := hidx
  have build (u v : Fin 3 → ℝ) (t s : Fin 3)
      (et : u t - v t = T) (es : u s - v s = -a)
      (hs : 2 < T^2 + a^2 + (T-a)^2) : SeparationAt u v t s := by
    unfold SeparationAt
    rw [et, es]
    exact ⟨one_lt_extent ha ht hs, by linarith only [cut ha ht hs],
      by linarith only [sharp ha ht hs]⟩
  rcases hor with ⟨eT,ea,er⟩ | ⟨eT,ea,er⟩
  · refine ⟨ih,im,hhm,Or.inl (build x y ih im (eh.trans eT.symm) (em.trans ea.symm) ?_)⟩
    rw [← er, ← ea, ← eT] at hnorm
    nlinarith only [hnorm]
  · refine ⟨il,im,hlm,Or.inr (build y x il im ?_ ?_ ?_)⟩
    · dsimp [d] at el
      linarith only [el,eT]
    · dsimp [d] at em
      linarith only [em,ea]
    · have el' : l = -T := by linarith only [eT]
      have em' : m = a := by linarith only [ea]
      have eh' : h = T-a := by linarith only [er]
      rw [el', em', eh'] at hnorm
      nlinarith only [hnorm]

end T20.Subdivision

/-! ## TwoCuts -/

namespace T20.Subdivision

/-- In the two possible orientations the smaller summand gives both cuts. -/
theorem two_cuts {T X Y : ℝ} (hsum : T = X+Y)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hsep : 2 < T^2 + X^2 + Y^2) :
    1 < T ∧ ((4*T-X > 4 ∧ 15*T-4*X > 15) ∨ (4*T-Y > 4 ∧ 15*T-4*Y > 15)) := by
  rcases le_total X Y with hxy | hyx
  · have ht : 2*X ≤ T := by linarith
    have hs : 2 < T^2 + X^2 + (T-X)^2 := by
      rwa [show T-X = Y by linarith]
    exact ⟨one_lt_extent hx ht hs, Or.inl ⟨cut hx ht hs, sharp hx ht hs⟩⟩
  · have ht : 2*Y ≤ T := by linarith
    have hs : 2 < T^2 + Y^2 + (T-Y)^2 := by
      rw [show T-Y = X by linarith]
      linarith only [hsep]
    exact ⟨one_lt_extent hy ht hs, Or.inr ⟨cut hy ht hs, sharp hy ht hs⟩⟩

/-- If X were negative, then Y would lie in [0,1] and the squared
separation would equal 2Y² + 2TX ≤ 2. -/
private theorem summand_nonneg {T X Y : ℝ} (ht : 0 ≤ T) (hy : Y ≤ 1)
    (hsum : T = X+Y) (hs : 2 < T^2 + X^2 + Y^2) : 0 ≤ X := by
  by_contra! hneg
  have ha : 0 ≤ 1 + Y := by linarith
  have hb : 0 ≤ 1 - Y := by linarith
  have hid : T^2 + X^2 + Y^2 = 2*Y^2 + 2*T*X := by rw [hsum]; ring
  rw [hid] at hs
  nlinarith only [hs, mul_nonneg ha hb, mul_nonpos_of_nonneg_of_nonpos ht hneg.le]

theorem shared_edge_two_cuts {T X Y : ℝ} (hsum : T = X+Y)
    (ht : 0 ≤ T) (hx : X ≤ 1) (hy : Y ≤ 1) (hs : 2 < T^2 + X^2 + Y^2) :
    0 ≤ X ∧ 0 ≤ Y ∧ 1 < T ∧
      ((4*T-X > 4 ∧ 15*T-4*X > 15) ∨ (4*T-Y > 4 ∧ 15*T-4*Y > 15)) := by
  have hx' := summand_nonneg ht hy hsum hs
  have hy' : 0 ≤ Y := summand_nonneg ht hx (by linarith only [hsum])
    (by linarith only [hs])
  exact ⟨hx',hy',two_cuts hsum hx' hy' hs⟩

end T20.Subdivision

/-! ## Turns -/

/-! Local constraints for an ordered pair of cells. In each formula
(A,B,C) and (X,Y,Z) are the weights in the corresponding simplexes,
after choosing the displayed order of the three coordinate axes. -/
namespace T20.Subdivision

def Weights (a b c : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = 1

variable {A B C X Y Z : ℝ}

/-- Upright labels differ by (1,-1,0). -/
theorem upright_turn (hm : Weights A B C) (hn : Weights X Y Z)
    (h : 2 < (1+A-X)^2 + (B-Y-1)^2 + (C-Z)^2) : B+X < 1 := by
  obtain ⟨ha,hb,hc,hm⟩ := hm
  obtain ⟨hx,hy,hz,hn⟩ := hn
  by_contra! hbx
  have hs : 2 < (1+A-X)^2 + (1-B+Y)^2 + (Z-C)^2 := by nlinarith only [h]
  obtain ⟨_,_,ht,_⟩ := shared_edge_two_cuts (T:=1+A-X) (X:=1-B+Y) (Y:=Z-C)
    (by linarith) (by linarith) (by linarith) (by linarith) hs
  linarith

/-- Inverted labels with the same difference reverse the weight signs. -/
theorem inverted_turn (hm : Weights A B C) (hn : Weights X Y Z)
    (h : 2 < (1-A+X)^2 + (Y-B-1)^2 + (Z-C)^2) : A+Y < 1 := by
  have hb := upright_turn hn hm (by nlinarith only [h])
  linarith

/-- An upright and an inverted label meeting at a vertex. -/
theorem vertex_turn (hm : Weights A B C) (hn : Weights X Y Z)
    (h : 2 < (A+X)^2 + (B+Y)^2 + (C+Z-2)^2) : C+Z < 1 := by
  obtain ⟨ha,hb,hc,hm⟩ := hm
  obtain ⟨hx,hy,hz,hn⟩ := hn
  have hs : 2 < (2-C-Z)^2 + (A+X)^2 + (B+Y)^2 := by nlinarith only [h]
  have ht := (two_cuts (T:=2-C-Z) (X:=A+X) (Y:=B+Y)
    (by linarith) (by linarith) (by linarith) hs).1
  linarith

/-- Across a shared edge the common coordinate requires a lower sum. -/
theorem shared_edge (hm : Weights A B C) (hn : Weights X Y Z)
    (h : 2 < (A+X)^2 + (B+Y-1)^2 + (C+Z-1)^2) : 1 < A+X := by
  obtain ⟨ha,hb,hc,hm⟩ := hm
  obtain ⟨hx,hy,hz,hn⟩ := hn
  have hs : 2 < (A+X)^2 + (1-B-Y)^2 + (1-C-Z)^2 := by nlinarith only [h]
  exact (shared_edge_two_cuts (T:=A+X) (X:=1-B-Y) (Y:=1-C-Z)
    (by linarith) (by linarith) (by linarith) (by linarith) hs).2.2.1

end T20.Subdivision

/-! ## Label -/

namespace T20.Subdivision

def valid (k : ℕ) (u : Fin 3 → ℕ) : Prop :=
  u 0 + u 1 + u 2 + 1 = k ∨ u 0 + u 1 + u 2 + 2 = k

def inCell (u : Fin 3 → ℕ) (p : Fin 3 → ℝ) : Prop :=
  ∀ i, (u i : ℝ) ≤ p i ∧ p i ≤ (u i : ℝ) + 1

theorem exists_valid_cell {k : ℕ} (hk : 2 ≤ k) (p : Fin 3 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : p 0 + p 1 + p 2 = (k : ℝ)) :
    ∃ u, valid k u ∧ inCell u p := by
  let f : Fin 3 → ℕ := fun i => ⌊p i⌋₊
  have lo (i : Fin 3) : (f i : ℝ) ≤ p i := Nat.floor_le (hp i)
  have hi (i : Fin 3) : p i < (f i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hL : f 0 + f 1 + f 2 ≤ k := by
    exact_mod_cast (show (f 0 : ℝ) + (f 1 : ℝ) + (f 2 : ℝ) ≤ (k : ℝ) by
      linarith only [hs, lo 0, lo 1, lo 2])
  have hU : k < f 0 + f 1 + f 2 + 3 := by
    exact_mod_cast (show (k : ℝ) < (f 0 : ℝ) + (f 1 : ℝ) + (f 2 : ℝ) + 3 by
      linarith only [hs, hi 0, hi 1, hi 2])
  by_cases he : f 0 + f 1 + f 2 = k
  · -- Every coordinate is integral. Lower one positive coordinate by one.
    have heR : (f 0 : ℝ) + (f 1 : ℝ) + (f 2 : ℝ) = (k : ℝ) := by
      exact_mod_cast he
    have integral (i : Fin 3) : p i = (f i : ℝ) := by
      rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl <;>
        linarith only [hs, heR, lo 0, lo 1, lo 2]
    have pos : ∃ j : Fin 3, 0 < f j := by
      by_contra! h
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      omega
    obtain ⟨j, hj⟩ := pos
    let u : Fin 3 → ℕ := fun i => if i = j then f i - 1 else f i
    refine ⟨u, Or.inl ?_, ?_⟩
    · fin_cases j <;> simp [u] at * <;> omega
    · intro i
      rw [integral i]
      by_cases hij : i = j
      · subst i
        have step : f j - 1 + 1 = f j := by omega
        have stepR : ((f j - 1 : ℕ) : ℝ) + 1 = (f j : ℝ) := by exact_mod_cast step
        simp only [u, ite_eq_left rfl]
        constructor <;> linarith only [stepR]
      · simp only [u, ite_eq_right hij]
        constructor <;> linarith
  · refine ⟨f, ?_, fun i => ⟨lo i, (hi i).le⟩⟩
    unfold valid
    omega

-- The hexagon bound uses the same-sign argument from the nine-disk proof.
private theorem label_hexagon {x y z : ℝ} (hs : x+y+z=0)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    x^2 + y^2 + z^2 ≤ 2 := by
  have xx := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
  have yy := sq_le_sq' (abs_le.mp hy).1 (abs_le.mp hy).2
  have zz := sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2
  have same : 0 ≤ x*y ∨ 0 ≤ x*z ∨ 0 ≤ y*z := by
    rcases le_total 0 x with a | a
    · rcases le_total 0 y with b | b
      · exact Or.inl (mul_nonneg a b)
      rcases le_total 0 z with d | d
      · exact Or.inr (Or.inl (mul_nonneg a d))
      · exact Or.inr (Or.inr (mul_nonneg_of_nonpos_of_nonpos b d))
    · rcases le_total y 0 with b | b
      · exact Or.inl (mul_nonneg_of_nonpos_of_nonpos a b)
      rcases le_total z 0 with d | d
      · exact Or.inr (Or.inl (mul_nonneg_of_nonpos_of_nonpos a d))
      · exact Or.inr (Or.inr (mul_nonneg b d))
  rcases same with a | a | a
  · have eq : z = -(x+y) := by linarith
    rw [eq] at zz ⊢
    nlinarith
  · have eq : y = -(x+z) := by linarith
    rw [eq] at yy ⊢
    nlinarith
  · have eq : x = -(y+z) := by linarith
    rw [eq] at xx ⊢
    nlinarith

theorem same_cell_bound {k : ℕ} {u : Fin 3 → ℕ} {p q : Fin 3 → ℝ}
    (_hu : valid k u) (hp : inCell u p) (hq : inCell u q)
    (sp : p 0 + p 1 + p 2 = (k : ℝ)) (sq : q 0 + q 1 + q 2 = (k : ℝ)) :
    (p 0-q 0)^2 + (p 1-q 1)^2 + (p 2-q 2)^2 ≤ 2 := by
  have bound (i : Fin 3) : |p i - q i| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith only [(hp i).1, (hp i).2, (hq i).1, (hq i).2]
  exact label_hexagon (by linarith only [sp,sq]) (bound 0) (bound 1) (bound 2)

end T20.Subdivision

/-! ## Normalize -/

namespace T20.Subdivision

open LeapsInBounds.CircleInTriangle
open LeapsInBounds.Proofs.CircleInTriangleBasic

/-- Normalize a packing in a strictly undersized triangle to the side-
    `k` barycentric board. Its points have strict squared coordinate
    separation greater than two. -/
theorem normalize_packing {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    {s : ℝ} (p : Fin n → Plane) (hp : IsPacking s p)
    (hs : s < 2 * (k : ℝ) + 2 * √3) :
    ∃ q : Fin n → Fin 3 → ℝ,
      (∀ i t, 0 ≤ q i t) ∧
      (∀ i, q i 0 + q i 1 + q i 2 = (k : ℝ)) ∧
      ∀ i j, i ≠ j →
        2 < (q i 0 - q j 0)^2 + (q i 1 - q j 1)^2 + (q i 2 - q j 2)^2 := by
  have pairBound (i j : Fin n) (hij : i ≠ j) :
      6 ≤ (a (p i) - a (p j))^2 + (b (p i) - b (p j))^2 +
          (c s (p i) - c s (p j))^2 := by
    have hd := four_le_dist_sq hp hij
    rw [dist_sq s] at hd
    linarith only [hd]
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hdistinct : i₀ ≠ i₁ := by
    intro he
    have hv := congrArg Fin.val he
    change (0 : ℕ) = 1 at hv
    omega
  obtain ⟨h0a, h0b, h0c⟩ := nonneg (hp.2.1 i₀)
  obtain ⟨h1a, h1b, h1c⟩ := nonneg (hp.2.1 i₁)
  have hsum₀ := a_add_b_add_c s (p i₀)
  have hsum₁ := a_add_b_add_c s (p i₁)
  have hpos : 0 < h s := by
    have hnon : 0 ≤ h s := by linarith only [hsum₀, h0a, h0b, h0c]
    have hcap := core h0a h0b h0c h1a h1b h1c hsum₀ hsum₁
    have hpair := pairBound i₀ i₁ hdistinct
    rcases hnon.eq_or_lt with he | he
    · rw [← he] at hcap
      linarith only [hcap, hpair]
    · exact he
  have hsmall : h s < √3 * (k : ℝ) :=
    lt_of_not_ge (fun hlarge => (not_lt_of_ge (le_side hlarge)) hs)
  let z : ℝ := (k : ℝ) / h s
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hz : 0 < z := div_pos hkr hpos
  have hzh : z * h s = k := div_mul_cancel₀ _ hpos.ne'
  have hscale : 1 < √3 * z := by
    have hscaled : 1 * h s < (√3 * z) * h s := calc
      1 * h s = h s := one_mul _
      _ < √3 * (k : ℝ) := hsmall
      _ = (√3 * z) * h s := by rw [mul_assoc, hzh]
    exact lt_of_mul_lt_mul_right hscaled hpos.le
  have hscaleSq : 1 < 3 * z^2 := by
    have hprod := mul_lt_mul_of_pos_right hscale (by linarith only [hscale] : 0 < √3 * z)
    have hiden : (√3 * z) * (√3 * z) = 3 * z^2 := by
      calc
        _ = (√3 * √3) * z^2 := by ring
        _ = _ := by rw [sqrt3_mul_self]
    linarith only [hprod, hscale, hiden]
  refine ⟨fun i => ![z * a (p i), z * b (p i), z * c s (p i)], ?_, ?_, ?_⟩
  · intro i t
    obtain ⟨ha, hb, hc⟩ := nonneg (hp.2.1 i)
    rcases (by decide : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2) t with rfl | rfl | rfl
    · exact mul_nonneg hz.le ha
    · exact mul_nonneg hz.le hb
    · exact mul_nonneg hz.le hc
  · intro i
    change z * a (p i) + z * b (p i) + z * c s (p i) = _
    rw [← mul_add, ← mul_add, a_add_b_add_c, hzh]
  · intro i j hij
    change 2 < (z * a (p i) - z * a (p j))^2 +
      (z * b (p i) - z * b (p j))^2 + (z * c s (p i) - z * c s (p j))^2
    calc
      2 < z^2 * 6 := by linarith only [hscaleSq]
      _ ≤ z^2 * _ := mul_le_mul_of_nonneg_left (pairBound i j hij) (sq_nonneg z)
      _ = _ := by ring

end T20.Subdivision

namespace T20.Subdivision
open LeapsInBounds LeapsInBounds.CircleInTriangle

abbrev Cell := Fin 3 → ℕ
abbrev Point := Fin 3 → ℝ

def separated (x y : Point) : Prop :=
  2 < (x 0-y 0)^2 + (x 1-y 1)^2 + (x 2-y 2)^2

def located (k : ℕ) (u : Cell) (p : Point) : Prop :=
  inCell u p ∧ p 0 + p 1 + p 2 = (k : ℝ)

/-- No assignment to these labels has the required pairwise separation. -/
def Forbidden (k : ℕ) (S : Finset Cell) : Prop :=
  ∀ x : Cell → Point, (∀ u ∈ S, located k u (x u)) →
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → separated (x u) (x v)) → False

/-- Every selection of n distinct labels fully contains a certified support. -/
def Exhaustive (k n : ℕ) (family : Finset (Finset Cell)) : Prop :=
  ∀ A : Finset Cell, A.card = n → (∀ u ∈ A, valid k u) →
    ∃ S ∈ family, S ⊆ A

theorem lower_of_cover {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    {family : Finset (Finset Cell)}
    (cover : Exhaustive k n family) (blocked : ∀ S ∈ family, Forbidden k S) :
    LowerBound n (2 * (k : ℝ) + 2 * √3) := by
  intro s p pack
  by_contra! h
  obtain ⟨q, nn, sums, far⟩ := normalize_packing hn (by omega : 0 < k) p pack h
  choose f good box using fun i => exists_valid_cell hk (q i) (nn i) (sums i)
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have bi := box i
    rw [eq] at bi
    exact (not_lt_of_ge (same_cell_bound (good j) bi (box j) (sums i) (sums j))) (far i j ne)
  let A : Finset Cell := Finset.univ.image f
  have count : A.card = n := by
    rw [show A = Finset.univ.image f from rfl, Finset.card_image_of_injective _ inj]
    simp
  have legal (u : Cell) (hu : u ∈ A) : valid k u := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact good i
  obtain ⟨S,cert,inside⟩ := cover A count legal
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let r := Function.invFun f
  have back (u : Cell) (hu : u ∈ S) : f (r u) = u := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (inside hu)
    exact congrArg f (Function.leftInverse_invFun inj i)
  apply blocked S cert (fun u => q (r u))
  · intro u hu
    have hb := box (r u)
    rw [back u hu] at hb
    exact ⟨hb,sums (r u)⟩
  · intro u hu v hv ne
    apply far
    intro eq
    exact ne ((back u hu).symm.trans ((congrArg f eq).trans (back v hv)))

theorem lower_twenty_of_cover {family : Finset (Finset Cell)}
    (cover : Exhaustive 5 20 family) (blocked : ∀ S ∈ family, Forbidden 5 S) :
    RadicalLowerBound 20 [(10,1),(2,3)] 1 := by
  have h := lower_of_cover (by decide : 2 ≤ 20) (by decide : 2 ≤ 5) cover blocked
  norm_num [RadicalLowerBound, radical] at h ⊢
  exact h

end T20.Subdivision

/-! ## Embedding -/

namespace T20.Subdivision

/-- Sum of the three barycentric coordinates, in the order used by the board. -/
def boardSum (a : Fin 3 → ℝ) : ℝ := a 0 + a 1 + a 2

private theorem boardSum_perm (f : Fin 3 ≃ Fin 3) (a : Fin 3 → ℝ) :
    boardSum (fun i => a (f i)) = boardSum a := by
  simpa [boardSum, Fin.sum_univ_three, add_assoc] using (Equiv.sum_comp f a)

/-- The permutation reads source coordinate `f i` for target coordinate `i`.
    Reflected labels have lower corner `w i - u (f i)`. -/
def mapsLabel (f : Fin 3 ≃ Fin 3) (reflected : Bool) (w : Fin 3 → ℝ)
    (u v : Fin 3 → ℕ) : Prop :=
  ∀ i, (v i : ℝ) =
    if reflected then w i - (u (f i) : ℝ) else w i + (u (f i) : ℝ)

/-- Inverse point map. Reflection exchanges the lower and upper faces of each box. -/
def pullPoint (f : Fin 3 ≃ Fin 3) (reflected : Bool) (w q : Fin 3 → ℝ)
    (j : Fin 3) : ℝ :=
  let i := f.symm j
  if reflected then w i + 1 - q i else q i - w i

theorem pullPoint_inCell {f : Fin 3 ≃ Fin 3} {b : Bool} {w q : Fin 3 → ℝ}
    {u v : Fin 3 → ℕ} (hm : mapsLabel f b w u v) (hq : inCell v q) :
    inCell u (pullPoint f b w q) := by
  intro j
  have hl := hm (f.symm j)
  have h0 := (hq (f.symm j)).1
  have h1 := (hq (f.symm j)).2
  cases b <;> simp [pullPoint] at hl ⊢ <;> constructor <;> linarith only [hl,h0,h1]

theorem pullPoint_boardSum {k K : ℕ} {f : Fin 3 ≃ Fin 3} {b : Bool}
    {w q : Fin 3 → ℝ} (hq : boardSum q = (K : ℝ))
    (hw : boardSum w = if b then (K : ℝ) + (k : ℝ) - 3 else (K : ℝ) - (k : ℝ)) :
    boardSum (pullPoint f b w q) = (k : ℝ) := by
  rw [← boardSum_perm f (pullPoint f b w q)]
  cases b <;> simp [boardSum, pullPoint] at hw hq ⊢ <;> linarith

def boardSquaredDifference (p q : Fin 3 → ℝ) : ℝ :=
  boardSum (fun i => (p i - q i)^2)

theorem pullPoint_squaredDifference (f : Fin 3 ≃ Fin 3) (b : Bool)
    (w p q : Fin 3 → ℝ) :
    boardSquaredDifference (pullPoint f b w p) (pullPoint f b w q) =
      boardSquaredDifference p q := by
  unfold boardSquaredDifference
  rw [← boardSum_perm f (fun j => (pullPoint f b w p j - pullPoint f b w q j)^2)]
  cases b <;> simp [boardSum, pullPoint]
  ring

/-- If two source cells are sent to the same target cell, their labels agree. -/
theorem mapsLabel_injective {f : Fin 3 ≃ Fin 3} {b : Bool} {w : Fin 3 → ℝ}
    {u₁ u₂ v : Fin 3 → ℕ} (h₁ : mapsLabel f b w u₁ v) (h₂ : mapsLabel f b w u₂ v) :
    u₁ = u₂ := by
  funext j
  have e₁ := h₁ (f.symm j)
  have e₂ := h₂ (f.symm j)
  have h : (u₁ j : ℝ) = (u₂ j : ℝ) := by
    cases b <;> simp at e₁ e₂ <;> linarith only [e₁,e₂]
  exact_mod_cast h

end T20.Subdivision

/-! ## Weights -/

namespace T20.Subdivision

/-- Barycentric weights inside one small triangle, in the certificate's
coordinate order. -/
noncomputable def weightsAt (k : ℕ) (u : Cell) (x : Point) (i : Fin 3) : ℝ :=
  if u 0 + u 1 + u 2 + 1 = k then x i - (u i : ℝ) else (u i : ℝ) + 1 - x i

theorem weightsAt_simplex {k : ℕ} {u : Cell} {p : Point}
    (hu : valid k u) (hp : located k u p) :
    (∀ i, 0 ≤ weightsAt k u p i) ∧ (∑ i, weightsAt k u p i) = 1 := by
  obtain ⟨hb,hs⟩ := hp
  constructor
  · intro i
    unfold weightsAt
    split
    · exact sub_nonneg.mpr (hb i).1
    · exact sub_nonneg.mpr (hb i).2
  · rw [Fin.sum_univ_three]
    by_cases h : u 0 + u 1 + u 2 + 1 = k
    · have h' : (u 0 : ℝ) + u 1 + u 2 + 1 = k := by exact_mod_cast h
      simp only [weightsAt,h,↓reduceIte]
      linarith only [h',hs]
    · have g := hu.resolve_left h
      have g' : (u 0 : ℝ) + u 1 + u 2 + 2 = k := by exact_mod_cast g
      simp only [weightsAt,h,↓reduceIte]
      linarith only [g',hs]

/-- The order on the board is exactly the order used to assign cell IDs.
The higher level comes first, then lexicographic order of the first two
coordinates in each level. -/
def levelCells (m : ℕ) : List Cell :=
  (List.range (m+1)).flatMap fun i =>
    (List.range (m+1-i)).map fun j => ![i,j,m-i-j]

def grid (k : ℕ) : List Cell := levelCells (k-1) ++ levelCells (k-2)

theorem mem_level {m : ℕ} {u : Cell} (hu : u 0 + u 1 + u 2 = m) : u ∈ levelCells m := by
  refine List.mem_flatMap.mpr ⟨u 0,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_map.mpr ⟨u 1,List.mem_range.mpr (by omega),?_⟩
  funext t
  rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) t with rfl | rfl | rfl
  · rfl
  · rfl
  · change m - u 0 - u 1 = u 2
    omega

theorem mem_grid {k : ℕ} {u : Cell} (hu : valid k u) : u ∈ grid k := by
  apply List.mem_append.mpr
  rcases hu with h | h
  · exact Or.inl (mem_level (by omega))
  · exact Or.inr (mem_level (by omega))

theorem grid_size : (grid 5).length = 25 := by decide

end T20.Subdivision
