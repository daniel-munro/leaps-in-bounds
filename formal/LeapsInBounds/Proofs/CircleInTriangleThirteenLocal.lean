import LeapsInBounds.Proofs.CircleInTriangleThirteenBase

/-!
# Thirteen disks in an equilateral triangle, the neighborhood of equality

In six leaves of the search, every coordinate differs from the reference
packing by at most 60 in grid units. Let D be the largest absolute difference.
At each contact, the quadratic term in the changes is at most 8D². The lemma
strain absorbs this term and the error from rounding three coefficients
into the term 600D of an integer linear inequality. All exact lengths and
rounding bounds are checked below. Together with the six wall inequalities
these imply that every coordinate displacement is strictly smaller than D.

Prepared by OpenAI Codex for Leaps in Bounds.
-/

namespace T13
open LeapsInBounds LeapsInBounds.CircleInTriangle LeapsInBounds.Proofs.CircleInTriangleBasic

def Smaller (p : Pt) (D : ℝ) :=
  -D < p.x ∧ p.x < D ∧ -D < p.y ∧ p.y < D ∧ -D < p.z ∧ p.z < D

theorem no_contraction (d : ℕ → Pt)
    (bound : ∀ i, live 10 11 13 i = true → Small (d i) 60)
    (step : ∀ D : ℝ, 0 ≤ D → D ≤ 60 → (∀ i, live 10 11 13 i = true → Small (d i) D) →
      ∀ i, live 10 11 13 i = true → Smaller (d i) D) : False := by
  let indices := (Finset.range 16).filter (fun i => live 10 11 13 i = true)
  let radius (p : Pt) := max |p.x| (max |p.y| |p.z|)
  have mem {i : ℕ} (hi : live 10 11 13 i = true) : i ∈ indices := by
    have facts : i < 16 ∧ i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 13 := by simpa [live] using hi
    have hr := facts.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hi⟩
  have nonempty : indices.Nonempty := ⟨0, mem (by decide)⟩
  obtain ⟨k,hk,largest⟩ := Finset.exists_max_image indices (fun i => radius (d i)) nonempty
  have klive : live 10 11 13 k = true := (Finset.mem_filter.mp hk).2
  have lower : 0 ≤ radius (d k) := (abs_nonneg _).trans (le_max_left _ _)
  obtain ⟨xl,xu,yl,yu,zl,zu⟩ := bound k klive
  have upper : radius (d k) ≤ 60 :=
    max_le (abs_le.mpr ⟨xl,xu⟩) (max_le (abs_le.mpr ⟨yl,yu⟩) (abs_le.mpr ⟨zl,zu⟩))
  have allSmall (i : ℕ) (hi : live 10 11 13 i = true) : Small (d i) (radius (d k)) := by
    have h := largest i (mem hi)
    change max |(d i).x| (max |(d i).y| |(d i).z|) ≤ radius (d k) at h
    obtain ⟨hx,hyz⟩ := max_le_iff.mp h
    obtain ⟨hy,hz⟩ := max_le_iff.mp hyz
    exact ⟨(abs_le.mp hx).1, (abs_le.mp hx).2, (abs_le.mp hy).1, (abs_le.mp hy).2,
      (abs_le.mp hz).1, (abs_le.mp hz).2⟩
  obtain ⟨sx,tx,sy,ty,sz,tz⟩ := step _ lower upper allSmall k klive
  have impossible : radius (d k) < radius (d k) :=
    max_lt (abs_lt.mpr ⟨sx,tx⟩) (max_lt (abs_lt.mpr ⟨sy,ty⟩) (abs_lt.mpr ⟨sz,tz⟩))
  exact (lt_irrefl _) impossible

/-! ## The arrangement and the neighborhood used at the six local leaves

The reference triples have sum L. Multiplying by rho puts them in
the grid of height 16384. Each entry of the table of boxes below
allows at most 60 units of motion from the corresponding coordinate. -/

noncomputable def U : ℝ := 1+√3/3+√6/6-√2/2
noncomputable def W : ℝ := 1+√3/3
noncomputable def X : ℝ := (2-√2)/3
noncomputable def Y : ℝ := 5/3+√3/3+√6/6+√2/6

noncomputable def ref (i : ℕ) : Pt := match i with
  | 0 => ⟨0,0,L⟩
  | 1 => ⟨0,1,L-1⟩
  | 2 => ⟨0,2,L-2⟩
  | 3 => ⟨0,L,0⟩
  | 4 => ⟨1,0,L-1⟩
  | 5 => ⟨1,1,L-2⟩
  | 6 => ⟨U,L-U,0⟩
  | 7 => ⟨2,0,L-2⟩
  | 8 => ⟨L-U,U,0⟩
  | 9 => ⟨L,0,0⟩
  | 12 => ⟨X,Y,L-X-Y⟩
  | 14 => ⟨W,W,L-2*W⟩
  | _ => ⟨Y,X,L-X-Y⟩

def zone (i : ℕ) : Box := match i with
  | 0 => ⟨0,0,16325,59,59,16384⟩
  | 1 => ⟨0,4067,12199,59,4185,12317⟩
  | 2 => ⟨0,8192,8074,59,8310,8192⟩
  | 3 => ⟨0,16325,0,59,16384,59⟩
  | 4 => ⟨4067,0,12199,4185,59,12317⟩
  | 5 => ⟨4067,4067,8074,4185,4185,8192⟩
  | 6 => ⟨5216,11050,0,5334,11168,59⟩
  | 7 => ⟨8192,0,8074,8310,59,8192⟩
  | 8 => ⟨11050,5216,0,11168,5334,59⟩
  | 9 => ⟨16325,0,0,16384,59,59⟩
  | 12 => ⟨747,11856,3604,865,11974,3722⟩
  | 14 => ⟨6449,6449,3310,6567,6567,3428⟩
  | _ => ⟨11856,747,3604,11974,865,3722⟩

noncomputable def errorAt (m : Packing 10 11 13) (i : ℕ) : Pt :=
  ⟨(m.p i).x-rho*(ref i).x,(m.p i).y-rho*(ref i).y,(m.p i).z-rho*(ref i).z⟩

lemma product_L : rho * L = 16384 := by
  exact div_mul_cancel₀ _ (show (0:ℝ) < L by unfold L; positivity).ne'

lemma indices {i : ℕ} (h : live 10 11 13 i = true) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 12 ∨ i = 14 ∨ i = 15 := by
  simp only [live,decide_eq_true_eq] at h
  omega

lemma sum_error (m : Packing 10 11 13) (i : ℕ) (h : live 10 11 13 i = true) :
    (errorAt m i).x + (errorAt m i).y + (errorAt m i).z = 0 := by
  have sm : (ref i).x + (ref i).y + (ref i).z = L := by
    rcases indices h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [ref]; ring
  dsimp only [errorAt]
  linear_combination (m.valid i h).2.2.2 - rho*sm - product_L

lemma limits : 14142135/10000000 ≤ √2 ∧ √2 ≤ 14142136/10000000 ∧
    17320508/10000000 ≤ √3 ∧ √3 ≤ 17320509/10000000 ∧
    24494897/10000000 ≤ √6 ∧ √6 ≤ 24494898/10000000 := by
  norm_num [Real.le_sqrt,Real.sqrt_le_iff]

private lemma one_axis {p r : ℝ} {a b : ℕ} (hp : a ≤ p) (hq : p ≤ b)
    (l : ((b:ℝ)-60)*L ≤ 16384*r) (u : 16384*r ≤ ((a:ℝ)+60)*L) :
    -60 ≤ p-rho*r ∧ p-rho*r ≤ 60 := by
  have hl : 0 < L := by unfold L; positivity
  have eq : rho*r = 16384*r/L := by unfold rho; ring
  rw [eq]
  constructor
  · linarith only [hp,(div_le_iff₀ hl).mpr u]
  · linarith only [hq,(le_div_iff₀ hl).mpr l]

set_option maxHeartbeats 5000000 in
lemma error_bound (m : Packing 10 11 13) (i : ℕ) (h : live 10 11 13 i = true)
    (b : Inside (zone i) (m.p i)) : Small (errorAt m i) 60 := by
  obtain ⟨lx,ly,lz,ux,uy,uz⟩ := b
  have est : (↑(zone i).u - 60) * L ≤ 16384 * (ref i).x ∧
      16384 * (ref i).x ≤ (↑(zone i).x + 60) * L ∧
      (↑(zone i).v - 60) * L ≤ 16384 * (ref i).y ∧
      16384 * (ref i).y ≤ (↑(zone i).y + 60) * L ∧
      (↑(zone i).w - 60) * L ≤ 16384 * (ref i).z ∧
      16384 * (ref i).z ≤ (↑(zone i).z + 60) * L := by
    obtain ⟨a,b,c,d,e,f⟩ := limits
    rcases indices h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      norm_num [zone,ref,U,W,X,Y,L]
      repeat' apply And.intro
    all_goals linarith only [a,b,c,d,e,f]
  obtain ⟨a,b,c,d,e,f⟩ := est
  obtain ⟨ix,jx⟩ := one_axis lx ux a b
  obtain ⟨iy,jy⟩ := one_axis ly uy c d
  exact ⟨ix,jx,iy,jy,one_axis lz uz e f⟩

noncomputable def edge (i j : ℕ) : Pt :=
  ⟨(ref i).x-(ref j).x,(ref i).y-(ref j).y,(ref i).z-(ref j).z⟩

def Contact (i j : ℕ) (r : Pt) : Prop :=
  (edge i j).x^2 + (edge i j).y^2 + (edge i j).z^2 = 2 ∧
  Small ⟨10000*(edge i j).x-r.x,10000*(edge i j).y-r.y,10000*(edge i j).z-r.z⟩ 1

lemma relation (m : Packing 10 11 13) {D : ℝ} (hd : 0 ≤ D) (hs : D ≤ 60)
    (bound : ∀ i, live 10 11 13 i = true → Small (errorAt m i) D)
    (i j : ℕ) (r : Pt) (hi : live 10 11 13 i = true) (hj : live 10 11 13 j = true)
    (ne : i ≠ j) (c : Contact i j r) :
    0 < 600*D+r.x*((errorAt m i).x-(errorAt m j).x)+
      r.y*((errorAt m i).y-(errorAt m j).y)+r.z*((errorAt m i).z-(errorAt m j).z) := by
  apply strain hd hs (bound i hi) (bound j hj) ((sum_error m i hi).trans (sum_error m j hj).symm)
    c.1 _ c.2 (m.apart i j hi hj ne)
  dsimp only [edge,errorAt]
  constructor
  · ring
  constructor <;> ring

lemma products :
    √2*√2 = 2 ∧ √3*√3 = 3 ∧ √6*√6 = 6 ∧ √2*√3 = √6 ∧
    √2*√6 = 2*√3 ∧ √3*√6 = 3*√2 := by
  have a : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  have b : √6 * √6 = (6:ℝ) := Real.mul_self_sqrt (by norm_num)
  have c : √2 * √3 = √(6:ℝ) := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  refine ⟨a,sqrt3_mul_self,b,c,?_,?_⟩
  · rw [← c,← mul_assoc,a]
  · rw [← c,mul_comm (√2),← mul_assoc,sqrt3_mul_self]

set_option maxHeartbeats 6000000 in
lemma contacts :
    Contact 0 1 ⟨0,-10000,10000⟩ ∧
    Contact 0 4 ⟨-10000,0,10000⟩ ∧
    Contact 1 2 ⟨0,-10000,10000⟩ ∧
    Contact 1 4 ⟨-10000,10000,0⟩ ∧
    Contact 1 5 ⟨-10000,0,10000⟩ ∧
    Contact 2 5 ⟨-10000,10000,0⟩ ∧
    Contact 2 12 ⟨-1953,-8880,10832⟩ ∧
    Contact 3 12 ⟨-1953,10832,-8880⟩ ∧
    Contact 4 5 ⟨0,-10000,10000⟩ ∧
    Contact 4 7 ⟨-10000,0,10000⟩ ∧
    Contact 5 7 ⟨-10000,10000,0⟩ ∧
    Contact 5 14 ⟨-5774,-5774,11547⟩ ∧
    Contact 6 12 ⟨10832,-1953,-8880⟩ ∧
    Contact 6 14 ⟨-2989,11154,-8165⟩ ∧
    Contact 7 15 ⟨-8880,-1953,10832⟩ ∧
    Contact 8 14 ⟨11154,-2989,-8165⟩ ∧
    Contact 8 15 ⟨-1953,10832,-8880⟩ ∧
    Contact 9 15 ⟨10832,-1953,-8880⟩ := by
  obtain ⟨a,b,c,d,e,f⟩ := limits
  obtain ⟨g,h,i,j,k,l⟩ := products
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    constructor
    · simp only [edge,ref,U,W,X,Y,L]
      linarith only [g,h,i,j,k,l]
    · simp only [Small,edge,ref,U,W,X,Y,L]
      repeat' apply And.intro
      all_goals linarith only [a,b,c,d,e,f]

def Rules (d : ℕ → Pt) (D : ℝ) : Prop :=
  (d 0).x = 0 ∧
  (d 0).y = 0 ∧
  (d 0).z = 0 ∧
  (d 3).x = 0 ∧
  (d 3).y = 0 ∧
  (d 3).z = 0 ∧
  (d 9).x = 0 ∧
  (d 9).y = 0 ∧
  (d 9).z = 0 ∧
  (d 1).x + (d 1).y + (d 1).z = 0 ∧
  (d 2).x + (d 2).y + (d 2).z = 0 ∧
  (d 4).x + (d 4).y + (d 4).z = 0 ∧
  (d 5).x + (d 5).y + (d 5).z = 0 ∧
  (d 6).x + (d 6).y + (d 6).z = 0 ∧
  (d 7).x + (d 7).y + (d 7).z = 0 ∧
  (d 8).x + (d 8).y + (d 8).z = 0 ∧
  (d 12).x + (d 12).y + (d 12).z = 0 ∧
  (d 14).x + (d 14).y + (d 14).z = 0 ∧
  (d 15).x + (d 15).y + (d 15).z = 0 ∧
  0 ≤ (d 1).x ∧
  0 ≤ (d 2).x ∧
  0 ≤ (d 4).y ∧
  0 ≤ (d 7).y ∧
  0 ≤ (d 6).z ∧
  0 ≤ (d 8).z ∧
  0 < 600*D + (-10000)*((d 0).y-(d 1).y) + (10000)*((d 0).z-(d 1).z) ∧
  0 < 600*D + (-10000)*((d 0).x-(d 4).x) + (10000)*((d 0).z-(d 4).z) ∧
  0 < 600*D + (-10000)*((d 1).y-(d 2).y) + (10000)*((d 1).z-(d 2).z) ∧
  0 < 600*D + (-10000)*((d 1).x-(d 4).x) + (10000)*((d 1).y-(d 4).y) ∧
  0 < 600*D + (-10000)*((d 1).x-(d 5).x) + (10000)*((d 1).z-(d 5).z) ∧
  0 < 600*D + (-10000)*((d 2).x-(d 5).x) + (10000)*((d 2).y-(d 5).y) ∧
  0 < 600*D + (-1953)*((d 2).x-(d 12).x) + (-8880)*((d 2).y-(d 12).y) + (10832)*((d 2).z-(d 12).z) ∧
  0 < 600*D + (-1953)*((d 3).x-(d 12).x) + (10832)*((d 3).y-(d 12).y) + (-8880)*((d 3).z-(d 12).z) ∧
  0 < 600*D + (-10000)*((d 4).y-(d 5).y) + (10000)*((d 4).z-(d 5).z) ∧
  0 < 600*D + (-10000)*((d 4).x-(d 7).x) + (10000)*((d 4).z-(d 7).z) ∧
  0 < 600*D + (-10000)*((d 5).x-(d 7).x) + (10000)*((d 5).y-(d 7).y) ∧
  0 < 600*D + (-5774)*((d 5).x-(d 14).x) + (-5774)*((d 5).y-(d 14).y) + (11547)*((d 5).z-(d 14).z) ∧
  0 < 600*D + (10832)*((d 6).x-(d 12).x) + (-1953)*((d 6).y-(d 12).y) + (-8880)*((d 6).z-(d 12).z) ∧
  0 < 600*D + (-2989)*((d 6).x-(d 14).x) + (11154)*((d 6).y-(d 14).y) + (-8165)*((d 6).z-(d 14).z) ∧
  0 < 600*D + (-8880)*((d 7).x-(d 15).x) + (-1953)*((d 7).y-(d 15).y) + (10832)*((d 7).z-(d 15).z) ∧
  0 < 600*D + (11154)*((d 8).x-(d 14).x) + (-2989)*((d 8).y-(d 14).y) + (-8165)*((d 8).z-(d 14).z) ∧
  0 < 600*D + (-1953)*((d 8).x-(d 15).x) + (10832)*((d 8).y-(d 15).y) + (-8880)*((d 8).z-(d 15).z) ∧
  0 < 600*D + (10832)*((d 9).x-(d 15).x) + (-1953)*((d 9).y-(d 15).y) + (-8880)*((d 9).z-(d 15).z)

set_option maxHeartbeats 2200000 in
lemma derive (m : Packing 10 11 13) {D : ℝ} (hd : 0 ≤ D) (hs : D ≤ 60)
    (bound : ∀ i, live 10 11 13 i = true → Small (errorAt m i) D) :
    Rules (errorAt m) D := by
  have fix0 : (errorAt m 0).x = 0 ∧ (errorAt m 0).y = 0 ∧ (errorAt m 0).z = 0 := by
    obtain ⟨a,b,c,d,e,f⟩ := m.init 0 (by decide)
    norm_num [start,errorAt,ref,product_L] at a b c d e f ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
  have fix3 : (errorAt m 3).x = 0 ∧ (errorAt m 3).y = 0 ∧ (errorAt m 3).z = 0 := by
    obtain ⟨a,b,c,d,e,f⟩ := m.init 3 (by decide)
    norm_num [start,errorAt,ref,product_L] at a b c d e f ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
  have fix9 : (errorAt m 9).x = 0 ∧ (errorAt m 9).y = 0 ∧ (errorAt m 9).z = 0 := by
    obtain ⟨a,b,c,d,e,f⟩ := m.init 9 (by decide)
    norm_num [start,errorAt,ref,product_L] at a b c d e f ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
  have w1 : 0 ≤ (errorAt m 1).x := by
    simpa [errorAt,ref] using (m.valid 1 (by decide)).1
  have w2 : 0 ≤ (errorAt m 2).x := by
    simpa [errorAt,ref] using (m.valid 2 (by decide)).1
  have w4 : 0 ≤ (errorAt m 4).y := by
    simpa [errorAt,ref] using (m.valid 4 (by decide)).2.1
  have w7 : 0 ≤ (errorAt m 7).y := by
    simpa [errorAt,ref] using (m.valid 7 (by decide)).2.1
  have w6 : 0 ≤ (errorAt m 6).z := by
    simpa [errorAt,ref] using (m.valid 6 (by decide)).2.2.1
  have w8 : 0 ≤ (errorAt m 8).z := by
    simpa [errorAt,ref] using (m.valid 8 (by decide)).2.2.1
  obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17⟩ := contacts
  refine ⟨fix0.1, fix0.2.1, fix0.2.2,
    fix3.1, fix3.2.1, fix3.2.2,
    fix9.1, fix9.2.1, fix9.2.2,
    sum_error m 1 (by decide), sum_error m 2 (by decide), sum_error m 4 (by decide),
    sum_error m 5 (by decide), sum_error m 6 (by decide), sum_error m 7 (by decide),
    sum_error m 8 (by decide), sum_error m 12 (by decide), sum_error m 14 (by decide),
    sum_error m 15 (by decide), w1, w2,
    w4, w7, w6,
    w8, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_,
    ?_⟩
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 0 1 ⟨0,-10000,10000⟩ (by decide) (by decide) (by decide) c0
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 0 4 ⟨-10000,0,10000⟩ (by decide) (by decide) (by decide) c1
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 1 2 ⟨0,-10000,10000⟩ (by decide) (by decide) (by decide) c2
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 1 4 ⟨-10000,10000,0⟩ (by decide) (by decide) (by decide) c3
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 1 5 ⟨-10000,0,10000⟩ (by decide) (by decide) (by decide) c4
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 2 5 ⟨-10000,10000,0⟩ (by decide) (by decide) (by decide) c5
  · exact relation m hd hs bound 2 12 ⟨-1953,-8880,10832⟩ (by decide) (by decide) (by decide) c6
  · exact relation m hd hs bound 3 12 ⟨-1953,10832,-8880⟩ (by decide) (by decide) (by decide) c7
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 4 5 ⟨0,-10000,10000⟩ (by decide) (by decide) (by decide) c8
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 4 7 ⟨-10000,0,10000⟩ (by decide) (by decide) (by decide) c9
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 5 7 ⟨-10000,10000,0⟩ (by decide) (by decide) (by decide) c10
  · exact relation m hd hs bound 5 14 ⟨-5774,-5774,11547⟩ (by decide) (by decide) (by decide) c11
  · exact relation m hd hs bound 6 12 ⟨10832,-1953,-8880⟩ (by decide) (by decide) (by decide) c12
  · exact relation m hd hs bound 6 14 ⟨-2989,11154,-8165⟩ (by decide) (by decide) (by decide) c13
  · exact relation m hd hs bound 7 15 ⟨-8880,-1953,10832⟩ (by decide) (by decide) (by decide) c14
  · exact relation m hd hs bound 8 14 ⟨11154,-2989,-8165⟩ (by decide) (by decide) (by decide) c15
  · exact relation m hd hs bound 8 15 ⟨-1953,10832,-8880⟩ (by decide) (by decide) (by decide) c16
  · exact relation m hd hs bound 9 15 ⟨10832,-1953,-8880⟩ (by decide) (by decide) (by decide) c17

set_option maxHeartbeats 24000000 in
/-- Each of the sixty nontrivial signed coordinate displacements is
strictly below D. All coefficients in this linear system are integers. -/
theorem contracted (d : ℕ → Pt) (D : ℝ) (hd : 0 ≤ D) (h : Rules d D) :
    ∀ i, live 10 11 13 i = true → Smaller (d i) D := by
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 12 ∨ i = 14 ∨ i = 15 := by
    simp only [live,decide_eq_true_eq] at hi
    omega
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,
    h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,
    h40,h41,h42⟩ := h
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    unfold Smaller
    repeat' apply And.intro
  all_goals linarith

/-- Any box at a local leaf must be a subset of the independently
specified zone for the corresponding cell. -/
def within (s z : Box) : Bool :=
  decide (z.x ≤ s.x ∧ z.y ≤ s.y ∧ z.z ≤ s.z ∧ s.u ≤ z.u ∧ s.v ≤ z.v ∧ s.w ≤ z.w)

theorem inner_box {s z : Box} {p : Pt} (hs : Inside s p) (chk : within s z = true) :
    Inside z p := by
  obtain ⟨lx,ly,lz,ux,uy,uz⟩ := hs
  obtain ⟨a,b,c,d,e,f⟩ : z.x ≤ s.x ∧ z.y ≤ s.y ∧ z.z ≤ s.z ∧ s.u ≤ z.u ∧
      s.v ≤ z.v ∧ s.w ≤ z.w := of_decide_eq_true chk
  exact ⟨(Nat.cast_le.mpr a).trans lx,(Nat.cast_le.mpr b).trans ly,(Nat.cast_le.mpr c).trans lz,
    ux.trans (Nat.cast_le.mpr d), uy.trans (Nat.cast_le.mpr e), uz.trans (Nat.cast_le.mpr f)⟩

theorem local_end (m : Packing 10 11 13)
    (h0 : Inside (zone 0) (m.p 0))
    (h1 : Inside (zone 1) (m.p 1))
    (h2 : Inside (zone 2) (m.p 2))
    (h3 : Inside (zone 3) (m.p 3))
    (h4 : Inside (zone 4) (m.p 4))
    (h5 : Inside (zone 5) (m.p 5))
    (h6 : Inside (zone 6) (m.p 6))
    (h7 : Inside (zone 7) (m.p 7))
    (h8 : Inside (zone 8) (m.p 8))
    (h9 : Inside (zone 9) (m.p 9))
    (h12 : Inside (zone 12) (m.p 12))
    (h14 : Inside (zone 14) (m.p 14))
    (h15 : Inside (zone 15) (m.p 15)) : False := by
  apply no_contraction (errorAt m)
  · intro i hi
    apply error_bound m i hi
    rcases indices hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · intro D hd hs bound
    exact contracted (errorAt m) D hd (derive m hd hs bound)

end T13
