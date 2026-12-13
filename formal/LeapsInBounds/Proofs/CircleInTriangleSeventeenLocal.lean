import LeapsInBounds.Proofs.CircleInTriangleSeventeenBase

namespace T17
open LeapsInBounds LeapsInBounds.CircleInTriangle LeapsInBounds.Proofs.CircleInTriangleBasic

/-!
Melissen and Schuur (1995), Figure 2(a,b,c). The first core uses the sixteen
fixed sites only, leaving the movable site unrestricted. For each core, the
integer contact system forces the largest coordinate displacement to decrease.
-/
set_option maxHeartbeats 48000000
set_option maxRecDepth 8192
set_option Elab.async false

def Smaller (p : Pt) (D : ℝ) :=
  -D < p.x ∧ p.x < D ∧ -D < p.y ∧ p.y < D ∧ -D < p.z ∧ p.z < D

theorem no_contraction (s : ℕ) (s0 : live s 0 = true) (d : ℕ → Pt)
    (bound : ∀ i, live s i = true → Small (d i) 1700)
    (step : ∀ D : ℝ, 0 ≤ D → D ≤ 1700 → (∀ i, live s i = true → Small (d i) D) →
      ∀ i, live s i = true → Smaller (d i) D) : False := by
  let indices := (Finset.range 25).filter (fun i => live s i = true)
  let radius (p : Pt) := max |p.x| (max |p.y| |p.z|)
  have mem {i : ℕ} (hi : live s i = true) : i ∈ indices := by
    have facts : i < 25 ∧ s.testBit i = true := by simpa [live] using hi
    have hr := facts.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hi⟩
  have nonempty : indices.Nonempty := ⟨0, mem s0⟩
  obtain ⟨k,hk,largest⟩ := Finset.exists_max_image indices (fun i => radius (d i)) nonempty
  have klive : live s k = true := (Finset.mem_filter.mp hk).2
  have lower : 0 ≤ radius (d k) := (abs_nonneg _).trans (le_max_left _ _)
  obtain ⟨xl,xu,yl,yu,zl,zu⟩ := bound k klive
  have upper : radius (d k) ≤ 1700 :=
    max_le (abs_le.mpr ⟨xl,xu⟩) (max_le (abs_le.mpr ⟨yl,yu⟩) (abs_le.mpr ⟨zl,zu⟩))
  have allSmall (i : ℕ) (hi : live s i = true) : Small (d i) (radius (d k)) := by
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


lemma product_L : rho * L = 327680 := by
  exact div_mul_cancel₀ _ length_pos.ne'

lemma limits : 1732050807/1000000000 ≤ √3 ∧ √3 ≤ 1732050808/1000000000 := by
  norm_num [Real.le_sqrt,Real.sqrt_le_iff]

private lemma one_axis {p r : ℝ} {a b : ℕ} (hp : a ≤ p) (hq : p ≤ b)
    (l : ((b:ℝ)-1700)*L ≤ 327680*r) (u : 327680*r ≤ ((a:ℝ)+1700)*L) :
    -1700 ≤ p-rho*r ∧ p-rho*r ≤ 1700 := by
  have hl : 0 < L := by unfold L; positivity
  have eq : rho*r = 327680*r/L := by unfold rho; ring
  rw [eq]
  constructor
  · linarith only [hp,(div_le_iff₀ hl).mpr u]
  · linarith only [hq,(le_div_iff₀ hl).mpr l]



namespace Core1

noncomputable def ref (i : ℕ) : Pt := match i with
  | 0 => ⟨0,0,L⟩
  | 1 => ⟨0,1,L-1⟩
  | 2 => ⟨0,L-2,2⟩
  | 3 => ⟨0,L-1,1⟩
  | 4 => ⟨0,L,0⟩
  | 5 => ⟨1,0,L-1⟩
  | 7 => ⟨1,L-2,1⟩
  | 8 => ⟨1,L-1,0⟩
  | 9 => ⟨L-2,0,2⟩
  | 10 => ⟨L-2,1,1⟩
  | 12 => ⟨L-1,0,1⟩
  | 13 => ⟨L-1,1,0⟩
  | 14 => ⟨L,0,0⟩
  | 16 => ⟨√3/3,1+√3/3,2+√3/3⟩
  | 19 => ⟨1+√3/3,√3/3,2+√3/3⟩
  | _ => ⟨1+√3/3,1+√3/3,1+√3/3⟩

def zone (i : ℕ) : Box := match i with
  | 0 => ⟨0,0,325981,1699,1699,327680⟩
  | 1 => ⟨0,67548,256734,1699,70946,260132⟩
  | 2 => ⟨0,187487,136795,1699,190885,140193⟩
  | 3 => ⟨0,256734,67548,1699,260132,70946⟩
  | 4 => ⟨0,325981,0,1699,327680,1699⟩
  | 5 => ⟨67548,0,256734,70946,1699,260132⟩
  | 7 => ⟨67548,187487,67548,70946,190885,70946⟩
  | 8 => ⟨67548,256734,0,70946,260132,1699⟩
  | 9 => ⟨187487,0,136795,190885,1699,140193⟩
  | 10 => ⟨187487,67548,67548,190885,70946,70946⟩
  | 12 => ⟨256734,0,67548,260132,1699,70946⟩
  | 13 => ⟨256734,67548,0,260132,70946,1699⟩
  | 14 => ⟨325981,0,0,327680,1699,1699⟩
  | 16 => ⟨38281,107528,176775,41679,110926,180173⟩
  | 19 => ⟨107528,38281,176775,110926,41679,180173⟩
  | _ => ⟨107528,107528,107528,110926,110926,110926⟩

noncomputable def errorAt (m : Packing 1669055) (i : ℕ) : Pt :=
  ⟨(m.p i).x-rho*(ref i).x,(m.p i).y-rho*(ref i).y,(m.p i).z-rho*(ref i).z⟩

lemma indices {i : ℕ} (h : live 1669055 i = true) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 16 ∨ i = 19 ∨ i = 20 := by
  have sm : i < 25 := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have ok : ∀ j : Fin 25, live 1669055 j.val = true →
      j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 7 ∨ j.val = 8 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 12 ∨ j.val = 13 ∨ j.val = 14 ∨ j.val = 16 ∨ j.val = 19 ∨ j.val = 20 := by decide
  exact ok ⟨i,sm⟩ h

lemma sum_error (m : Packing 1669055) (i : ℕ) (h : live 1669055 i = true) :
    (errorAt m i).x + (errorAt m i).y + (errorAt m i).z = 0 := by
  have sm : (ref i).x + (ref i).y + (ref i).z = L := by
    rcases indices h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [ref,L]; ring
  dsimp only [errorAt]
  linear_combination (m.valid i h).2.2.2 - rho*sm - product_L

lemma error_bound (m : Packing 1669055) (i : ℕ) (h : live 1669055 i = true)
    (b : Inside (zone i) (m.p i)) : Small (errorAt m i) 1700 := by
  obtain ⟨lx,ly,lz,ux,uy,uz⟩ := b
  have est : (↑(zone i).u - 1700) * L ≤ 327680 * (ref i).x ∧
      327680 * (ref i).x ≤ (↑(zone i).x + 1700) * L ∧
      (↑(zone i).v - 1700) * L ≤ 327680 * (ref i).y ∧
      327680 * (ref i).y ≤ (↑(zone i).y + 1700) * L ∧
      (↑(zone i).w - 1700) * L ≤ 327680 * (ref i).z ∧
      327680 * (ref i).z ≤ (↑(zone i).z + 1700) * L := by
    obtain ⟨a,b⟩ := limits
    rcases indices h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      norm_num [zone,ref,L]
      repeat' apply And.intro
    all_goals linarith only [a,b]
  obtain ⟨a,b,c,d,e,f⟩ := est
  obtain ⟨ix,jx⟩ := one_axis lx ux a b
  obtain ⟨iy,jy⟩ := one_axis ly uy c d
  exact ⟨ix,jx,iy,jy,one_axis lz uz e f⟩

noncomputable def edge (i j : ℕ) : Pt :=
  ⟨(ref i).x-(ref j).x,(ref i).y-(ref j).y,(ref i).z-(ref j).z⟩

def Contact (i j : ℕ) (r : Pt) : Prop :=
  (edge i j).x^2 + (edge i j).y^2 + (edge i j).z^2 = 2 ∧
  Small ⟨10000*(edge i j).x-r.x,10000*(edge i j).y-r.y,10000*(edge i j).z-r.z⟩ 1

lemma relation (m : Packing 1669055) {D : ℝ} (hd : 0 ≤ D) (hs : D ≤ 1700)
    (bound : ∀ i, live 1669055 i = true → Small (errorAt m i) D)
    (i j : ℕ) (r : Pt) (hi : live 1669055 i = true) (hj : live 1669055 j = true)
    (ne : i ≠ j) (c : Contact i j r) :
    0 < 1000*D+r.x*((errorAt m i).x-(errorAt m j).x)+
      r.y*((errorAt m i).y-(errorAt m j).y)+r.z*((errorAt m i).z-(errorAt m j).z) := by
  apply strain hd hs (bound i hi) (bound j hj) ((sum_error m i hi).trans (sum_error m j hj).symm)
    c.1 _ c.2 (m.apart i j hi hj ne)
  dsimp only [edge,errorAt]
  constructor
  · ring
  constructor <;> ring

lemma contacts :
    Contact 0 1 ⟨0,-10000,10000⟩ ∧
    Contact 0 5 ⟨-10000,0,10000⟩ ∧
    Contact 1 5 ⟨-10000,10000,0⟩ ∧
    Contact 1 16 ⟨-5774,-5774,11547⟩ ∧
    Contact 2 3 ⟨0,-10000,10000⟩ ∧
    Contact 2 7 ⟨-10000,0,10000⟩ ∧
    Contact 2 16 ⟨-5774,11547,-5774⟩ ∧
    Contact 3 4 ⟨0,-10000,10000⟩ ∧
    Contact 3 7 ⟨-10000,10000,0⟩ ∧
    Contact 3 8 ⟨-10000,0,10000⟩ ∧
    Contact 4 8 ⟨-10000,10000,0⟩ ∧
    Contact 5 19 ⟨-5774,-5774,11547⟩ ∧
    Contact 7 8 ⟨0,-10000,10000⟩ ∧
    Contact 7 20 ⟨-5774,11547,-5774⟩ ∧
    Contact 9 10 ⟨0,-10000,10000⟩ ∧
    Contact 9 12 ⟨-10000,0,10000⟩ ∧
    Contact 9 19 ⟨11547,-5774,-5774⟩ ∧
    Contact 10 12 ⟨-10000,10000,0⟩ ∧
    Contact 10 13 ⟨-10000,0,10000⟩ ∧
    Contact 10 20 ⟨11547,-5774,-5774⟩ ∧
    Contact 12 13 ⟨0,-10000,10000⟩ ∧
    Contact 12 14 ⟨-10000,0,10000⟩ ∧
    Contact 13 14 ⟨-10000,10000,0⟩ ∧
    Contact 16 19 ⟨-10000,10000,0⟩ ∧
    Contact 16 20 ⟨-10000,0,10000⟩ ∧
    Contact 19 20 ⟨0,-10000,10000⟩ := by
  obtain ⟨a,b⟩ := limits
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    constructor
    · simp only [edge,ref,L]
      linarith only [sqrt3_mul_self]
    · simp only [Small,edge,ref,L]
      repeat' apply And.intro
      all_goals linarith only [a,b]

def Rules (d : ℕ → Pt) (D : ℝ) : Prop :=
  (d 0).x = 0 ∧
  (d 0).y = 0 ∧
  (d 0).z = 0 ∧
  (d 4).x = 0 ∧
  (d 4).y = 0 ∧
  (d 4).z = 0 ∧
  (d 14).x = 0 ∧
  (d 14).y = 0 ∧
  (d 14).z = 0 ∧
  (d 1).x + (d 1).y + (d 1).z = 0 ∧
  (d 2).x + (d 2).y + (d 2).z = 0 ∧
  (d 3).x + (d 3).y + (d 3).z = 0 ∧
  (d 5).x + (d 5).y + (d 5).z = 0 ∧
  (d 7).x + (d 7).y + (d 7).z = 0 ∧
  (d 8).x + (d 8).y + (d 8).z = 0 ∧
  (d 9).x + (d 9).y + (d 9).z = 0 ∧
  (d 10).x + (d 10).y + (d 10).z = 0 ∧
  (d 12).x + (d 12).y + (d 12).z = 0 ∧
  (d 13).x + (d 13).y + (d 13).z = 0 ∧
  (d 16).x + (d 16).y + (d 16).z = 0 ∧
  (d 19).x + (d 19).y + (d 19).z = 0 ∧
  (d 20).x + (d 20).y + (d 20).z = 0 ∧
  0 ≤ (d 1).x ∧
  0 ≤ (d 2).x ∧
  0 ≤ (d 3).x ∧
  0 ≤ (d 5).y ∧
  0 ≤ (d 8).z ∧
  0 ≤ (d 9).y ∧
  0 ≤ (d 12).y ∧
  0 ≤ (d 13).z ∧
  0 < 1000*D + (-10000)*((d 0).y-(d 1).y) + (10000)*((d 0).z-(d 1).z) ∧
  0 < 1000*D + (-10000)*((d 0).x-(d 5).x) + (10000)*((d 0).z-(d 5).z) ∧
  0 < 1000*D + (-10000)*((d 1).x-(d 5).x) + (10000)*((d 1).y-(d 5).y) ∧
  0 < 1000*D + (-5774)*((d 1).x-(d 16).x) + (-5774)*((d 1).y-(d 16).y) + (11547)*((d 1).z-(d 16).z) ∧
  0 < 1000*D + (-10000)*((d 2).y-(d 3).y) + (10000)*((d 2).z-(d 3).z) ∧
  0 < 1000*D + (-10000)*((d 2).x-(d 7).x) + (10000)*((d 2).z-(d 7).z) ∧
  0 < 1000*D + (-5774)*((d 2).x-(d 16).x) + (11547)*((d 2).y-(d 16).y) + (-5774)*((d 2).z-(d 16).z) ∧
  0 < 1000*D + (-10000)*((d 3).y-(d 4).y) + (10000)*((d 3).z-(d 4).z) ∧
  0 < 1000*D + (-10000)*((d 3).x-(d 7).x) + (10000)*((d 3).y-(d 7).y) ∧
  0 < 1000*D + (-10000)*((d 3).x-(d 8).x) + (10000)*((d 3).z-(d 8).z) ∧
  0 < 1000*D + (-10000)*((d 4).x-(d 8).x) + (10000)*((d 4).y-(d 8).y) ∧
  0 < 1000*D + (-5774)*((d 5).x-(d 19).x) + (-5774)*((d 5).y-(d 19).y) + (11547)*((d 5).z-(d 19).z) ∧
  0 < 1000*D + (-10000)*((d 7).y-(d 8).y) + (10000)*((d 7).z-(d 8).z) ∧
  0 < 1000*D + (-5774)*((d 7).x-(d 20).x) + (11547)*((d 7).y-(d 20).y) + (-5774)*((d 7).z-(d 20).z) ∧
  0 < 1000*D + (-10000)*((d 9).y-(d 10).y) + (10000)*((d 9).z-(d 10).z) ∧
  0 < 1000*D + (-10000)*((d 9).x-(d 12).x) + (10000)*((d 9).z-(d 12).z) ∧
  0 < 1000*D + (11547)*((d 9).x-(d 19).x) + (-5774)*((d 9).y-(d 19).y) + (-5774)*((d 9).z-(d 19).z) ∧
  0 < 1000*D + (-10000)*((d 10).x-(d 12).x) + (10000)*((d 10).y-(d 12).y) ∧
  0 < 1000*D + (-10000)*((d 10).x-(d 13).x) + (10000)*((d 10).z-(d 13).z) ∧
  0 < 1000*D + (11547)*((d 10).x-(d 20).x) + (-5774)*((d 10).y-(d 20).y) + (-5774)*((d 10).z-(d 20).z) ∧
  0 < 1000*D + (-10000)*((d 12).y-(d 13).y) + (10000)*((d 12).z-(d 13).z) ∧
  0 < 1000*D + (-10000)*((d 12).x-(d 14).x) + (10000)*((d 12).z-(d 14).z) ∧
  0 < 1000*D + (-10000)*((d 13).x-(d 14).x) + (10000)*((d 13).y-(d 14).y) ∧
  0 < 1000*D + (-10000)*((d 16).x-(d 19).x) + (10000)*((d 16).y-(d 19).y) ∧
  0 < 1000*D + (-10000)*((d 16).x-(d 20).x) + (10000)*((d 16).z-(d 20).z) ∧
  0 < 1000*D + (-10000)*((d 19).y-(d 20).y) + (10000)*((d 19).z-(d 20).z)

set_option maxHeartbeats 2200000 in
lemma derive (m : Packing 1669055) {D : ℝ} (hd : 0 ≤ D) (hs : D ≤ 1700)
    (bound : ∀ i, live 1669055 i = true → Small (errorAt m i) D) :
    Rules (errorAt m) D := by
  have fix0 : (errorAt m 0).x = 0 ∧ (errorAt m 0).y = 0 ∧ (errorAt m 0).z = 0 := by
    obtain ⟨a,b,c,d,e,f⟩ := m.init 0 (by decide)
    norm_num [start,errorAt,ref,product_L] at a b c d e f ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
  have fix4 : (errorAt m 4).x = 0 ∧ (errorAt m 4).y = 0 ∧ (errorAt m 4).z = 0 := by
    obtain ⟨a,b,c,d,e,f⟩ := m.init 4 (by decide)
    norm_num [start,errorAt,ref,product_L] at a b c d e f ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
  have fix14 : (errorAt m 14).x = 0 ∧ (errorAt m 14).y = 0 ∧ (errorAt m 14).z = 0 := by
    obtain ⟨a,b,c,d,e,f⟩ := m.init 14 (by decide)
    norm_num [start,errorAt,ref,product_L] at a b c d e f ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
  have w1 : 0 ≤ (errorAt m 1).x := by
    simpa [errorAt,ref] using (m.valid 1 (by decide)).1
  have w2 : 0 ≤ (errorAt m 2).x := by
    simpa [errorAt,ref] using (m.valid 2 (by decide)).1
  have w3 : 0 ≤ (errorAt m 3).x := by
    simpa [errorAt,ref] using (m.valid 3 (by decide)).1
  have w5 : 0 ≤ (errorAt m 5).y := by
    simpa [errorAt,ref] using (m.valid 5 (by decide)).2.1
  have w8 : 0 ≤ (errorAt m 8).z := by
    simpa [errorAt,ref] using (m.valid 8 (by decide)).2.2.1
  have w9 : 0 ≤ (errorAt m 9).y := by
    simpa [errorAt,ref] using (m.valid 9 (by decide)).2.1
  have w12 : 0 ≤ (errorAt m 12).y := by
    simpa [errorAt,ref] using (m.valid 12 (by decide)).2.1
  have w13 : 0 ≤ (errorAt m 13).z := by
    simpa [errorAt,ref] using (m.valid 13 (by decide)).2.2.1
  obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25⟩ := contacts
  refine ⟨fix0.1, fix0.2.1, fix0.2.2,
    fix4.1, fix4.2.1, fix4.2.2,
    fix14.1, fix14.2.1, fix14.2.2,
    sum_error m 1 (by decide), sum_error m 2 (by decide), sum_error m 3 (by decide),
    sum_error m 5 (by decide), sum_error m 7 (by decide), sum_error m 8 (by decide),
    sum_error m 9 (by decide), sum_error m 10 (by decide), sum_error m 12 (by decide),
    sum_error m 13 (by decide), sum_error m 16 (by decide), sum_error m 19 (by decide),
    sum_error m 20 (by decide), w1, w2,
    w3, w5, w8,
    w9, w12, w13,
    ?_, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_⟩
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 0 1 ⟨0,-10000,10000⟩ (by decide) (by decide) (by decide) c0
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 0 5 ⟨-10000,0,10000⟩ (by decide) (by decide) (by decide) c1
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 1 5 ⟨-10000,10000,0⟩ (by decide) (by decide) (by decide) c2
  · exact relation m hd hs bound 1 16 ⟨-5774,-5774,11547⟩ (by decide) (by decide) (by decide) c3
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 2 3 ⟨0,-10000,10000⟩ (by decide) (by decide) (by decide) c4
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 2 7 ⟨-10000,0,10000⟩ (by decide) (by decide) (by decide) c5
  · exact relation m hd hs bound 2 16 ⟨-5774,11547,-5774⟩ (by decide) (by decide) (by decide) c6
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 3 4 ⟨0,-10000,10000⟩ (by decide) (by decide) (by decide) c7
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 3 7 ⟨-10000,10000,0⟩ (by decide) (by decide) (by decide) c8
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 3 8 ⟨-10000,0,10000⟩ (by decide) (by decide) (by decide) c9
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 4 8 ⟨-10000,10000,0⟩ (by decide) (by decide) (by decide) c10
  · exact relation m hd hs bound 5 19 ⟨-5774,-5774,11547⟩ (by decide) (by decide) (by decide) c11
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 7 8 ⟨0,-10000,10000⟩ (by decide) (by decide) (by decide) c12
  · exact relation m hd hs bound 7 20 ⟨-5774,11547,-5774⟩ (by decide) (by decide) (by decide) c13
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 9 10 ⟨0,-10000,10000⟩ (by decide) (by decide) (by decide) c14
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 9 12 ⟨-10000,0,10000⟩ (by decide) (by decide) (by decide) c15
  · exact relation m hd hs bound 9 19 ⟨11547,-5774,-5774⟩ (by decide) (by decide) (by decide) c16
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 10 12 ⟨-10000,10000,0⟩ (by decide) (by decide) (by decide) c17
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 10 13 ⟨-10000,0,10000⟩ (by decide) (by decide) (by decide) c18
  · exact relation m hd hs bound 10 20 ⟨11547,-5774,-5774⟩ (by decide) (by decide) (by decide) c19
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 12 13 ⟨0,-10000,10000⟩ (by decide) (by decide) (by decide) c20
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 12 14 ⟨-10000,0,10000⟩ (by decide) (by decide) (by decide) c21
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 13 14 ⟨-10000,10000,0⟩ (by decide) (by decide) (by decide) c22
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 16 19 ⟨-10000,10000,0⟩ (by decide) (by decide) (by decide) c23
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 16 20 ⟨-10000,0,10000⟩ (by decide) (by decide) (by decide) c24
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 19 20 ⟨0,-10000,10000⟩ (by decide) (by decide) (by decide) c25

theorem contracted (d : ℕ → Pt) (D : ℝ) (hd : 0 ≤ D) (h : Rules d D) :
    ∀ i, live 1669055 i = true → Smaller (d i) D := by
  intro i hi
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55⟩ := h
  rcases indices hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    unfold Smaller
    repeat' apply And.intro
  all_goals linarith

theorem local_end (m : Packing 1669055)
    (h0 : Inside (zone 0) (m.p 0))
    (h1 : Inside (zone 1) (m.p 1))
    (h2 : Inside (zone 2) (m.p 2))
    (h3 : Inside (zone 3) (m.p 3))
    (h4 : Inside (zone 4) (m.p 4))
    (h5 : Inside (zone 5) (m.p 5))
    (h7 : Inside (zone 7) (m.p 7))
    (h8 : Inside (zone 8) (m.p 8))
    (h9 : Inside (zone 9) (m.p 9))
    (h10 : Inside (zone 10) (m.p 10))
    (h12 : Inside (zone 12) (m.p 12))
    (h13 : Inside (zone 13) (m.p 13))
    (h14 : Inside (zone 14) (m.p 14))
    (h16 : Inside (zone 16) (m.p 16))
    (h19 : Inside (zone 19) (m.p 19))
    (h20 : Inside (zone 20) (m.p 20)) : False := by
  apply no_contraction 1669055 (by decide) (errorAt m)
  · intro i hi
    apply error_bound m i hi
    rcases indices hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · intro D hd hs bound
    exact contracted (errorAt m) D hd (derive m hd hs bound)

end Core1

namespace Core6

noncomputable def ref (i : ℕ) : Pt := match i with
  | 0 => ⟨0,0,L⟩
  | 1 => ⟨0,1,L-1⟩
  | 2 => ⟨0,2,L-2⟩
  | 3 => ⟨0,L-1,1⟩
  | 4 => ⟨0,L,0⟩
  | 5 => ⟨1,0,L-1⟩
  | 8 => ⟨1,L-1,0⟩
  | 9 => ⟨L-2,0,2⟩
  | 10 => ⟨L-2,1,1⟩
  | 11 => ⟨L-2,2,0⟩
  | 12 => ⟨L-1,0,1⟩
  | 13 => ⟨L-1,1,0⟩
  | 14 => ⟨L,0,0⟩
  | 17 => ⟨√3/3,2+√3/3,1+√3/3⟩
  | 19 => ⟨1+√3/3,√3/3,2+√3/3⟩
  | 20 => ⟨1+√3/3,1+√3/3,1+√3/3⟩
  | _ => ⟨1+√3/3,2+√3/3,√3/3⟩

def zone (i : ℕ) : Box := match i with
  | 0 => ⟨0,0,325981,1699,1699,327680⟩
  | 1 => ⟨0,67548,256734,1699,70946,260132⟩
  | 2 => ⟨0,136795,187487,1699,140193,190885⟩
  | 3 => ⟨0,256734,67548,1699,260132,70946⟩
  | 4 => ⟨0,325981,0,1699,327680,1699⟩
  | 5 => ⟨67548,0,256734,70946,1699,260132⟩
  | 8 => ⟨67548,256734,0,70946,260132,1699⟩
  | 9 => ⟨187487,0,136795,190885,1699,140193⟩
  | 10 => ⟨187487,67548,67548,190885,70946,70946⟩
  | 11 => ⟨187487,136795,0,190885,140193,1699⟩
  | 12 => ⟨256734,0,67548,260132,1699,70946⟩
  | 13 => ⟨256734,67548,0,260132,70946,1699⟩
  | 14 => ⟨325981,0,0,327680,1699,1699⟩
  | 17 => ⟨38281,176775,107528,41679,180173,110926⟩
  | 19 => ⟨107528,38281,176775,110926,41679,180173⟩
  | 20 => ⟨107528,107528,107528,110926,110926,110926⟩
  | _ => ⟨107528,176775,38281,110926,180173,41679⟩

noncomputable def errorAt (m : Packing 3833663) (i : ℕ) : Pt :=
  ⟨(m.p i).x-rho*(ref i).x,(m.p i).y-rho*(ref i).y,(m.p i).z-rho*(ref i).z⟩

lemma indices {i : ℕ} (h : live 3833663 i = true) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 17 ∨ i = 19 ∨ i = 20 ∨ i = 21 := by
  have sm : i < 25 := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have ok : ∀ j : Fin 25, live 3833663 j.val = true →
      j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 8 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 11 ∨ j.val = 12 ∨ j.val = 13 ∨ j.val = 14 ∨ j.val = 17 ∨ j.val = 19 ∨ j.val = 20 ∨ j.val = 21 := by decide
  exact ok ⟨i,sm⟩ h

lemma sum_error (m : Packing 3833663) (i : ℕ) (h : live 3833663 i = true) :
    (errorAt m i).x + (errorAt m i).y + (errorAt m i).z = 0 := by
  have sm : (ref i).x + (ref i).y + (ref i).z = L := by
    rcases indices h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [ref,L]; ring
  dsimp only [errorAt]
  linear_combination (m.valid i h).2.2.2 - rho*sm - product_L

lemma error_bound (m : Packing 3833663) (i : ℕ) (h : live 3833663 i = true)
    (b : Inside (zone i) (m.p i)) : Small (errorAt m i) 1700 := by
  obtain ⟨lx,ly,lz,ux,uy,uz⟩ := b
  have est : (↑(zone i).u - 1700) * L ≤ 327680 * (ref i).x ∧
      327680 * (ref i).x ≤ (↑(zone i).x + 1700) * L ∧
      (↑(zone i).v - 1700) * L ≤ 327680 * (ref i).y ∧
      327680 * (ref i).y ≤ (↑(zone i).y + 1700) * L ∧
      (↑(zone i).w - 1700) * L ≤ 327680 * (ref i).z ∧
      327680 * (ref i).z ≤ (↑(zone i).z + 1700) * L := by
    obtain ⟨a,b⟩ := limits
    rcases indices h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      norm_num [zone,ref,L]
      repeat' apply And.intro
    all_goals linarith only [a,b]
  obtain ⟨a,b,c,d,e,f⟩ := est
  obtain ⟨ix,jx⟩ := one_axis lx ux a b
  obtain ⟨iy,jy⟩ := one_axis ly uy c d
  exact ⟨ix,jx,iy,jy,one_axis lz uz e f⟩

noncomputable def edge (i j : ℕ) : Pt :=
  ⟨(ref i).x-(ref j).x,(ref i).y-(ref j).y,(ref i).z-(ref j).z⟩

def Contact (i j : ℕ) (r : Pt) : Prop :=
  (edge i j).x^2 + (edge i j).y^2 + (edge i j).z^2 = 2 ∧
  Small ⟨10000*(edge i j).x-r.x,10000*(edge i j).y-r.y,10000*(edge i j).z-r.z⟩ 1

lemma relation (m : Packing 3833663) {D : ℝ} (hd : 0 ≤ D) (hs : D ≤ 1700)
    (bound : ∀ i, live 3833663 i = true → Small (errorAt m i) D)
    (i j : ℕ) (r : Pt) (hi : live 3833663 i = true) (hj : live 3833663 j = true)
    (ne : i ≠ j) (c : Contact i j r) :
    0 < 1000*D+r.x*((errorAt m i).x-(errorAt m j).x)+
      r.y*((errorAt m i).y-(errorAt m j).y)+r.z*((errorAt m i).z-(errorAt m j).z) := by
  apply strain hd hs (bound i hi) (bound j hj) ((sum_error m i hi).trans (sum_error m j hj).symm)
    c.1 _ c.2 (m.apart i j hi hj ne)
  dsimp only [edge,errorAt]
  constructor
  · ring
  constructor <;> ring

lemma contacts :
    Contact 0 1 ⟨0,-10000,10000⟩ ∧
    Contact 0 5 ⟨-10000,0,10000⟩ ∧
    Contact 1 2 ⟨0,-10000,10000⟩ ∧
    Contact 1 5 ⟨-10000,10000,0⟩ ∧
    Contact 2 17 ⟨-5774,-5774,11547⟩ ∧
    Contact 3 4 ⟨0,-10000,10000⟩ ∧
    Contact 3 8 ⟨-10000,0,10000⟩ ∧
    Contact 3 17 ⟨-5774,11547,-5774⟩ ∧
    Contact 4 8 ⟨-10000,10000,0⟩ ∧
    Contact 5 19 ⟨-5774,-5774,11547⟩ ∧
    Contact 8 21 ⟨-5774,11547,-5774⟩ ∧
    Contact 9 10 ⟨0,-10000,10000⟩ ∧
    Contact 9 12 ⟨-10000,0,10000⟩ ∧
    Contact 9 19 ⟨11547,-5774,-5774⟩ ∧
    Contact 10 11 ⟨0,-10000,10000⟩ ∧
    Contact 10 12 ⟨-10000,10000,0⟩ ∧
    Contact 10 13 ⟨-10000,0,10000⟩ ∧
    Contact 10 20 ⟨11547,-5774,-5774⟩ ∧
    Contact 11 13 ⟨-10000,10000,0⟩ ∧
    Contact 11 21 ⟨11547,-5774,-5774⟩ ∧
    Contact 12 13 ⟨0,-10000,10000⟩ ∧
    Contact 12 14 ⟨-10000,0,10000⟩ ∧
    Contact 13 14 ⟨-10000,10000,0⟩ ∧
    Contact 17 20 ⟨-10000,10000,0⟩ ∧
    Contact 17 21 ⟨-10000,0,10000⟩ ∧
    Contact 19 20 ⟨0,-10000,10000⟩ ∧
    Contact 20 21 ⟨0,-10000,10000⟩ := by
  obtain ⟨a,b⟩ := limits
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    constructor
    · simp only [edge,ref,L]
      linarith only [sqrt3_mul_self]
    · simp only [Small,edge,ref,L]
      repeat' apply And.intro
      all_goals linarith only [a,b]

def Rules (d : ℕ → Pt) (D : ℝ) : Prop :=
  (d 0).x = 0 ∧
  (d 0).y = 0 ∧
  (d 0).z = 0 ∧
  (d 4).x = 0 ∧
  (d 4).y = 0 ∧
  (d 4).z = 0 ∧
  (d 14).x = 0 ∧
  (d 14).y = 0 ∧
  (d 14).z = 0 ∧
  (d 1).x + (d 1).y + (d 1).z = 0 ∧
  (d 2).x + (d 2).y + (d 2).z = 0 ∧
  (d 3).x + (d 3).y + (d 3).z = 0 ∧
  (d 5).x + (d 5).y + (d 5).z = 0 ∧
  (d 8).x + (d 8).y + (d 8).z = 0 ∧
  (d 9).x + (d 9).y + (d 9).z = 0 ∧
  (d 10).x + (d 10).y + (d 10).z = 0 ∧
  (d 11).x + (d 11).y + (d 11).z = 0 ∧
  (d 12).x + (d 12).y + (d 12).z = 0 ∧
  (d 13).x + (d 13).y + (d 13).z = 0 ∧
  (d 17).x + (d 17).y + (d 17).z = 0 ∧
  (d 19).x + (d 19).y + (d 19).z = 0 ∧
  (d 20).x + (d 20).y + (d 20).z = 0 ∧
  (d 21).x + (d 21).y + (d 21).z = 0 ∧
  0 ≤ (d 1).x ∧
  0 ≤ (d 2).x ∧
  0 ≤ (d 3).x ∧
  0 ≤ (d 5).y ∧
  0 ≤ (d 8).z ∧
  0 ≤ (d 9).y ∧
  0 ≤ (d 11).z ∧
  0 ≤ (d 12).y ∧
  0 ≤ (d 13).z ∧
  0 < 1000*D + (-10000)*((d 0).y-(d 1).y) + (10000)*((d 0).z-(d 1).z) ∧
  0 < 1000*D + (-10000)*((d 0).x-(d 5).x) + (10000)*((d 0).z-(d 5).z) ∧
  0 < 1000*D + (-10000)*((d 1).y-(d 2).y) + (10000)*((d 1).z-(d 2).z) ∧
  0 < 1000*D + (-10000)*((d 1).x-(d 5).x) + (10000)*((d 1).y-(d 5).y) ∧
  0 < 1000*D + (-5774)*((d 2).x-(d 17).x) + (-5774)*((d 2).y-(d 17).y) + (11547)*((d 2).z-(d 17).z) ∧
  0 < 1000*D + (-10000)*((d 3).y-(d 4).y) + (10000)*((d 3).z-(d 4).z) ∧
  0 < 1000*D + (-10000)*((d 3).x-(d 8).x) + (10000)*((d 3).z-(d 8).z) ∧
  0 < 1000*D + (-5774)*((d 3).x-(d 17).x) + (11547)*((d 3).y-(d 17).y) + (-5774)*((d 3).z-(d 17).z) ∧
  0 < 1000*D + (-10000)*((d 4).x-(d 8).x) + (10000)*((d 4).y-(d 8).y) ∧
  0 < 1000*D + (-5774)*((d 5).x-(d 19).x) + (-5774)*((d 5).y-(d 19).y) + (11547)*((d 5).z-(d 19).z) ∧
  0 < 1000*D + (-5774)*((d 8).x-(d 21).x) + (11547)*((d 8).y-(d 21).y) + (-5774)*((d 8).z-(d 21).z) ∧
  0 < 1000*D + (-10000)*((d 9).y-(d 10).y) + (10000)*((d 9).z-(d 10).z) ∧
  0 < 1000*D + (-10000)*((d 9).x-(d 12).x) + (10000)*((d 9).z-(d 12).z) ∧
  0 < 1000*D + (11547)*((d 9).x-(d 19).x) + (-5774)*((d 9).y-(d 19).y) + (-5774)*((d 9).z-(d 19).z) ∧
  0 < 1000*D + (-10000)*((d 10).y-(d 11).y) + (10000)*((d 10).z-(d 11).z) ∧
  0 < 1000*D + (-10000)*((d 10).x-(d 12).x) + (10000)*((d 10).y-(d 12).y) ∧
  0 < 1000*D + (-10000)*((d 10).x-(d 13).x) + (10000)*((d 10).z-(d 13).z) ∧
  0 < 1000*D + (11547)*((d 10).x-(d 20).x) + (-5774)*((d 10).y-(d 20).y) + (-5774)*((d 10).z-(d 20).z) ∧
  0 < 1000*D + (-10000)*((d 11).x-(d 13).x) + (10000)*((d 11).y-(d 13).y) ∧
  0 < 1000*D + (11547)*((d 11).x-(d 21).x) + (-5774)*((d 11).y-(d 21).y) + (-5774)*((d 11).z-(d 21).z) ∧
  0 < 1000*D + (-10000)*((d 12).y-(d 13).y) + (10000)*((d 12).z-(d 13).z) ∧
  0 < 1000*D + (-10000)*((d 12).x-(d 14).x) + (10000)*((d 12).z-(d 14).z) ∧
  0 < 1000*D + (-10000)*((d 13).x-(d 14).x) + (10000)*((d 13).y-(d 14).y) ∧
  0 < 1000*D + (-10000)*((d 17).x-(d 20).x) + (10000)*((d 17).y-(d 20).y) ∧
  0 < 1000*D + (-10000)*((d 17).x-(d 21).x) + (10000)*((d 17).z-(d 21).z) ∧
  0 < 1000*D + (-10000)*((d 19).y-(d 20).y) + (10000)*((d 19).z-(d 20).z) ∧
  0 < 1000*D + (-10000)*((d 20).y-(d 21).y) + (10000)*((d 20).z-(d 21).z)

set_option maxHeartbeats 2200000 in
lemma derive (m : Packing 3833663) {D : ℝ} (hd : 0 ≤ D) (hs : D ≤ 1700)
    (bound : ∀ i, live 3833663 i = true → Small (errorAt m i) D) :
    Rules (errorAt m) D := by
  have fix0 : (errorAt m 0).x = 0 ∧ (errorAt m 0).y = 0 ∧ (errorAt m 0).z = 0 := by
    obtain ⟨a,b,c,d,e,f⟩ := m.init 0 (by decide)
    norm_num [start,errorAt,ref,product_L] at a b c d e f ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
  have fix4 : (errorAt m 4).x = 0 ∧ (errorAt m 4).y = 0 ∧ (errorAt m 4).z = 0 := by
    obtain ⟨a,b,c,d,e,f⟩ := m.init 4 (by decide)
    norm_num [start,errorAt,ref,product_L] at a b c d e f ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
  have fix14 : (errorAt m 14).x = 0 ∧ (errorAt m 14).y = 0 ∧ (errorAt m 14).z = 0 := by
    obtain ⟨a,b,c,d,e,f⟩ := m.init 14 (by decide)
    norm_num [start,errorAt,ref,product_L] at a b c d e f ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
  have w1 : 0 ≤ (errorAt m 1).x := by
    simpa [errorAt,ref] using (m.valid 1 (by decide)).1
  have w2 : 0 ≤ (errorAt m 2).x := by
    simpa [errorAt,ref] using (m.valid 2 (by decide)).1
  have w3 : 0 ≤ (errorAt m 3).x := by
    simpa [errorAt,ref] using (m.valid 3 (by decide)).1
  have w5 : 0 ≤ (errorAt m 5).y := by
    simpa [errorAt,ref] using (m.valid 5 (by decide)).2.1
  have w8 : 0 ≤ (errorAt m 8).z := by
    simpa [errorAt,ref] using (m.valid 8 (by decide)).2.2.1
  have w9 : 0 ≤ (errorAt m 9).y := by
    simpa [errorAt,ref] using (m.valid 9 (by decide)).2.1
  have w11 : 0 ≤ (errorAt m 11).z := by
    simpa [errorAt,ref] using (m.valid 11 (by decide)).2.2.1
  have w12 : 0 ≤ (errorAt m 12).y := by
    simpa [errorAt,ref] using (m.valid 12 (by decide)).2.1
  have w13 : 0 ≤ (errorAt m 13).z := by
    simpa [errorAt,ref] using (m.valid 13 (by decide)).2.2.1
  obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26⟩ := contacts
  refine ⟨fix0.1, fix0.2.1, fix0.2.2,
    fix4.1, fix4.2.1, fix4.2.2,
    fix14.1, fix14.2.1, fix14.2.2,
    sum_error m 1 (by decide), sum_error m 2 (by decide), sum_error m 3 (by decide),
    sum_error m 5 (by decide), sum_error m 8 (by decide), sum_error m 9 (by decide),
    sum_error m 10 (by decide), sum_error m 11 (by decide), sum_error m 12 (by decide),
    sum_error m 13 (by decide), sum_error m 17 (by decide), sum_error m 19 (by decide),
    sum_error m 20 (by decide), sum_error m 21 (by decide), w1,
    w2, w3, w5,
    w8, w9, w11,
    w12, w13, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_⟩
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 0 1 ⟨0,-10000,10000⟩ (by decide) (by decide) (by decide) c0
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 0 5 ⟨-10000,0,10000⟩ (by decide) (by decide) (by decide) c1
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 1 2 ⟨0,-10000,10000⟩ (by decide) (by decide) (by decide) c2
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 1 5 ⟨-10000,10000,0⟩ (by decide) (by decide) (by decide) c3
  · exact relation m hd hs bound 2 17 ⟨-5774,-5774,11547⟩ (by decide) (by decide) (by decide) c4
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 3 4 ⟨0,-10000,10000⟩ (by decide) (by decide) (by decide) c5
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 3 8 ⟨-10000,0,10000⟩ (by decide) (by decide) (by decide) c6
  · exact relation m hd hs bound 3 17 ⟨-5774,11547,-5774⟩ (by decide) (by decide) (by decide) c7
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 4 8 ⟨-10000,10000,0⟩ (by decide) (by decide) (by decide) c8
  · exact relation m hd hs bound 5 19 ⟨-5774,-5774,11547⟩ (by decide) (by decide) (by decide) c9
  · exact relation m hd hs bound 8 21 ⟨-5774,11547,-5774⟩ (by decide) (by decide) (by decide) c10
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 9 10 ⟨0,-10000,10000⟩ (by decide) (by decide) (by decide) c11
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 9 12 ⟨-10000,0,10000⟩ (by decide) (by decide) (by decide) c12
  · exact relation m hd hs bound 9 19 ⟨11547,-5774,-5774⟩ (by decide) (by decide) (by decide) c13
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 10 11 ⟨0,-10000,10000⟩ (by decide) (by decide) (by decide) c14
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 10 12 ⟨-10000,10000,0⟩ (by decide) (by decide) (by decide) c15
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 10 13 ⟨-10000,0,10000⟩ (by decide) (by decide) (by decide) c16
  · exact relation m hd hs bound 10 20 ⟨11547,-5774,-5774⟩ (by decide) (by decide) (by decide) c17
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 11 13 ⟨-10000,10000,0⟩ (by decide) (by decide) (by decide) c18
  · exact relation m hd hs bound 11 21 ⟨11547,-5774,-5774⟩ (by decide) (by decide) (by decide) c19
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 12 13 ⟨0,-10000,10000⟩ (by decide) (by decide) (by decide) c20
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 12 14 ⟨-10000,0,10000⟩ (by decide) (by decide) (by decide) c21
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 13 14 ⟨-10000,10000,0⟩ (by decide) (by decide) (by decide) c22
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 17 20 ⟨-10000,10000,0⟩ (by decide) (by decide) (by decide) c23
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 17 21 ⟨-10000,0,10000⟩ (by decide) (by decide) (by decide) c24
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 19 20 ⟨0,-10000,10000⟩ (by decide) (by decide) (by decide) c25
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 20 21 ⟨0,-10000,10000⟩ (by decide) (by decide) (by decide) c26

theorem contracted (d : ℕ → Pt) (D : ℝ) (hd : 0 ≤ D) (h : Rules d D) :
    ∀ i, live 3833663 i = true → Smaller (d i) D := by
  intro i hi
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55,h56,h57,h58⟩ := h
  rcases indices hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    unfold Smaller
    repeat' apply And.intro
  all_goals linarith

theorem local_end (m : Packing 3833663)
    (h0 : Inside (zone 0) (m.p 0))
    (h1 : Inside (zone 1) (m.p 1))
    (h2 : Inside (zone 2) (m.p 2))
    (h3 : Inside (zone 3) (m.p 3))
    (h4 : Inside (zone 4) (m.p 4))
    (h5 : Inside (zone 5) (m.p 5))
    (h8 : Inside (zone 8) (m.p 8))
    (h9 : Inside (zone 9) (m.p 9))
    (h10 : Inside (zone 10) (m.p 10))
    (h11 : Inside (zone 11) (m.p 11))
    (h12 : Inside (zone 12) (m.p 12))
    (h13 : Inside (zone 13) (m.p 13))
    (h14 : Inside (zone 14) (m.p 14))
    (h17 : Inside (zone 17) (m.p 17))
    (h19 : Inside (zone 19) (m.p 19))
    (h20 : Inside (zone 20) (m.p 20))
    (h21 : Inside (zone 21) (m.p 21)) : False := by
  apply no_contraction 3833663 (by decide) (errorAt m)
  · intro i hi
    apply error_bound m i hi
    rcases indices hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · intro D hd hs bound
    exact contracted (errorAt m) D hd (derive m hd hs bound)

end Core6

namespace Core12

noncomputable def ref (i : ℕ) : Pt := match i with
  | 0 => ⟨0,0,L⟩
  | 1 => ⟨0,1,L-1⟩
  | 3 => ⟨0,L-1,1⟩
  | 4 => ⟨0,L,0⟩
  | 5 => ⟨1,0,L-1⟩
  | 8 => ⟨1,L-1,0⟩
  | 9 => ⟨L-2,0,2⟩
  | 10 => ⟨L-2,1,1⟩
  | 11 => ⟨L-2,2,0⟩
  | 12 => ⟨L-1,0,1⟩
  | 13 => ⟨L-1,1,0⟩
  | 14 => ⟨L,0,0⟩
  | 16 => ⟨√3/3,1+√3/3,2+√3/3⟩
  | 17 => ⟨√3/3,2+√3/3,1+√3/3⟩
  | 19 => ⟨1+√3/3,√3/3,2+√3/3⟩
  | 20 => ⟨1+√3/3,1+√3/3,1+√3/3⟩
  | _ => ⟨1+√3/3,2+√3/3,√3/3⟩

def zone (i : ℕ) : Box := match i with
  | 0 => ⟨0,0,325981,1699,1699,327680⟩
  | 1 => ⟨0,67548,256734,1699,70946,260132⟩
  | 3 => ⟨0,256734,67548,1699,260132,70946⟩
  | 4 => ⟨0,325981,0,1699,327680,1699⟩
  | 5 => ⟨67548,0,256734,70946,1699,260132⟩
  | 8 => ⟨67548,256734,0,70946,260132,1699⟩
  | 9 => ⟨187487,0,136795,190885,1699,140193⟩
  | 10 => ⟨187487,67548,67548,190885,70946,70946⟩
  | 11 => ⟨187487,136795,0,190885,140193,1699⟩
  | 12 => ⟨256734,0,67548,260132,1699,70946⟩
  | 13 => ⟨256734,67548,0,260132,70946,1699⟩
  | 14 => ⟨325981,0,0,327680,1699,1699⟩
  | 16 => ⟨38281,107528,176775,41679,110926,180173⟩
  | 17 => ⟨38281,176775,107528,41679,180173,110926⟩
  | 19 => ⟨107528,38281,176775,110926,41679,180173⟩
  | 20 => ⟨107528,107528,107528,110926,110926,110926⟩
  | _ => ⟨107528,176775,38281,110926,180173,41679⟩

noncomputable def errorAt (m : Packing 3899195) (i : ℕ) : Pt :=
  ⟨(m.p i).x-rho*(ref i).x,(m.p i).y-rho*(ref i).y,(m.p i).z-rho*(ref i).z⟩

lemma indices {i : ℕ} (h : live 3899195 i = true) :
    i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 16 ∨ i = 17 ∨ i = 19 ∨ i = 20 ∨ i = 21 := by
  have sm : i < 25 := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have ok : ∀ j : Fin 25, live 3899195 j.val = true →
      j.val = 0 ∨ j.val = 1 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 8 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 11 ∨ j.val = 12 ∨ j.val = 13 ∨ j.val = 14 ∨ j.val = 16 ∨ j.val = 17 ∨ j.val = 19 ∨ j.val = 20 ∨ j.val = 21 := by decide
  exact ok ⟨i,sm⟩ h

lemma sum_error (m : Packing 3899195) (i : ℕ) (h : live 3899195 i = true) :
    (errorAt m i).x + (errorAt m i).y + (errorAt m i).z = 0 := by
  have sm : (ref i).x + (ref i).y + (ref i).z = L := by
    rcases indices h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [ref,L]; ring
  dsimp only [errorAt]
  linear_combination (m.valid i h).2.2.2 - rho*sm - product_L

lemma error_bound (m : Packing 3899195) (i : ℕ) (h : live 3899195 i = true)
    (b : Inside (zone i) (m.p i)) : Small (errorAt m i) 1700 := by
  obtain ⟨lx,ly,lz,ux,uy,uz⟩ := b
  have est : (↑(zone i).u - 1700) * L ≤ 327680 * (ref i).x ∧
      327680 * (ref i).x ≤ (↑(zone i).x + 1700) * L ∧
      (↑(zone i).v - 1700) * L ≤ 327680 * (ref i).y ∧
      327680 * (ref i).y ≤ (↑(zone i).y + 1700) * L ∧
      (↑(zone i).w - 1700) * L ≤ 327680 * (ref i).z ∧
      327680 * (ref i).z ≤ (↑(zone i).z + 1700) * L := by
    obtain ⟨a,b⟩ := limits
    rcases indices h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      norm_num [zone,ref,L]
      repeat' apply And.intro
    all_goals linarith only [a,b]
  obtain ⟨a,b,c,d,e,f⟩ := est
  obtain ⟨ix,jx⟩ := one_axis lx ux a b
  obtain ⟨iy,jy⟩ := one_axis ly uy c d
  exact ⟨ix,jx,iy,jy,one_axis lz uz e f⟩

noncomputable def edge (i j : ℕ) : Pt :=
  ⟨(ref i).x-(ref j).x,(ref i).y-(ref j).y,(ref i).z-(ref j).z⟩

def Contact (i j : ℕ) (r : Pt) : Prop :=
  (edge i j).x^2 + (edge i j).y^2 + (edge i j).z^2 = 2 ∧
  Small ⟨10000*(edge i j).x-r.x,10000*(edge i j).y-r.y,10000*(edge i j).z-r.z⟩ 1

lemma relation (m : Packing 3899195) {D : ℝ} (hd : 0 ≤ D) (hs : D ≤ 1700)
    (bound : ∀ i, live 3899195 i = true → Small (errorAt m i) D)
    (i j : ℕ) (r : Pt) (hi : live 3899195 i = true) (hj : live 3899195 j = true)
    (ne : i ≠ j) (c : Contact i j r) :
    0 < 1000*D+r.x*((errorAt m i).x-(errorAt m j).x)+
      r.y*((errorAt m i).y-(errorAt m j).y)+r.z*((errorAt m i).z-(errorAt m j).z) := by
  apply strain hd hs (bound i hi) (bound j hj) ((sum_error m i hi).trans (sum_error m j hj).symm)
    c.1 _ c.2 (m.apart i j hi hj ne)
  dsimp only [edge,errorAt]
  constructor
  · ring
  constructor <;> ring

lemma contacts :
    Contact 0 1 ⟨0,-10000,10000⟩ ∧
    Contact 0 5 ⟨-10000,0,10000⟩ ∧
    Contact 1 5 ⟨-10000,10000,0⟩ ∧
    Contact 1 16 ⟨-5774,-5774,11547⟩ ∧
    Contact 3 4 ⟨0,-10000,10000⟩ ∧
    Contact 3 8 ⟨-10000,0,10000⟩ ∧
    Contact 3 17 ⟨-5774,11547,-5774⟩ ∧
    Contact 4 8 ⟨-10000,10000,0⟩ ∧
    Contact 5 19 ⟨-5774,-5774,11547⟩ ∧
    Contact 8 21 ⟨-5774,11547,-5774⟩ ∧
    Contact 9 10 ⟨0,-10000,10000⟩ ∧
    Contact 9 12 ⟨-10000,0,10000⟩ ∧
    Contact 9 19 ⟨11547,-5774,-5774⟩ ∧
    Contact 10 11 ⟨0,-10000,10000⟩ ∧
    Contact 10 12 ⟨-10000,10000,0⟩ ∧
    Contact 10 13 ⟨-10000,0,10000⟩ ∧
    Contact 10 20 ⟨11547,-5774,-5774⟩ ∧
    Contact 11 13 ⟨-10000,10000,0⟩ ∧
    Contact 11 21 ⟨11547,-5774,-5774⟩ ∧
    Contact 12 13 ⟨0,-10000,10000⟩ ∧
    Contact 12 14 ⟨-10000,0,10000⟩ ∧
    Contact 13 14 ⟨-10000,10000,0⟩ ∧
    Contact 16 17 ⟨0,-10000,10000⟩ ∧
    Contact 16 19 ⟨-10000,10000,0⟩ ∧
    Contact 16 20 ⟨-10000,0,10000⟩ ∧
    Contact 17 20 ⟨-10000,10000,0⟩ ∧
    Contact 17 21 ⟨-10000,0,10000⟩ ∧
    Contact 19 20 ⟨0,-10000,10000⟩ ∧
    Contact 20 21 ⟨0,-10000,10000⟩ := by
  obtain ⟨a,b⟩ := limits
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    constructor
    · simp only [edge,ref,L]
      linarith only [sqrt3_mul_self]
    · simp only [Small,edge,ref,L]
      repeat' apply And.intro
      all_goals linarith only [a,b]

def Rules (d : ℕ → Pt) (D : ℝ) : Prop :=
  (d 0).x = 0 ∧
  (d 0).y = 0 ∧
  (d 0).z = 0 ∧
  (d 4).x = 0 ∧
  (d 4).y = 0 ∧
  (d 4).z = 0 ∧
  (d 14).x = 0 ∧
  (d 14).y = 0 ∧
  (d 14).z = 0 ∧
  (d 1).x + (d 1).y + (d 1).z = 0 ∧
  (d 3).x + (d 3).y + (d 3).z = 0 ∧
  (d 5).x + (d 5).y + (d 5).z = 0 ∧
  (d 8).x + (d 8).y + (d 8).z = 0 ∧
  (d 9).x + (d 9).y + (d 9).z = 0 ∧
  (d 10).x + (d 10).y + (d 10).z = 0 ∧
  (d 11).x + (d 11).y + (d 11).z = 0 ∧
  (d 12).x + (d 12).y + (d 12).z = 0 ∧
  (d 13).x + (d 13).y + (d 13).z = 0 ∧
  (d 16).x + (d 16).y + (d 16).z = 0 ∧
  (d 17).x + (d 17).y + (d 17).z = 0 ∧
  (d 19).x + (d 19).y + (d 19).z = 0 ∧
  (d 20).x + (d 20).y + (d 20).z = 0 ∧
  (d 21).x + (d 21).y + (d 21).z = 0 ∧
  0 ≤ (d 1).x ∧
  0 ≤ (d 3).x ∧
  0 ≤ (d 5).y ∧
  0 ≤ (d 8).z ∧
  0 ≤ (d 9).y ∧
  0 ≤ (d 11).z ∧
  0 ≤ (d 12).y ∧
  0 ≤ (d 13).z ∧
  0 < 1000*D + (-10000)*((d 0).y-(d 1).y) + (10000)*((d 0).z-(d 1).z) ∧
  0 < 1000*D + (-10000)*((d 0).x-(d 5).x) + (10000)*((d 0).z-(d 5).z) ∧
  0 < 1000*D + (-10000)*((d 1).x-(d 5).x) + (10000)*((d 1).y-(d 5).y) ∧
  0 < 1000*D + (-5774)*((d 1).x-(d 16).x) + (-5774)*((d 1).y-(d 16).y) + (11547)*((d 1).z-(d 16).z) ∧
  0 < 1000*D + (-10000)*((d 3).y-(d 4).y) + (10000)*((d 3).z-(d 4).z) ∧
  0 < 1000*D + (-10000)*((d 3).x-(d 8).x) + (10000)*((d 3).z-(d 8).z) ∧
  0 < 1000*D + (-5774)*((d 3).x-(d 17).x) + (11547)*((d 3).y-(d 17).y) + (-5774)*((d 3).z-(d 17).z) ∧
  0 < 1000*D + (-10000)*((d 4).x-(d 8).x) + (10000)*((d 4).y-(d 8).y) ∧
  0 < 1000*D + (-5774)*((d 5).x-(d 19).x) + (-5774)*((d 5).y-(d 19).y) + (11547)*((d 5).z-(d 19).z) ∧
  0 < 1000*D + (-5774)*((d 8).x-(d 21).x) + (11547)*((d 8).y-(d 21).y) + (-5774)*((d 8).z-(d 21).z) ∧
  0 < 1000*D + (-10000)*((d 9).y-(d 10).y) + (10000)*((d 9).z-(d 10).z) ∧
  0 < 1000*D + (-10000)*((d 9).x-(d 12).x) + (10000)*((d 9).z-(d 12).z) ∧
  0 < 1000*D + (11547)*((d 9).x-(d 19).x) + (-5774)*((d 9).y-(d 19).y) + (-5774)*((d 9).z-(d 19).z) ∧
  0 < 1000*D + (-10000)*((d 10).y-(d 11).y) + (10000)*((d 10).z-(d 11).z) ∧
  0 < 1000*D + (-10000)*((d 10).x-(d 12).x) + (10000)*((d 10).y-(d 12).y) ∧
  0 < 1000*D + (-10000)*((d 10).x-(d 13).x) + (10000)*((d 10).z-(d 13).z) ∧
  0 < 1000*D + (11547)*((d 10).x-(d 20).x) + (-5774)*((d 10).y-(d 20).y) + (-5774)*((d 10).z-(d 20).z) ∧
  0 < 1000*D + (-10000)*((d 11).x-(d 13).x) + (10000)*((d 11).y-(d 13).y) ∧
  0 < 1000*D + (11547)*((d 11).x-(d 21).x) + (-5774)*((d 11).y-(d 21).y) + (-5774)*((d 11).z-(d 21).z) ∧
  0 < 1000*D + (-10000)*((d 12).y-(d 13).y) + (10000)*((d 12).z-(d 13).z) ∧
  0 < 1000*D + (-10000)*((d 12).x-(d 14).x) + (10000)*((d 12).z-(d 14).z) ∧
  0 < 1000*D + (-10000)*((d 13).x-(d 14).x) + (10000)*((d 13).y-(d 14).y) ∧
  0 < 1000*D + (-10000)*((d 16).y-(d 17).y) + (10000)*((d 16).z-(d 17).z) ∧
  0 < 1000*D + (-10000)*((d 16).x-(d 19).x) + (10000)*((d 16).y-(d 19).y) ∧
  0 < 1000*D + (-10000)*((d 16).x-(d 20).x) + (10000)*((d 16).z-(d 20).z) ∧
  0 < 1000*D + (-10000)*((d 17).x-(d 20).x) + (10000)*((d 17).y-(d 20).y) ∧
  0 < 1000*D + (-10000)*((d 17).x-(d 21).x) + (10000)*((d 17).z-(d 21).z) ∧
  0 < 1000*D + (-10000)*((d 19).y-(d 20).y) + (10000)*((d 19).z-(d 20).z) ∧
  0 < 1000*D + (-10000)*((d 20).y-(d 21).y) + (10000)*((d 20).z-(d 21).z)

set_option maxHeartbeats 2200000 in
lemma derive (m : Packing 3899195) {D : ℝ} (hd : 0 ≤ D) (hs : D ≤ 1700)
    (bound : ∀ i, live 3899195 i = true → Small (errorAt m i) D) :
    Rules (errorAt m) D := by
  have fix0 : (errorAt m 0).x = 0 ∧ (errorAt m 0).y = 0 ∧ (errorAt m 0).z = 0 := by
    obtain ⟨a,b,c,d,e,f⟩ := m.init 0 (by decide)
    norm_num [start,errorAt,ref,product_L] at a b c d e f ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
  have fix4 : (errorAt m 4).x = 0 ∧ (errorAt m 4).y = 0 ∧ (errorAt m 4).z = 0 := by
    obtain ⟨a,b,c,d,e,f⟩ := m.init 4 (by decide)
    norm_num [start,errorAt,ref,product_L] at a b c d e f ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
  have fix14 : (errorAt m 14).x = 0 ∧ (errorAt m 14).y = 0 ∧ (errorAt m 14).z = 0 := by
    obtain ⟨a,b,c,d,e,f⟩ := m.init 14 (by decide)
    norm_num [start,errorAt,ref,product_L] at a b c d e f ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
  have w1 : 0 ≤ (errorAt m 1).x := by
    simpa [errorAt,ref] using (m.valid 1 (by decide)).1
  have w3 : 0 ≤ (errorAt m 3).x := by
    simpa [errorAt,ref] using (m.valid 3 (by decide)).1
  have w5 : 0 ≤ (errorAt m 5).y := by
    simpa [errorAt,ref] using (m.valid 5 (by decide)).2.1
  have w8 : 0 ≤ (errorAt m 8).z := by
    simpa [errorAt,ref] using (m.valid 8 (by decide)).2.2.1
  have w9 : 0 ≤ (errorAt m 9).y := by
    simpa [errorAt,ref] using (m.valid 9 (by decide)).2.1
  have w11 : 0 ≤ (errorAt m 11).z := by
    simpa [errorAt,ref] using (m.valid 11 (by decide)).2.2.1
  have w12 : 0 ≤ (errorAt m 12).y := by
    simpa [errorAt,ref] using (m.valid 12 (by decide)).2.1
  have w13 : 0 ≤ (errorAt m 13).z := by
    simpa [errorAt,ref] using (m.valid 13 (by decide)).2.2.1
  obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28⟩ := contacts
  refine ⟨fix0.1, fix0.2.1, fix0.2.2,
    fix4.1, fix4.2.1, fix4.2.2,
    fix14.1, fix14.2.1, fix14.2.2,
    sum_error m 1 (by decide), sum_error m 3 (by decide), sum_error m 5 (by decide),
    sum_error m 8 (by decide), sum_error m 9 (by decide), sum_error m 10 (by decide),
    sum_error m 11 (by decide), sum_error m 12 (by decide), sum_error m 13 (by decide),
    sum_error m 16 (by decide), sum_error m 17 (by decide), sum_error m 19 (by decide),
    sum_error m 20 (by decide), sum_error m 21 (by decide), w1,
    w3, w5, w8,
    w9, w11, w12,
    w13, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 0 1 ⟨0,-10000,10000⟩ (by decide) (by decide) (by decide) c0
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 0 5 ⟨-10000,0,10000⟩ (by decide) (by decide) (by decide) c1
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 1 5 ⟨-10000,10000,0⟩ (by decide) (by decide) (by decide) c2
  · exact relation m hd hs bound 1 16 ⟨-5774,-5774,11547⟩ (by decide) (by decide) (by decide) c3
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 3 4 ⟨0,-10000,10000⟩ (by decide) (by decide) (by decide) c4
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 3 8 ⟨-10000,0,10000⟩ (by decide) (by decide) (by decide) c5
  · exact relation m hd hs bound 3 17 ⟨-5774,11547,-5774⟩ (by decide) (by decide) (by decide) c6
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 4 8 ⟨-10000,10000,0⟩ (by decide) (by decide) (by decide) c7
  · exact relation m hd hs bound 5 19 ⟨-5774,-5774,11547⟩ (by decide) (by decide) (by decide) c8
  · exact relation m hd hs bound 8 21 ⟨-5774,11547,-5774⟩ (by decide) (by decide) (by decide) c9
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 9 10 ⟨0,-10000,10000⟩ (by decide) (by decide) (by decide) c10
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 9 12 ⟨-10000,0,10000⟩ (by decide) (by decide) (by decide) c11
  · exact relation m hd hs bound 9 19 ⟨11547,-5774,-5774⟩ (by decide) (by decide) (by decide) c12
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 10 11 ⟨0,-10000,10000⟩ (by decide) (by decide) (by decide) c13
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 10 12 ⟨-10000,10000,0⟩ (by decide) (by decide) (by decide) c14
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 10 13 ⟨-10000,0,10000⟩ (by decide) (by decide) (by decide) c15
  · exact relation m hd hs bound 10 20 ⟨11547,-5774,-5774⟩ (by decide) (by decide) (by decide) c16
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 11 13 ⟨-10000,10000,0⟩ (by decide) (by decide) (by decide) c17
  · exact relation m hd hs bound 11 21 ⟨11547,-5774,-5774⟩ (by decide) (by decide) (by decide) c18
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 12 13 ⟨0,-10000,10000⟩ (by decide) (by decide) (by decide) c19
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 12 14 ⟨-10000,0,10000⟩ (by decide) (by decide) (by decide) c20
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 13 14 ⟨-10000,10000,0⟩ (by decide) (by decide) (by decide) c21
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 16 17 ⟨0,-10000,10000⟩ (by decide) (by decide) (by decide) c22
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 16 19 ⟨-10000,10000,0⟩ (by decide) (by decide) (by decide) c23
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 16 20 ⟨-10000,0,10000⟩ (by decide) (by decide) (by decide) c24
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 17 20 ⟨-10000,10000,0⟩ (by decide) (by decide) (by decide) c25
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 17 21 ⟨-10000,0,10000⟩ (by decide) (by decide) (by decide) c26
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 19 20 ⟨0,-10000,10000⟩ (by decide) (by decide) (by decide) c27
  · simpa only [zero_mul,add_zero] using relation m hd hs bound 20 21 ⟨0,-10000,10000⟩ (by decide) (by decide) (by decide) c28

theorem contracted (d : ℕ → Pt) (D : ℝ) (hd : 0 ≤ D) (h : Rules d D) :
    ∀ i, live 3899195 i = true → Smaller (d i) D := by
  intro i hi
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55,h56,h57,h58,h59⟩ := h
  rcases indices hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    unfold Smaller
    repeat' apply And.intro
  all_goals linarith

theorem local_end (m : Packing 3899195)
    (h0 : Inside (zone 0) (m.p 0))
    (h1 : Inside (zone 1) (m.p 1))
    (h3 : Inside (zone 3) (m.p 3))
    (h4 : Inside (zone 4) (m.p 4))
    (h5 : Inside (zone 5) (m.p 5))
    (h8 : Inside (zone 8) (m.p 8))
    (h9 : Inside (zone 9) (m.p 9))
    (h10 : Inside (zone 10) (m.p 10))
    (h11 : Inside (zone 11) (m.p 11))
    (h12 : Inside (zone 12) (m.p 12))
    (h13 : Inside (zone 13) (m.p 13))
    (h14 : Inside (zone 14) (m.p 14))
    (h16 : Inside (zone 16) (m.p 16))
    (h17 : Inside (zone 17) (m.p 17))
    (h19 : Inside (zone 19) (m.p 19))
    (h20 : Inside (zone 20) (m.p 20))
    (h21 : Inside (zone 21) (m.p 21)) : False := by
  apply no_contraction 3899195 (by decide) (errorAt m)
  · intro i hi
    apply error_bound m i hi
    rcases indices hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · intro D hd hs bound
    exact contracted (errorAt m) D hd (derive m hd hs bound)

end Core12

end T17
