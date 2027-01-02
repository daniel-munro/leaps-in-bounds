module

public import LeapsInBounds.Proofs.BookRamsey718.Levels

@[expose] public section

/-!
# A restriction on every set of six vertices
-/

namespace LeapsInBounds.Proofs.BookRamsey718

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph}

def points (d r : ℤ) := r*(r+1) + 2*(3-r)*(22-d)

/-- Count common neighbours of pairs in the set, rounding the number of
contacts of an outside vertex at two or three. -/
theorem six (h : Avoiding 6 17 A) (s : Finset V) (sc : (s.card:ℤ) = 6) :
    ∑ i ∈ s, points (deg A i) (contacts A s i) ≤ 102 := by
  have r := rounded s h 2
  rw [sc] at r
  let f := fun i => (contacts A s i - 2)*(contacts A s i - 2 - 1)
  let g := fun i => (2*deg A i - 32)*((6:ℤ)-1) +
    (38-2*deg A i)*contacts A s i - 2*2*deg A i
  have nn : ∀ i, 0 ≤ f i := fun i => phi_nn 2 (contacts A s i)
  have e : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i + 51*2*(2+1) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => nn i)).trans r
  have eq (i) : points (deg A i) (contacts A s i) = f i - g i - 34 := by
    dsimp [points,f,g]
    ring
  rw [sum_congr rfl (fun i _ => eq i), sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,sc]
  linarith only [e]

theorem high_points {d : ℤ} (h : d = 22) (r : ℤ) : 8*r - 12 ≤ points d r := by
  rw [h,points]
  have e := phi_nn 3 r
  unfold phi at e
  linarith only [e]

theorem other_points {d r : ℤ} (hd : 18 ≤ d) (hr : 3 ≤ r) : 12 ≤ points d r := by
  have e := phi_nn 3 r
  unfold phi at e
  unfold points
  nlinarith only [e,mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hr)]

/-- Two high pages of a high edge cannot both see two further
vertices that each meet at least one endpoint of that edge. -/
theorem forbidden_six (h : Avoiding 6 17 A) (cap : ∀ i, loss A 22 i ≤ 4)
    {o v x y u w : V} (ho : deg A o = 22) (hv : deg A v = 22)
    (hx : deg A x = 22) (hy : deg A y = 22) (ov : A o v = 1)
    (ox : A o x = 1) (oy : A o y = 1) (vx : A v x = 1) (vy : A v y = 1)
    (xy : x ≠ y) (ou : o ≠ u) (ow : o ≠ w) (vu : v ≠ u) (vw : v ≠ w)
    (uw : u ≠ w) (xu : A x u = 1) (xw : A x w = 1) (yu : A y u = 1) (yw : A y w = 1)
    (ru : A o u + A v u = 1) (rw' : A o w + A v w = 1) : False := by
  let s : Finset V := {o,v,x,y,u,w}
  have no : o ∉ ({v,x,y,u,w} : Finset V) := by
    simp [red_ne h ov,red_ne h ox,red_ne h oy,ou,ow]
  have nv : v ∉ ({x,y,u,w} : Finset V) := by simp [red_ne h vx,red_ne h vy,vu,vw]
  have nx : x ∉ ({y,u,w} : Finset V) := by simp [xy,red_ne h xu,red_ne h xw]
  have ny : y ∉ ({u,w} : Finset V) := by simp [red_ne h yu,red_ne h yw]
  have nu : u ∉ ({w} : Finset V) := by simp [uw]
  have c : (s.card:ℤ) = 6 := by
    unfold s
    rw [card_insert_of_notMem no,card_insert_of_notMem nv,
      card_insert_of_notMem nx,card_insert_of_notMem ny,card_insert_of_notMem nu,card_singleton]
    norm_num
  have add (f : V → ℤ) : ∑ i ∈ s, f i =
      f o + (f v + (f x + (f y + (f u + f w)))) := by
    unfold s
    rw [sum_insert no,sum_insert nv,sum_insert nx,sum_insert ny,sum_insert nu,sum_singleton]
  have total := six h s c
  rw [add] at total
  let r := contacts A s
  have calc_r (i : V) : r i = A i o + (A i v + (A i x + (A i y + (A i u + A i w)))) :=
    add (A i)
  have first : 16 ≤ r o + r v + r x + r y := by
    rw [calc_r,calc_r,calc_r,calc_r,h.loopless,h.loopless,h.loopless,h.loopless,
      ov,flip h ov,ox,flip h ox,oy,flip h oy,vx,flip h vx,vy,flip h vy,xu,yu,xw,yw]
    linarith only [ru,rw',nonneg h x y,nonneg h y x]
  have us : 3 ≤ r u := by
    rw [calc_r,flip h xu,flip h yu,h.symm u o,h.symm u v,h.loopless]
    linarith only [ru,nonneg h u w]
  have ws : 3 ≤ r w := by
    rw [calc_r,flip h xw,flip h yw,h.symm w o,h.symm w v,h.loopless]
    linarith only [rw',nonneg h w u]
  have lo (i) : 18 ≤ deg A i := by have := cap i; unfold loss at this; omega
  linarith only [total,first,high_points ho (r o),high_points hv (r v),
    high_points hx (r x),high_points hy (r y),other_points (lo u) us,other_points (lo w) ws]
end LeapsInBounds.Proofs.BookRamsey718
