module

public import LeapsInBounds.Proofs.BookRamsey718.Six
public import LeapsInBounds.Proofs.BookRamsey718.Clique

@[expose] public section

/-!
# Contacts of high pages away from the two endpoints
-/

namespace LeapsInBounds.Proofs.BookRamsey718

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o v x y : V}

def outer (A : Graph) (o v : V) := univ.filter (fun z =>
  o ≠ z ∧ v ≠ z ∧ A o z + A v z = 1)

@[simp] theorem mem_outer {z : V} :
    z ∈ outer A o v ↔ o ≠ z ∧ v ≠ z ∧ A o z + A v z = 1 := by simp [outer]

variable (h : Avoiding 6 17 A) (e : A o v = 1)
include h e

theorem outer_sum (f : V → ℤ) :
    ∑ w ∈ outer A o v, f w = (∑ w, A o w * f w) + (∑ w, A v w * f w) -
      2 * (∑ w ∈ pages A o v, f w) - f o - f v := by
  have ne := red_ne h e
  have eq (z : V) : (if o ≠ z ∧ v ≠ z ∧ A o z + A v z = 1 then f z else 0) =
      A o z * f z + A v z * f z - 2*(if z ∈ pages A o v then f z else 0) -
        (if o = z then f z else 0) - (if v = z then f z else 0) := by
    by_cases a : o = z
    · subst z
      simp [pages,h.loopless,flip h e,ne.symm]
    by_cases b : v = z
    · subst z
      simp [pages,h.loopless,e,ne]
    rcases h.binary o z with x|x <;> rcases h.binary v z with y|y <;>
      norm_num [pages,a,b,x,y]
    ring
  rw [outer,sum_filter,sum_congr rfl (fun z _ => eq z)]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_ite_eq,mem_univ,ite_true]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

theorem outer_card (ho : deg A o = 22) (hv : deg A v = 22) (q : common A o v = 6) :
    ((outer A o v).card:ℤ) = 30 := by
  have r := outer_sum h e (fun _ => 1)
  have p : ((pages A o v).card:ℤ) = 6 := (card_redCommon h o v).trans q
  unfold deg at ho hv
  simp only [sum_const,nsmul_eq_mul,mul_one,ho,hv,p] at r
  omega

theorem outer_count (cap : ∀ i, loss A 22 i ≤ 4)
    (ho : deg A o = 22) (hv : deg A v = 22) (px : x ∈ pages A o v)
    (hx : deg A x = 22) : contacts A (outer A o v) x = 10 - (D A o x + D A v x) := by
  obtain ⟨ox,vx⟩ := mem_redCommon.mp px
  have empty : ∑ z ∈ pages A o v, A x z = 0 := by
    refine sum_eq_zero fun z pz => ?_
    rcases h.binary x z with r|r
    · exact r
    obtain ⟨oz,vz⟩ := mem_redCommon.mp pz
    have a := four_bound h e ox oz vx vz r
    have b := cap z
    unfold loss at b
    omega
  have dot (i) : ∑ z, A i z * A x z = common A i x :=
    sum_congr rfl fun z _ => by rw [h.symm x z]
  rw [contacts,outer_sum h e (A x),dot,dot,empty,red h ox,red h vx,flip h ox,flip h vx]
  ring

theorem outer_pair (cap : ∀ i, loss A 22 i ≤ 4)
    (ho : deg A o = 22) (hv : deg A v = 22)
    (px : x ∈ pages A o v) (py : y ∈ pages A o v) (hx : deg A x = 22) (hy : deg A y = 22)
    (xy : x ≠ y) : ∑ w ∈ outer A o v, A w x * A w y ≤ 1 := by
  let R := outer A o v
  let c := fun z => A z x = 1 ∧ A z y = 1
  have nc : (R.filter c).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro u a w b
    obtain ⟨a,xu,yu⟩ := mem_filter.mp a
    obtain ⟨b,xw,yw⟩ := mem_filter.mp b
    obtain ⟨ou,vu,ru⟩ := mem_outer.mp a
    obtain ⟨ow,vw,rw'⟩ := mem_outer.mp b
    obtain ⟨ox,vx⟩ := mem_redCommon.mp px
    obtain ⟨oy,vy⟩ := mem_redCommon.mp py
    by_contra uw
    exact forbidden_six h cap ho hv hx hy e ox oy vx vy xy ou ow vu vw uw
      (flip h xu) (flip h xw) (flip h yu) (flip h yw) ru rw'
  have eq : (∑ w ∈ R, A w x * A w y) = ∑ _w ∈ R.filter c, (1:ℤ) := by
    rw [sum_filter]
    exact sum_congr rfl fun z _ => by
      rcases h.binary z x with a|a <;> rcases h.binary z y with b|b <;> simp [a,b]
  rw [eq,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast nc
end LeapsInBounds.Proofs.BookRamsey718
