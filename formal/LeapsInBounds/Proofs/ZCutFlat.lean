import LeapsInBounds.Proofs.ZCutColumn

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

open Missing
namespace Cut
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}

variable {p : I → F} {R : F}


theorem line11 (cl : ClearRect M 4 4 A B) (hb : B.card=11) (ha : 9 ≤ A.card) :
    mass M A B ≤ 7*(A.card:ℤ) + 9 := by
  by_cases e : A.card=9
  · have u := base72 (turn cl) hb e
    rw [mass_flip] at u
    omega
  by_cases f : A.card=10
  · have u := base79 (turn cl) hb f
    rw [mass_flip] at u
    omega
  have u := rect eleven twelve A.card 11 (by omega) (by decide) M A B rfl hb cl
  simp [allowance] at u
  omega

theorem prior (cl : ClearRect M 4 5 A B) (a : A.card=16) (b : B.card≤17) :
    mass M A B ≤ row16 B.card :=
  match_rect (prior16 _ b) M A B a rfl cl

theorem minor (cl : ClearRect M 4 5 A B) (a : A.card=16) (b : B.card=12)
    (big : 140 ≤ mass M A B) (hj : j ∈ B) :
    55 - ↑(∑ i ∈ A, (vacant M B i).card) ≤ credit (vacant M B) A j := by
  have t : 9 ≤ (marked (flipBoard M) A j).card := by
    have z := low_column (k:=131) M A B (by
      intro P p t
      have h := prior (sub_mass cl (Subset.refl _) p) a (by omega)
      rw [show P.card=11 by omega] at h
      exact h) hj
    omega
  have f := line11 (pivot_clear (n:=4) cl hj) (by rw [card_erase_of_mem hj,b]) t
  rw [face_mass M _ _ hj,a,b] at f
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at f
  omega

theorem no_sixteen (g : Grid p D P H) (sizeD : D.card = 16) : False := by
  have e : ∑ x ∈ D \ H, (p x ∩ P).card ≤ P.card := by
    apply thin
    intro x hx y hy ne j _ jx jy
    obtain ⟨xd,xl⟩ := mem_sdiff.mp hx
    obtain ⟨yd,yl⟩ := mem_sdiff.mp hy
    exact g.split xd xl yd yl ne jx jy
  have u : ∀ x ∈ D \ H, (p x ∩ P).card = 4 := by
    intro x hx
    obtain ⟨xd,xl⟩ := mem_sdiff.mp hx
    rw [inter_eq_left.mpr (g.inside _ xd),g.four _ xd xl]
  rw [sum_const_nat u,card_sdiff_of_subset g.rest,sizeD,g.count,g.space] at e
  omega


theorem flat (sub : ∀ x ∈ D, p x ⊆ P) (a : D.card=16) (b : P.card=12)
    (h : (∑ i ∈ D, (p i).card) ≤ 52) (g : four p D 8)
    (lo : ∀ j ∈ P, 55 - ↑(∑ i ∈ D, (p i).card) ≤ credit p D j) : False := by
  have e := cost_sum sub
  have l := sum_le_sum lo
  rw [sum_const,nsmul_eq_mul,b] at l
  have t : 3*(4*(D.card:ℤ) - ↑(∑ i ∈ D, (p i).card)) ≤ ∑ j ∈ P, credit p D j := by
    rw [a]
    omega
  have k := sharp_cost sub t
  rw [a] at e
  have size : (∑ i ∈ D, (p i).card)=52 := by omega
  have c (j) (hj : j ∈ P) : credit p D j=3 := by
    have more := sum_le_sum (s:=P.erase j) (fun i hi => lo i (mem_erase.mp hi).2)
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem hj,b] at more
    rw [← add_sum_erase P _ hj] at e
    have := lo j hj
    omega
  let H := D.filter fun x => (p x).card=3
  have n : H.card=12 := by
    have a1 (i) (hi : i ∈ D) :
        (p i).card + (if (p i).card=3 then (1:ℕ) else 0) = 4 := by
      have := k i hi
      split <;> omega
    have u := sum_congr rfl a1
    rw [sum_add_distrib,sum_boole,sum_const,smul_eq_mul,a,size] at u
    change 52 + H.card = 16 * 4 at u
    omega
  have hd : H ⊆ D := filter_subset _ _
  have c4 (x) (hx : x ∈ D) (lx : x ∉ H) : (p x).card=4 :=
    (k x hx).resolve_left fun q => lx (mem_filter.mpr ⟨hx,q⟩)
  have reg (j) (hj : j ∈ P) : (pen p H j).card=3 := by
    have q := c j hj
    have r (i) (hi : i ∈ pen p D j) : (4 - (p i).card : ℤ) =
        if (p i).card=3 then (1:ℤ) else 0 := by
      have := k i (mem_pen.mp hi).1
      split <;> omega
    unfold credit at q
    rw [sum_congr rfl r,sum_boole] at q
    have t : ((pen p D j).filter fun x => (p x).card=3) = pen p H j := by
      ext i
      simp [H,and_assoc,and_comm]
    rw [t] at q
    omega
  exact no_sixteen ⟨b,n,hd,sub,fun _ h => (mem_filter.mp h).2,c4,reg,g⟩ a

theorem base139 (cl : ClearRect M 4 5 A B) (a : A.card=16) (b : B.card=12) :
    mass M A B ≤ 139 := by
  by_contra! big
  have q := full_sum M A B
  rw [a,b] at q
  exact flat (p:=vacant M B) (fun _ _ => vac_sub _ _ _) a b (by omega)
    (quads cl (by omega)) (fun _ => minor cl a b (by omega))

end Cut

end LeapsInBounds.Proofs.EdgeNeighborhood
