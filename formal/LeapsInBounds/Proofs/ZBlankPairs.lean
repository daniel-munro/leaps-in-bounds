import LeapsInBounds.Proofs.ZTrimMin

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000


/- A configuration forced by a tight row of degree twelve.
   p x records the positions missing from row x inside the chosen support P. -/
namespace Missing
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}
variable {p : I → F} {R : F}

def pen (p : I → F) (R : F) (j : I) : F := R.filter fun x => j ∈ p x

structure Grid (p : I → F) (D P H : F) : Prop where
  space : P.card = 12
  count : H.card = 12
  rest : H ⊆ D
  inside : ∀ x ∈ D, p x ⊆ P
  three : ∀ x ∈ H, (p x).card = 3
  four : ∀ x ∈ D, x ∉ H → (p x).card = 4
  reg : ∀ j ∈ P, (pen p H j).card = 3
  cover : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, ∀ w ∈ D, x ≠ y → x ≠ z → x ≠ w →
    y ≠ z → y ≠ w → z ≠ w → 8 ≤ (p x ∪ p y ∪ p z ∪ p w).card

@[simp] theorem mem_pen : x ∈ pen p R j ↔ x ∈ R ∧ j ∈ p x := mem_filter

theorem incidence (p : I → F) (R A : F) :
    ∑ u ∈ R, (p u ∩ A).card = ∑ j ∈ A, (pen p R j).card := by
  simp only [pen,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => by rw [← card_filter,filter_mem_eq_inter,inter_comm]

theorem thin (h : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → ∀ j ∈ A, j ∈ p x → j ∈ p y → False) :
    ∑ u ∈ R, (p u ∩ A).card ≤ A.card := by
  rw [incidence]
  have c : ∀ j ∈ A, (pen p R j).card ≤ 1 := by
    intro j hj
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    exact h x (mem_pen.mp hx).1 y (mem_pen.mp hy).1 ne j hj (mem_pen.mp hx).2 (mem_pen.mp hy).2
  simpa using sum_le_sum c

theorem inside_out (e : B ⊆ P) (A : F) : B ∩ (P \ A) = B \ A := by
  ext x
  simp only [mem_inter,mem_sdiff]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,e h.1,h.2⟩⟩

theorem Grid.total (g : Grid p D P H) (a : A ⊆ P) :
    ∑ z ∈ H, (p z \ A).card = (12-A.card)*3 := by
  have e := incidence p H (P \ A)
  rw [sum_const_nat (fun j hj => g.reg j (mem_sdiff.mp hj).1),card_sdiff_of_subset a,g.space] at e
  refine Eq.trans ?_ e
  exact sum_congr rfl fun x hx => by rw [inside_out (g.inside x (g.rest hx))]

theorem Grid.le_total (g : Grid p D P H) (a : A ⊆ P) (h : R ⊆ H) :
    ∑ z ∈ R, (p z \ A).card ≤ (12-A.card)*3 := by
  rw [← g.total a]
  exact sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.zero_le _

theorem card_un (X Y : F) : (X ∪ Y).card = X.card + (Y \ X).card := by
  have s := card_union_add_card_inter X Y
  have t := card_sdiff_add_card_inter Y X
  rw [inter_comm] at t
  omega

theorem minus_one (A : F) (x : I) : A.card ≤ (A.erase x).card + 1 := by
  by_cases h : x ∈ A
  · rw [card_erase_of_mem h]
    omega
  · rw [erase_eq_of_notMem h]
    omega

theorem Grid.apart (g : Grid p D P H) (hx : x ∈ D) (hy : y ∈ D) (ne : x ≠ y) :
    5 ≤ (p x ∪ p y).card := by
  by_contra! bad
  obtain ⟨A,a,h,r⟩ := exists_subsuperset_card_eq
    (union_subset (g.inside x hx) (g.inside y hy)) (show (p x ∪ p y).card ≤ 4 by omega)
    (by rw [g.space];decide)
  let R := (H.erase x).erase y
  have sub : R ⊆ H := (erase_subset _ _).trans (erase_subset _ _)
  have sz : 10 ≤ R.card := by
    rw [show R = (H.erase x).erase y from rfl]
    have j := minus_one (H.erase x) y
    have l := minus_one H x
    have := g.count
    omega
  have two : ∀ z ∈ R, ∀ w ∈ R, z ≠ w → 4 ≤ ((p z \ A) ∪ (p w \ A)).card := by
    intro z hz w hw zw
    obtain ⟨zy,t⟩ := mem_erase.mp hz
    obtain ⟨wy,t'⟩ := mem_erase.mp hw
    have b := g.cover _ hx _ hy _ (g.rest (sub hz)) _ (g.rest (sub hw)) ne
      (Ne.symm (mem_erase.mp t).1) (Ne.symm (mem_erase.mp t').1) (Ne.symm zy) (Ne.symm wy) zw
    have q := b.trans (card_le_card (union_subset_union_left (t:=p w) (union_subset_union_left (t:=p z) a)))
    rw [union_assoc,card_un,r,union_sdiff_distrib] at q
    omega
  have total := g.le_total h sub
  rw [r] at total
  have base : ∀ z ∈ R, 2 ≤ (p z \ A).card := by
    intro z hz
    by_contra! b
    have f : ∀ w ∈ R.erase z, 3 ≤ (p w \ A).card := by
      intro w hw
      obtain ⟨wz,wh⟩ := mem_erase.mp hw
      have := (two _ hz _ wh (Ne.symm wz)).trans (card_union_le _ _)
      omega
    have k := sum_le_sum f
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem hz] at k
    rw [← sum_erase_add _ _ hz] at total
    omega
  let Y := R.filter fun z => (p z \ A).card = 2
  have many : 6 ≤ Y.card := by
    have j : ∀ z ∈ R, 3 ≤ (p z \ A).card + (if (p z \ A).card = 2 then 1 else 0) := by
      intro z hz
      have := base z hz
      split <;> omega
    have w := sum_le_sum j
    rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,sum_boole] at w
    simp only [Nat.cast_id] at w
    unfold Y
    omega
  have d : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → ∀ j ∈ P \ A, j ∈ p u → j ∈ p v → False := by
    intro u hu v hv uv j hj ju jv
    obtain ⟨ur,c⟩ := mem_filter.mp hu
    obtain ⟨vr,b⟩ := mem_filter.mp hv
    have t := card_union_add_card_inter (p u \ A) (p v \ A)
    have l := two u ur v vr uv
    have j0 := (mem_sdiff.mp hj).2
    have n : 0 < ((p u \ A) ∩ (p v \ A)).card := card_pos.mpr
      ⟨j,mem_inter.mpr ⟨mem_sdiff.mpr ⟨ju,j0⟩,mem_sdiff.mpr ⟨jv,j0⟩⟩⟩
    omega
  have v := thin d
  have e : ∀ u ∈ Y, (p u ∩ (P \ A)).card = 2 := by
    intro u hu
    obtain ⟨ur,b⟩ := mem_filter.mp hu
    rw [inside_out (g.inside _ (g.rest (sub ur))),b]
  rw [sum_const_nat e,card_sdiff_of_subset h,g.space,r] at v
  omega

end Missing

end LeapsInBounds.Proofs.EdgeNeighborhood
