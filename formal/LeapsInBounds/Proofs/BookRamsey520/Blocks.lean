module

public import LeapsInBounds.Proofs.BookRamsey520.Cover

@[expose] public section

/-!
# The 14-vertex blocks of pairs with four unused red pages
-/

namespace LeapsInBounds.Proofs.BookRamsey520

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 50
variable {A : V → V → ℤ}


def block (A : V → V → ℤ) (x y z : V) : ℤ :=
  1 + (if z = x then 1 else 0) + (if z = y then 1 else 0) - A x z - A y z

variable (h : Avoiding 4 19 A)
include h

theorem block01 {x y : V} (a : A x y = 1) (d : D A x y = 4) (z : V) :
    block A x y z = 0 ∨ block A x y z = 1 := by
  have ne := red_ne h a
  by_cases zx : z = x
  · right; simp [block,zx,h.loopless,h.symm y x,a,ne]
  by_cases zy : z = y
  · right; simp [block,zy,h.loopless,a,ne.symm]
  have u := disjoint_pages h a d z
  have bx := h.binary x z; have by' := h.binary y z
  simp only [block,ite_eq_right zx,ite_eq_right zy]
  omega

theorem block_card (x y : V) : (∑ z, block A x y z) = 14 := by
  simp only [block,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Arow h,sum_ite_eq',mem_univ,ite_true]
  norm_num

theorem Dunit {x y : V} (d : D A x y = 4) (z : V) :
    D A x z = if z = y then 4 else 0 := by
  split_ifs with e
  · rw [e,d]
  · exact isolate h d z e

theorem block_nb {x y : V} (d : D A x y = 4) (z : V) :
    (∑ j, A z j * block A x y j) = 7-6*block A x y z := by
  have e : D A y x = 4 := (Dsym h _ _).trans d
  simp only [block, mul_add, mul_sub, mul_ite, mul_one, mul_zero, sum_add_distrib, sum_sub_distrib,
    Arow h,sum_ite_eq',mem_univ,ite_true,codeg h]
  rw [Dsym h z x,Dsym h z y,Dunit h d,Dunit h e,h.symm z x,h.symm z y]
  split_ifs <;> ring

theorem block_pair {x y u v : V} (xy : A x y = 1) (d : D A x y = 4) (e : D A u v = 4)
    (out : block A x y u = 0) : block A x y v = 0 := by
  have ne := red_ne h xy
  have ux : u ≠ x := by intro eq; simp [block,eq,h.symm y x,h.loopless,xy,ne] at out
  have uy : u ≠ y := by intro eq; simp [block,eq,h.loopless,xy,ne.symm] at out
  have dx : D A y x = 4 := (Dsym h _ _).trans d
  have vu : D A v u = 4 := (Dsym h _ _).trans e
  have vx : v ≠ x := by
    intro eq
    rw [eq,isolate h d u uy] at vu; contradiction
  have vy : v ≠ y := by
    intro eq
    rw [eq,isolate h dx u ux] at vu; contradiction
  have ev : 0 < D A u v := by omega
  simp only [block,ite_eq_right ux,ite_eq_right uy,ite_eq_right vx,ite_eq_right vy] at out ⊢
  linarith only [out,swap h d ev, swap h dx ev]

theorem block_away {x y u v : V} (xy : A x y = 1) (d : D A x y = 4)
    (uv : A u v = 1) (e : D A u v = 4) (out : block A x y u = 0) (z : V) :
    block A x y z + block A u v z ≤ 1 := by
  have ov := block_pair h xy d e out
  have eq : (∑ j, block A u v j * block A x y j) = 0 := by
    rw [show block A u v = fun j => 1 + (if j = u then 1 else 0) + (if j = v then 1 else 0) - A u j - A v j from rfl]
    simp only [add_mul,sub_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,sum_sub_distrib,
      sum_ite_eq',mem_univ,ite_true]
    change (∑ j, block A x y j) + block A x y u + block A x y v -
      (∑ j, A u j * block A x y j) - (∑ j, A v j * block A x y j) = 0
    rw [block_card h,block_nb h d,block_nb h d,out,ov]
    norm_num
  have nn (j : V) : 0 ≤ block A u v j * block A x y j :=
    mul_nonneg (by have := block01 h uv e j; omega) (by have := block01 h xy d j; omega)
  have zero := single_le_sum (f:=fun j => block A u v j * block A x y j)
    (fun j (_:j ∈ univ) => nn j) (mem_univ z)
  rw [eq] at zero
  rcases block01 h xy d z with a|a <;> rcases block01 h uv e z with b|b <;>
    rw [a,b] at zero ⊢ <;> norm_num at *

theorem get_next (many : 28 < (endpoints A).card) {x y u v : V}
    (xy : A x y = 1) (d : D A x y = 4) (uv : A u v = 1) (e : D A u v = 4) :
    ∃ z, z ∈ endpoints A ∧ block A x y z = 0 ∧ block A u v z = 0 := by
  by_contra! missing
  have s : (∑ z, ind (endpoints A) z) ≤ ∑ z, (block A x y z + block A u v z) := by
    apply sum_le_sum; intro z _
    have b := block01 h xy d z
    have c := block01 h uv e z
    unfold ind
    split_ifs with ez
    · rcases b with b|b
      · have := missing z ez b; omega
      · omega
    · omega
  rw [sum_ind,sum_add_distrib,block_card h,block_card h] at s
  omega

theorem ep_cap : (endpoints A).card ≤ 28 := by
  by_contra! many
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (endpoints A).card by omega)
  obtain ⟨y,xy,d⟩ := ep.mp hx
  obtain ⟨u,hu,ou,_⟩ := get_next h many xy d xy d
  obtain ⟨v,uv,e⟩ := ep.mp hu
  obtain ⟨r,hr,orx,oru⟩ := get_next h many xy d uv e
  obtain ⟨s,rs,f⟩ := ep.mp hr
  let b := fun i => block A x y i + block A u v i + block A r s i
  have b1 (i : V) : b i ≤ 1 := by
    have p := block_away h xy d uv e ou i
    have q := block_away h xy d rs f orx i
    have t := block_away h uv e rs f oru i
    unfold b; omega
  have outside : ∃ i, b i ≤ 0 := by
    by_contra! inside
    have s0 := sum_le_sum (s:=univ) (fun i _ => (show (1:ℤ) ≤ b i by have := inside i; omega))
    simp only [b,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,block_card h] at s0
    norm_num at s0
  obtain ⟨i,hi⟩ := outside
  have t := sum_le_sum (s:=univ) (fun j _ =>
    mul_le_of_le_one_right (show 0 ≤ A i j by have := h.binary i j; omega) (b1 j))
  simp only [b,mul_add,sum_add_distrib,block_nb h d,block_nb h e,block_nb h f,Arow h] at t
  unfold b at hi
  linarith

end LeapsInBounds.Proofs.BookRamsey520
