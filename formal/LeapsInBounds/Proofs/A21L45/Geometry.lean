import LeapsInBounds.Proofs.A21L45.Far
namespace A21L45
open Finset
set_option maxHeartbeats 3000000
variable {x : Code} {i j k : R}

def Z (x : Code) (i j : R) (a : J) : ℤ := if x i a = x j a then 1 else 0

theorem sizeZ (x : Code) (i j : R) : ∑ a, Z x i j a = 21 - D x i j := by
  unfold Z; rw [sum_boole]; exact same_size _ _ _

theorem meetZ (x : Code) (i j k : R) :
    2*(∑ a, Z x i j a * Z x i k a) = 42 - D x i j - D x i k - D x j k := by
  have h (a b c : Bool) : 2*((if a=b then (1:ℤ) else 0) * (if a=c then 1 else 0)) =
      2-bit (a ^^ b)-bit (a ^^ c)-bit (b ^^ c) := by cases a <;> cases b <;> cases c <;> decide
  unfold Z; rw [mul_sum]; simp only [h,sum_sub_distrib]; simp [D,dist]

theorem disjoint_arm (g : Good x) (e : D x i j = 16) (f : D x i k = 16) (ne : j ≠ k) (a : J) :
    Z x i j a * Z x i k a = 0 := by
  have hh := meetZ x i j k; have := (g j k ne).1
  have hn (b : J) : 0 ≤ Z x i j b * Z x i k b := by unfold Z; split_ifs <;> decide
  have l := single_le_sum (f := fun b => Z x i j b * Z x i k b) (fun b _ => hn b) (mem_univ a)
  have := hn a; omega

def arms (x : Code) (i : R) := univ.filter fun j => D x i j = 16
def occ (x : Code) (i : R) (S : Finset R) (a : J) := ∑ j ∈ S, Z x i j a

theorem occ_size (x : Code) (i : R) (S : Finset R) (r : ℤ) (u : ∀ j ∈ S, D x i j = r) :
    ∑ a, occ x i S a = (S.card:ℤ)*(21-r) := by
  unfold occ; rw [sum_comm]; simp only [sizeZ]; rw [sum_congr rfl (fun j hj => by rw [u j hj] :
    ∀ j ∈ S, 21-D x i j = 21-r)]; simp; ring

theorem arm_bit (g : Good x) (i : R) (a : J) : occ x i (arms x i) a = 0 ∨ occ x i (arms x i) a = 1 := by
  unfold occ Z; rw [sum_boole]
  have h : ((arms x i).filter fun j => x i a = x j a).card ≤ 1 := by
    apply card_le_one.mpr; intro j hj k hk
    obtain ⟨ej,aj⟩ := mem_filter.mp hj; obtain ⟨ek,ak⟩ := mem_filter.mp hk
    by_contra ne
    have := disjoint_arm g (mem_filter.mp ej).2 (mem_filter.mp ek).2 ne a
    simp [Z,aj] at this
    exact this (aj.symm.trans ak)
  omega

theorem arm_sum (x : Code) (i : R) : ∑ a, occ x i (arms x i) a = 5*deg x 16 i := by
  rw [occ_size x i (arms x i) 16 (fun _ h => (mem_filter.mp h).2),deg_count]; unfold arms; ring

theorem degCap (g : Good x) (i : R) : deg x 16 i ≤ 4 := by
  have z := sum_le_sum (s := univ) (fun a _ => show occ x i (arms x i) a ≤ 1 by have := arm_bit g i a; omega)
  rw [arm_sum] at z; simp at z; omega

theorem cross_occ (x : Code) (i : R) (S T : Finset R) :
    (∑ a, occ x i S a * occ x i T a) = ∑ j ∈ S, ∑ k ∈ T, ∑ a, Z x i j a * Z x i k a := by
  simp only [occ,sum_mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro j _; rw [sum_comm]

theorem convex (w a : ℤ) : 2*a*w - a*(a+1) ≤ w*(w-1) := by
  rcases (show w ≤ a ∨ a+1 ≤ w by omega) with h|h <;> nlinarith

/-- A single two-level integer convexity test works at all five degrees. -/
theorem budget (g : Good x) (i : R) (m : ℕ) (hm : (m:ℤ) ≤ deg x 14 i) (a b : ℤ) (hab : a ≤ b) :
    2*b*(7*m) - 21*(b*(b+1)) + (b*(b+1)-a*(a+1))*(5*deg x 16 i)
       - 2*(b-a)*(deg x 16 i*m) ≤ 2*m*(m-1:ℤ) := by
  rw [deg_count] at hm
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq (show m ≤ (univ.filter fun j => D x i j = 14).card by omega)
  have wt : ∀ j ∈ S, D x i j = 14 := fun _ h => (mem_filter.mp (sub h)).2
  let v := occ x i (arms x i)
  let w := occ x i S
  have hw : ∑ a, w a = 7*(m:ℤ) := by unfold w; rw [occ_size x i S 14 wt,sz]; ring
  have hv : ∑ a, v a = 5*deg x 16 i := arm_sum x i
  have inter : ∑ z, v z*w z ≤ deg x 16 i*m := by
    unfold w v; rw [cross_occ]
    have h (j : R) (hj : j ∈ arms x i) (k : R) (hk : k ∈ S) : ∑ z, Z x i j z * Z x i k z ≤ 1 := by
      have ej := (mem_filter.mp hj).2; have ek := wt k hk
      have ne : j ≠ k := by rintro rfl; omega
      have := (g j k ne).1; have := meetZ x i j k; omega
    have hz := sum_le_sum (s := arms x i) (fun j hj => sum_le_sum (h j hj))
    simpa [sz,deg_count,arms] using hz
  have sqs : ∑ z, w z*(w z-1) ≤ 2*(m:ℤ)*((m:ℤ)-1) := by
    have h (j : R) (hj : j ∈ S) (k : R) (hk : k ∈ S) :
        ∑ z, Z x i j z * Z x i k z ≤ 2+(if j=k then 5 else 0) := by
      have := meetZ x i j k; have := wt j hj; have := wt k hk
      split
      · subst k; have := Dself x j; omega
      · rename_i ne; have := (g j k ne).1; omega
    have hh (j : R) (hj : j ∈ S) : (∑ k ∈ S, ∑ z, Z x i j z * Z x i k z) ≤ 2*(m:ℤ)+5 := by
      exact (sum_le_sum (h j hj)).trans (by simp [sum_add_distrib,sz,hj]; omega)
    have hz := sum_le_sum hh
    simp only [sum_const,sz,nsmul_eq_mul,← cross_occ] at hz
    simp only [mul_sub,mul_one,sum_sub_distrib,hw]
    unfold w; nlinarith
  have step (z : J) : 2*b*w z - b*(b+1) + (b*(b+1)-a*(a+1))*v z - 2*(b-a)*(v z*w z) ≤ w z*(w z-1) := by
    rcases (show v z = 0 ∨ v z = 1 from arm_bit g i z) with u|u
    · rw [u]; nlinarith [convex (w z) b]
    · rw [u]; nlinarith [convex (w z) a]
  have h := (sum_le_sum (s := univ) (fun z _ => step z)).trans sqs
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,hw,hv,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  rw [show b * (21 * b + 21 * 1) = 21 * (b * (b + 1)) by ring] at h
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left inter (by omega : 0 ≤ 2*(b-a))) _) h

theorem caps14 (g : Good x) (i : R) :
    (deg x 16 i = 0 → deg x 14 i ≤ 16) ∧ (deg x 16 i = 1 → deg x 14 i ≤ 10) ∧
    (deg x 16 i = 2 → deg x 14 i ≤ 6) ∧ (deg x 16 i = 3 → deg x 14 i ≤ 3) ∧
    (deg x 16 i = 4 → deg x 14 i ≤ 0) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro h; by_contra bad
    have v := budget g i 17 (by omega) 5 5 (by decide)
    rw [h] at v; norm_num at v
  · intro h; by_contra bad
    have v := budget g i 11 (by omega) 2 4 (by decide)
    rw [h] at v; norm_num at v
  · intro h; by_contra bad
    have v := budget g i 7 (by omega) 1 3 (by decide)
    rw [h] at v; norm_num at v
  · intro h; by_contra bad
    have v := budget g i 4 (by omega) 0 2 (by decide)
    rw [h] at v; norm_num at v
  · intro h; by_contra bad
    have v := budget g i 1 (by omega) 0 3 (by decide)
    rw [h] at v; norm_num at v

/-- Two consecutive 16-edges force endpoints at distance 10. The endpoint
    differs on all five shared bits of the first edge, and differs on at
    least two shared bits of each of the other arms. -/
theorem starLeaf (g : Good x) (e : D x i j = 16) (four : deg x 16 i = 4) : deg x 16 j = 1 := by
  have rev := (Dsymm x j i).trans e
  have uniq (k : R) (edge : D x j k = 16) : k=i := by
    by_contra ne
    have ik : D x i k = 10 := by have := (g i k (Ne.symm ne)).1; have := perimeter x i j k; omega
    let w := fun a => bit (x i a ^^ x k a)
    have tot : ∑ a, w a = 10 := ik
    have bound (l : R) (hl : l ∈ arms x i) : 2 + (if j=l then (3:ℤ) else 0) ≤ ∑ a, Z x i l a * w a := by
      have il := (mem_filter.mp hl).2
      have lk : l ≠ k := by rintro rfl; omega
      have h := pair_identity x i l k
      have eq : ∑ a, Z x i l a * w a = ∑ a ∈ same x i l, bit (x i a ^^ x k a) := by
        simp [same,sum_filter,Z,w,ite_mul]
      rw [eq]; split
      · subst l; omega
      · have := (g l k lk).1; omega
    have mem : j ∈ arms x i := by simp [arms,e]
    have lower := sum_le_sum bound
    rw [sum_add_distrib, sum_ite_eq_of_mem _ _ _ mem, sum_const, nsmul_eq_mul, sum_comm] at lower
    have card : ((arms x i).card : ℤ) = 4 := by rw [deg_count] at four; exact four
    rw [card] at lower
    have mx : (∑ a, ∑ l ∈ arms x i, Z x i l a*w a) ≤ ∑ a, w a := by
      apply sum_le_sum; intro a _; rw [← sum_mul]; change occ x i (arms x i) a * w a ≤ w a
      rcases arm_bit g i a with h|h <;> rw [h] <;> simp [w,(bit_bounds _).1]
    omega
  have eq : arms x j = {i} := by
    ext k; simp only [arms,mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨uniq k,fun v => v.symm ▸ rev⟩
  rw [deg_count]; change ((arms x j).card : ℤ) = 1; simp [eq]

theorem caps (g : Good x) : Caps x := by
  refine ⟨degCap g,?_,fun i => (caps14 g i).2.2.2.1,?_,fun _ _ => starLeaf g⟩
  · intro i hi; have := deg_nn x 16 i; obtain ⟨h0,h1,h2,_⟩ := caps14 g i; split <;> omega
  · intro i hi; have := deg_nn x 14 i; have := (caps14 g i).2.2.2.2 hi; omega
end A21L45