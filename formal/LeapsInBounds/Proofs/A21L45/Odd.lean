import LeapsInBounds.Proofs.A21L45.Normalize
namespace A21L45
open Finset
set_option maxHeartbeats 3000000
variable {x : Code} {i j k l : R}

abbrev Nodes := List (R × ℤ)
def mass : Nodes → ℤ
  | [] => 0
  | (_,a)::L => a + mass L

def combo (x : Code) : Nodes → J → ℤ
  | [], _ => 0
  | (i,a)::L, k => a * X x i k + combo x L k

def against (x : Code) (i : R) : Nodes → ℤ
  | [] => 0
  | (j,b)::L => b * dot x i j + against x i L

def gram (x : Code) : Nodes → ℤ
  | [] => 0
  | (i,a)::L => 21*a*a + 2*a*against x i L + gram x L

theorem eval_against (x : Code) (i : R) (L : Nodes) :
    ∑ j, X x i j * combo x L j = against x i L := by
  induction L with
  | nil => simp [against,combo]
  | cons p L ih =>
    obtain ⟨k,b⟩ := p
    simp only [against,combo,mul_add,sum_add_distrib,ih]
    congr 1; unfold dot; rw [mul_sum]; apply sum_congr rfl; intro j _; ring

theorem eval_gram (x : Code) (L : Nodes) : ∑ j, (combo x L j)^2 = gram x L := by
  induction L with
  | nil => simp [gram,combo]
  | cons p L ih =>
    obtain ⟨i,a⟩ := p
    have q (j : J) : (combo x ((i,a)::L) j)^2 =
        a*a + 2*a*(X x i j*combo x L j) + (combo x L j)^2 := by
      simp only [combo,X]; cases x i j <;> norm_num [sg,bit] <;> ring
    simp only [gram,q,sum_add_distrib,ih,← mul_sum,eval_against]
    simp; ring

theorem oddBound (x : Code) (L : Nodes) (h : mass L % 2 = 1) : 21 ≤ gram x L := by
  have e (j : J) (T : Nodes) : combo x T j % 2 = mass T % 2 := by
    induction T with
    | nil => rfl
    | cons p L ih =>
      obtain ⟨i,a⟩ := p
      simp only [mass,combo,X]; cases x i j <;> norm_num [sg,bit] <;> omega
  have p (j : J) : 1 ≤ (combo x L j)^2 := by
    have z := (e j L).trans h
    rcases (show combo x L j ≤ -1 ∨ 1 ≤ combo x L j by omega) with a|a <;> nlinarith
  have s := sum_le_sum (s := univ) (fun j _ => p j)
  rw [eval_gram] at s; simpa using s

theorem next_two (x : Code) (e : D x i j = 16) (h : deg x 16 j = 3) :
    ∃ u v, u ≠ v ∧ u ≠ i ∧ v ≠ i ∧ D x j u = 16 ∧ D x j v = 16 := by
  have m : i ∈ arms x j := by simp [arms,Dsymm x j i,e]
  have z : (arms x j).card = 3 := by rw [deg_count] at h; unfold arms; omega
  obtain ⟨u,v,ne,eq⟩ := card_eq_two.mp (show ((arms x j).erase i).card = 2 by
    rw [card_erase_of_mem m,z])
  have a := mem_erase.mp (show u ∈ (arms x j).erase i by simp [eq])
  have b := mem_erase.mp (show v ∈ (arms x j).erase i by simp [eq])
  exact ⟨u,v,ne,a.1,b.1,(mem_filter.mp a.2).2,(mem_filter.mp b.2).2⟩

theorem ends10 (g : Good x) (a : D x i j = 16) (b : D x j k = 16) (ne : k ≠ i) : D x i k = 10 := by
  have := (g i k ne.symm).1; have := perimeter x i j k; omega

/-- Three arms preclude a common grandchild. Otherwise the weight-ten
    word differing from the center uses the first two disjoint blocks in
    full, so misses the third. -/
theorem distinctTips (g : Good x) (a : D x i j = 16) (b : D x i k = 16)
    (c : D x i l = 16) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    {u v : R} (ju : D x j u = 16) (kv : D x k v = 16) (ui : u ≠ i) : u ≠ v := by
  rintro rfl
  have iu := ends10 g a ju ui
  have ne : l ≠ u := by rintro rfl; omega
  have := (g l u ne).1
  let f := fun y => ∑ z ∈ same x i y, bit (x i z ^^ x u z)
  have q (y : R) : D x i u + D x y u = D x i y + 2*f y := pair_identity x i y u
  have h : f j + f k + f l ≤ D x i u := by
    unfold f same D dist
    rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum; intro z _
    have s1 := disjoint_arm g a b jk z
    have s2 := disjoint_arm g a c jl z
    have s3 := disjoint_arm g b c kl z
    unfold Z at s1 s2 s3; have := bit_bounds (x i z ^^ x u z)
    split_ifs at * <;> omega
  have := q j; have := q k; have := q l; omega
end A21L45
