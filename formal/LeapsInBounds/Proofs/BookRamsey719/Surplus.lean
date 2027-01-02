module

public import LeapsInBounds.Proofs.BookRamsey719.Ten

@[expose] public section

/-!
# A tight count for a four-cycle of total loss one
-/

namespace LeapsInBounds.Proofs.BookRamsey719

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o i : V} {s : Finset V}

def potential (A : Graph) (o : V) (s : Finset V) (i : V) :=
  phi 2 (contacts A s i) + 4*(A o i*contacts A s i) - 6*A o i

variable (h : Avoiding 6 18 A) (mx : ∀ i, deg A i ≤ 23) (ho : deg A o = 23)
    (ten : (good A o).card = 10) (p : Four A o s)
include h mx ho ten

theorem ten_degrees (hi : i ∈ redNeighbors A o) : 22 ≤ deg A i := by
  by_cases a : i ∈ good A o
  · have := (mem_good.mp a).2.1; omega
  exact (ten_low h mx ho ten (mem_sdiff.mpr ⟨hi,a⟩)).ge

include p

theorem dot_four : ∑ i, A o i * contacts A s i = 24 := by
  rw [contacts_dot, sum_congr rfl (fun i hi => (ten_tight h mx ho ten).2 i (p.sub hi)),
    sum_const, nsmul_eq_mul, p.size]; rfl

omit h mx ho ten in
theorem at_root : contacts A s o = 4 := by
  have q := sum_congr rfl fun i hi => mem_redNeighbors.mp (p.sub hi)
  rw [sum_const,nsmul_eq_mul,p.size,mul_one] at q
  exact q

theorem upper_potential : ∑ i, potential A o s i ≤ 10 := by
  have q := rounded s h 2
  rw [p.size] at q
  have le (i) (hi : i ∈ s) :
      (2*deg A i-33)*((4:ℤ)-1)+(39-2*deg A i)*contacts A s i-2*2*deg A i ≤
      -2*deg A i-21 := by
    have a := ten_degrees h mx ho ten (p.sub hi)
    nlinarith only [mul_nonneg (sub_nonneg.mpr (p.two _ hi))
      (show 0 ≤ 2*deg A i - 39 by omega)]
  have u := sum_le_sum le
  conv_rhs at u => rw [sum_sub_distrib, ← mul_sum, p.degrees,sum_const,nsmul_eq_mul,p.size]
  simp only [potential,sum_sub_distrib,sum_add_distrib,← mul_sum,dot_four h mx ho ten p,
    show (∑ i,A o i) = deg A o from rfl,ho]
  unfold phi
  linarith! only [q,u]

omit mx ho ten in
theorem lower_potential (i : V) :
    (if o = i then 2 else 0) + (if i ∈ s then 2 else 0) ≤ potential A o s i := by
  by_cases a : o = i
  · subst i
    have n : o ∉ s := fun m => red_ne h (mem_redNeighbors.mp (p.sub m)) rfl
    norm_num [potential,phi,h.loopless,n,at_root p]
  by_cases b : i ∈ s
  · have d := p.two i b
    simp only [potential,phi,mem_redNeighbors.mp (p.sub b),a,b,ite_false,ite_true]
    nlinarith only [d,sq_nonneg (contacts A s i-2)]
  simp only [a,b,ite_false,zero_add,potential]
  rcases h.binary o i with e|e
  · simpa only [e,zero_mul,mul_zero,add_zero,sub_zero] using phi_nn 2 (contacts A s i)
  have z := phi_nn 0 (contacts A s i)
  unfold phi at *
  rw [e]
  linarith only [z]

theorem exact_potential (i : V) (no : o ≠ i) (ns : i ∉ s) :
    potential A o s i = 0 := by
  let f := fun j => (if o = j then (2:ℤ) else 0) + (if j ∈ s then 2 else 0)
  have a : (∑ j, f j) = 10 := by
    unfold f
    rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ o),← sum_filter,
      filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,p.size]; rfl
  have b := upper_potential h mx ho ten p
  have c : ∀ j ∈ univ, 0 ≤ potential A o s j - f j :=
    fun j _ => sub_nonneg.mpr (lower_potential h p j)
  have d := single_le_sum c (mem_univ i)
  rw [sum_sub_distrib,a,show f i = 0 by simp [f,no,ns]] at d
  have := c i (mem_univ i)
  rw [show f i = 0 by simp [f,no,ns]] at this
  omega

theorem zero_row (hi : i ∈ redNeighbors A o) (empty : contacts A s i = 0) :
    2 ≤ ∑ j ∈ redNeighbors A o, D A i j := by
  have no := red_ne h (mem_redNeighbors.mp hi)
  have ns : i ∉ s := by intro z; have := p.two _ z; omega
  have off (x) (hx : x ∈ s) : A i x = 0 := by
    have l : A i x ≤ contacts A s i :=
      single_le_sum (f:=A i) (fun j _ => nonneg h i j) hx
    have := nonneg h i x
    omega
  have pt (j : V) :
      A i j * contacts A s j ≤ 2*A i j - A o j*A j i + contacts A s j - 2 -
      A o j * contacts A s j + 2*A o j := by
    rw [h.symm j i]
    by_cases oj : o = j
    · subst j
      rw [at_root p,flip h (mem_redNeighbors.mp hi), h.loopless]
      norm_num
    by_cases sj : j ∈ s
    · rw [mem_redNeighbors.mp (p.sub sj),off j sj]
      linarith
    have r := exact_potential h mx ho ten p j oj sj
    unfold potential phi at r
    rcases h.binary o j with e|e <;> rw [e] at r ⊢ <;>
      rcases h.binary i j with t|t <;> rw [t] <;> nlinarith
  have u := sum_le_sum (s:=univ) fun j _ => pt j
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum, sum_const, card_univ,Fintype.card_fin,
    nsmul_eq_mul, contacts_dot s A i, contacts_sum s h, p.degrees, dot_four h mx ho ten p,
    show (∑ j,A i j) = deg A i from rfl, show (∑ j,A o j) = deg A o from rfl, ho,
    show (∑ j,A o j*A j i) = common A o i from rfl,(ten_tight h mx ho ten).2 i hi] at u
  have eq (j) (hj : j ∈ s) :
      common A i j = deg A i + deg A j - 33 - D A i j :=
    blue (fun e => ns (e.symm ▸ hj)) (off j hj)
  rw [sum_congr rfl eq, sum_sub_distrib,sum_sub_distrib,sum_add_distrib,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,p.degrees,p.size] at u
  have sub := sum_le_sum_of_subset_of_nonneg (f:=D A i) p.sub fun j _ _ => dn h i j
  norm_num at u
  linarith only [u,sub,ten_degrees h mx ho ten hi]

omit p in
theorem not_ten : False := by
  obtain ⟨s,r⟩ := ten_four h mx ho ten
  let U := redNeighbors A o
  have pt (x : V) (hx : x ∈ U) :
      2 + (if x ∈ s then (2:ℤ) else 0) ≤ 2*contacts A s x + ∑ j ∈ U, D A x j := by
    have n : 0 ≤ ∑ j ∈ U, D A x j := sum_nonneg fun j _ => dn h x j
    by_cases w : x ∈ s
    · rw [ite_eq_left w]
      have := r.two x w
      omega
    rw [ite_eq_right w]
    have c := cn h s x
    by_cases z : contacts A s x = 0
    · have t : 2 ≤ ∑ j ∈ U, D A x j := zero_row h mx ho ten r hx z
      omega
    omega
  have z := sum_le_sum pt
  have uc : (U.card:ℤ) = 23 := (card_redNeighbors h o).trans ho
  have a : (∑ i ∈ U,contacts A s i) = 24 :=
    (nei_sum h o (contacts A s)).trans (dot_four h mx ho ten r)
  have l : unused A U ≤ 4 := (ten_tight h mx ho ten).1
  have t : U ∩ s = s := inter_eq_right.mpr r.sub
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,a,sum_const,nsmul_eq_mul,uc,← sum_filter,
    filter_mem_eq_inter,t,sum_const,nsmul_eq_mul,r.size] at z
  unfold unused at l
  linarith only [z,l]

omit ten p in
theorem sizes : 11 ≤ (good A o).card ∧ (good A o).card ≤ 17 := by
  have l := size_min h mx ho
  have e : (good A o).card ≠ 10 := not_ten h mx ho
  exact ⟨by omega,size_max h mx ho⟩
end LeapsInBounds.Proofs.BookRamsey719
