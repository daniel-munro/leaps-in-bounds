module
public import LeapsInBounds.Proofs.HadamardGapCertificate

/-!
# Small error supports in switched sign matrices
Bound the number of rows constant on the regular columns by the squared
length of their column sum. Charge the neighbors of mass-eight rows to
these constant rows. Two-term error rows force proportional restrictions.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.HadamardContrast
open LeapsInBounds.HadamardMaxdet LeapsInBounds.Proofs.HadamardGap Matrix Finset
set_option maxHeartbeats 1800000
variable {n : ℕ} {A : Mat n}

theorem mass_step (h : Normal A) (i : Fin n) : 8 ∣ mass A i :=
  Finset.dvd_sum fun j _ => cost_dvd h i j

theorem cost_floor (h : Normal A) {i k : Fin n} (e : err A i k ≠ 0) :
    8 ≤ cost A i k := by
  have a := (charges (h.row i k)).2.1
  have b := (charges (h.row i k)).2.2 e
  unfold cost
  omega

theorem leaf (h : Normal A) {i k : Fin n} (hi : mass A i = 8)
    (e : err A i k ≠ 0) :
    err A i k = -4 ∧ ∀ l, l ≠ k → err A i l = 0 := by
  have lo := cost_floor h e
  have a : cost A i k + ∑ j ∈ univ.erase k, cost A i j = 8 :=
    (add_sum_erase univ _ (mem_univ k)).trans hi
  have b : 0 ≤ ∑ j ∈ univ.erase k, cost A i j :=
    sum_nonneg fun j _ => cost_nn h i j
  constructor
  · have c : err A i k ^ 2 ≤ 16 := by
      have z := (charges (h.row i k)).2.1
      unfold cost at lo a b
      omega
    have d := (charges (h.row i k)).2.2 e
    unfold cost at a b lo
    omega
  · intro l hl
    by_contra hl'
    have hlk := cost_floor h hl'
    have le := single_le_sum (s:=univ.erase k) (f:=cost A i) (fun j _ => cost_nn h i j)
      (mem_erase.mpr ⟨hl, mem_univ l⟩)
    omega

theorem leaf_neighbor (h : Normal A) (hs : energy A < 8 * (n:ℤ))
    {i k : Fin n} (hi : mass A i = 8) (e : err A i k ≠ 0)
    {u v : Fin n} (hu : u ∈ regular Aᵀ) (hv : v ∈ regular Aᵀ) :
    A k u = A k v := by
  obtain ⟨d,other⟩ := leaf h hi e
  obtain ⟨c,hc⟩ := contrast h hs i
  have f (j : Fin n) (hj : j ∈ regular Aᵀ) : -4 * A k j = c := by
    have eq := hc j hj
    rw [sum_eq_single_of_mem k (mem_univ k) (fun l _ hl => by
      rw [other l hl,zero_mul]),d] at eq
    exact eq
  have hu' := f u hu
  have hv' := f v hv
  omega

def nbr (A : Mat n) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun j => err A i j ≠ 0

theorem nbr_subset (h : Normal A) (i : Fin n) : nbr A i ⊆ univ \ regular A := by
  intro j hj
  refine mem_sdiff.mpr ⟨mem_univ _,fun hn => (mem_filter.mp hj).2 ?_⟩
  rw [err_comm]
  exact (regular_iff h j).mp hn i

theorem nbr_mass (h : Normal A) (i : Fin n) : 8 * ((nbr A i).card:ℤ) ≤ mass A i := by
  calc
    _ = ∑ _j ∈ nbr A i, (8:ℤ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ j ∈ nbr A i, cost A i j :=
      sum_le_sum fun _ hj => cost_floor h (mem_filter.mp hj).2
    _ ≤ mass A i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => cost_nn h i j)

def flat (A : Mat n) : Finset (Fin n) :=
  univ.filter fun k => (∑ j ∈ regular Aᵀ, A k j)^2 = ((regular Aᵀ).card:ℤ)^2

theorem flat_mem (h : Normal A) (hs : energy A < 8 * (n:ℤ))
    {k : Fin n} (hk : ∀ u ∈ regular Aᵀ, ∀ v ∈ regular Aᵀ, A k u = A k v) :
    k ∈ flat A := by
  obtain ⟨v,hv⟩ := regular_exists h.swap (by rw [energy_eq h.sign]; exact hs)
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [sum_congr rfl (show ∀ u ∈ regular Aᵀ, A k u = A k v from fun u hu => hk u hu v hv),
    sum_const,nsmul_eq_mul,mul_pow,sqsign h.sign,mul_one]

theorem flat_count (h : Normal A) (few : 3 * defects Aᵀ < 2 * n) :
    (flat A).card ≤ 3 := by
  let S := regular Aᵀ
  let g : ℤ := S.card
  let a (i : Fin n) := ∑ j ∈ S, A i j
  have gs : g = (n:ℤ) - defects Aᵀ := card_reg _
  have ss : ∑ i, a i ^ 2 = g * ((n:ℤ)-1+g) := by
    have expand (i : Fin n) : a i ^ 2 = ∑ j ∈ S, ∑ l ∈ S, A i j * A i l := by
      simp only [a,sq,Finset.sum_mul,Finset.mul_sum]
      rw [sum_comm]
    simp_rw [expand]
    rw [sum_comm]
    calc
      _ = ∑ _j ∈ S, ((n:ℤ)-1+g) := by
        apply sum_congr rfl
        intro j hj
        rw [sum_comm]
        simp_rw [good_corr h hj]
        simp only [sum_add_distrib,sum_ite_eq,hj,ite_true,sum_const,nsmul_eq_mul,mul_one,g]
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have le : ((flat A).card:ℤ) * g^2 ≤ g * ((n:ℤ)-1+g) := by
    rw [← ss, ← nsmul_eq_mul, ← sum_const]
    refine le_trans (b:=∑ i ∈ flat A, a i^2) ?_
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _))
    exact le_of_eq (sum_congr rfl (fun i hi => (mem_filter.mp hi).2.symm))
  have pos : 0 < g := by omega
  have step : ((flat A).card:ℤ) * g ≤ (n:ℤ)-1+g := by
    apply le_of_mul_le_mul_right _ pos
    convert le using 1 <;> ring
  by_contra! h4
  have too := mul_le_mul_of_nonneg_right (show (4:ℤ) ≤ (flat A).card by omega) pos.le
  omega

theorem charge (h : Normal A) (hs : energy A < 8 * (n:ℤ)) :
    16 * ((defects A:ℤ)-(flat A).card) ≤ energy A := by
  let B := univ \ regular A
  let F := flat A
  have pay (i : Fin n) (hi : i ∈ B \ F) :
      16 ≤ mass A i + ∑ k ∈ F, cost A i k := by
    have ll := weight_floor h (mem_sdiff.mp (mem_sdiff.mp hi).1).2
    have dvd := mass_step h i
    have pos : 0 ≤ ∑ k ∈ F, cost A i k := sum_nonneg fun k _ => cost_nn h i k
    by_cases hl : mass A i = 8
    · obtain ⟨k,hk⟩ := bad_entry h (mem_sdiff.mp (mem_sdiff.mp hi).1).2
      have ne : err A i k ≠ 0 := by intro z; rw [z] at hk; norm_num at hk
      have mem : k ∈ F := flat_mem h hs fun u hu v hv => leaf_neighbor h hs hl ne hu hv
      have le := single_le_sum (s:=F) (f:=cost A i) (fun k _ => cost_nn h i k) mem
      have := cost_floor h ne
      omega
    · omega
  have collect : (∑ i ∈ B \ F, ∑ k ∈ F, cost A i k) ≤ ∑ k ∈ F, mass A k := by
    rw [sum_comm]
    apply sum_le_sum
    intro k _
    simp_rw [cost_symm A _ k]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => cost_nn h k i)
  have rest : (∑ i ∈ B \ F, mass A i) ≤ ∑ i ∈ univ \ F, mass A i :=
    sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩) (fun i _ _ => mass_nn h i)
  have count := sum_le_sum pay
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at count
  have allm := sum_sdiff (f:=mass A) (subset_univ F)
  have size : B.card ≤ (B \ F).card + F.card := card_le_card_sdiff_add_card
  have bb : B.card = defects A := card_bad A
  change 16 * ((defects A:ℤ)-F.card) ≤ ∑ i, mass A i
  omega

theorem one_flat (h : Normal A) (hs : energy A < 8*(n:ℤ))
    {i : Fin n} (hi : (nbr A i).card = 1) : (flat A).Nonempty := by
  obtain ⟨k,hk⟩ := card_eq_one.mp hi
  have ne : err A i k ≠ 0 := (mem_filter.mp (show k ∈ nbr A i by simp [hk])).2
  obtain ⟨c,hc⟩ := contrast h hs i
  have line (j : Fin n) (hj : j ∈ regular Aᵀ) : err A i k * A k j = c := by
    have eq := hc j hj
    rw [sum_eq_single_of_mem k (mem_univ k) (fun l _ hl => by
      have z : err A i l = 0 := by
        by_contra e
        have hmem : l ∈ nbr A i := mem_filter.mpr ⟨mem_univ _,e⟩
        exact hl (mem_singleton.mp (hk ▸ hmem))
      rw [z,zero_mul])] at eq
    exact eq
  exact ⟨k,flat_mem h hs fun u hu v hv => mul_left_cancel₀ ne
    ((line u hu).trans (line v hv).symm)⟩

theorem two_corr (h : Normal A) (hs : energy A < 8*(n:ℤ))
    {i : Fin n} (hi : (nbr A i).card = 2) (few : 2*defects Aᵀ < n) :
    2 * ((n:ℤ)-2*defects Aᵀ)^2 ≤ energy A + 2 := by
  obtain ⟨k,l,ne,hkl⟩ := card_eq_two.mp hi
  have hk : err A i k ≠ 0 := (mem_filter.mp (show k ∈ nbr A i by simp [hkl])).2
  have hl : err A i l ≠ 0 := (mem_filter.mp (show l ∈ nbr A i by simp [hkl])).2
  obtain ⟨c,hc⟩ := contrast h hs i
  have line (j : Fin n) (hj : j ∈ regular Aᵀ) :
      err A i k * A k j + err A i l * A l j = c := by
    rw [← hc j hj,← sum_pair ne (f:=fun m => err A i m * A m j)]
    apply sum_subset (subset_univ _)
    intro m _ hm
    have hz : err A i m = 0 := by
      by_contra e
      exact hm (hkl ▸ (show m ∈ nbr A i from mem_filter.mpr ⟨mem_univ _,e⟩))
    rw [hz,zero_mul]
  have prod (j : Fin n) (hj : j ∈ regular Aᵀ) :
      (2 * err A i k * err A i l) * (A k j * A l j) =
      c^2 - err A i k ^ 2 - err A i l ^ 2 := by
    rw [← line j hj,add_sq,mul_pow,mul_pow,sqsign h.sign k j,sqsign h.sign l j]
    ring
  obtain ⟨u,hu⟩ := regular_exists h.swap (by rw [energy_eq h.sign]; exact hs)
  have t : (∑ j ∈ regular Aᵀ, A k j * A l j) =
      ((regular Aᵀ).card:ℤ) * (A k u * A l u) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun j hj => mul_left_cancel₀
      (mul_ne_zero (mul_ne_zero (by decide : (2:ℤ) ≠ 0) hk) hl)
      ((prod j hj).trans (prod u hu).symm)
  have rest : |∑ j ∈ univ \ regular Aᵀ, A k j * A l j| ≤ (defects Aᵀ:ℤ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have one (j : Fin n) : |A k j * A l j| = 1 := by
      rcases h.sign k j with hx|hx <;> rcases h.sign l j with hy|hy <;> simp [hx,hy]
    simp [one,card_bad]
  have eq : (∑ j ∈ univ \ regular Aᵀ, A k j * A l j) +
      (∑ j ∈ regular Aᵀ, A k j * A l j) = corr A k l :=
    sum_sdiff (subset_univ _)
  rw [t,card_reg] at eq
  have bound : (n:ℤ)-2*defects Aᵀ ≤ |corr A k l| := by
    have h1 := le_abs_self (corr A k l)
    have h2 := neg_le_abs (corr A k l)
    obtain ⟨hr,hr'⟩ := abs_le.mp rest
    rcases h.sign k u with hx|hx <;> rcases h.sign l u with hy|hy <;>
      simp only [hx,hy,mul_one,mul_neg,neg_neg] at eq <;> omega
  have step := pow_le_pow_left₀ (by omega : 0 ≤ (n:ℤ)-2*defects Aᵀ) bound 2
  rw [sq_abs] at step
  have co : corr A k l ^ 2 = cost A k l + 1 := by
    unfold cost err
    rw [ite_eq_right ne]
    ring
  have le : cost A k l ≤ mass A k :=
    single_le_sum (s:=univ) (f:=cost A k) (fun j _ => cost_nn h k j) (mem_univ l)
  have := mass_half h k
  omega

end LeapsInBounds.Proofs.HadamardContrast
