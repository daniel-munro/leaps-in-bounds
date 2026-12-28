module

public import LeapsInBounds.Statements.HadamardMaxdet
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Excess in the two Gram matrices of a sign matrix

Switch rows and columns so both Gram matrices have entries congruent
to one modulo four. For either Gram matrix G use D = G - (n-1)I - J.
Its contribution to the excess at (i,j) is D(i,j)^2 + 2 D(i,j).
-/
@[expose] public section
namespace LeapsInBounds.Proofs.HadamardGap

open LeapsInBounds.HadamardMaxdet Matrix Finset

set_option maxHeartbeats 900000

variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def corr (A : Mat n) (i j : Fin n) := ∑ k, A i k * A j k
def err (A : Mat n) (i j : Fin n) :=
  corr A i j - (if i = j then (n:ℤ) - 1 else 0) - 1

def cost (A : Mat n) (i j : Fin n) := err A i j ^ 2 + 2 * err A i j
def mass (A : Mat n) (i : Fin n) := ∑ j, cost A i j
def energy (A : Mat n) := ∑ i, mass A i
def regular (A : Mat n) := univ.filter (fun i => mass A i = 0)
def defects (A : Mat n) := n - (regular A).card
def total (A : Mat n) (i : Fin n) := ∑ j, A i j

structure Normal (A : Mat n) : Prop where
  sign : IsSignMatrix A
  row : ∀ i j, 4 ∣ err A i j
  col : ∀ i j, 4 ∣ err Aᵀ i j

theorem transSign {A : Mat n} (h : IsSignMatrix A) : IsSignMatrix Aᵀ :=
  fun i j => h j i

theorem Normal.swap {A : Mat n} (h : Normal A) : Normal Aᵀ :=
  ⟨transSign h.sign, h.col, by rw [transpose_transpose]; exact h.row⟩

theorem sqsign {A : Mat n} (h : IsSignMatrix A) (i j : Fin n) : A i j ^ 2 = 1 := by
  rcases h i j with u | u <;> rw [u] <;> decide

theorem diagonal {A : Mat n} (h : IsSignMatrix A) (i : Fin n) : corr A i i = n := by
  simp only [corr, ← sq, sqsign h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem corr_comm (A : Mat n) (i j : Fin n) : corr A i j = corr A j i := by
  unfold corr
  exact sum_congr rfl fun k _ => mul_comm _ _

theorem err_comm (A : Mat n) (i j : Fin n) : err A i j = err A j i := by
  simp only [err, corr_comm A i j, eq_comm (a:=i) (b:=j)]

theorem err_diag {A : Mat n} (h : IsSignMatrix A) (i : Fin n) : err A i i = 0 := by
  simp [err, diagonal h]

theorem cost_symm (A : Mat n) (i j : Fin n) : cost A i j = cost A j i := by
  rw [cost, cost, err_comm]

theorem cost_diag {A : Mat n} (h : IsSignMatrix A) (i : Fin n) : cost A i i = 0 := by
  simp [cost, err_diag h]

theorem charges {d : ℤ} (h : 4 ∣ d) :
    2 * |d| ≤ d^2 + 2*d ∧ d^2 ≤ 2 * (d^2 + 2*d) ∧
    (d ≠ 0 → 16 ≤ d^2) := by
  rcases h with ⟨k,rfl⟩
  rcases lt_trichotomy k 0 with hk|hk|hk
  · have h₁ : k ≤ -1 := by omega
    rw [abs_of_neg (by omega : 4*k < 0)]
    refine ⟨?_, ?_, fun _ => ?_⟩ <;> nlinarith
  · subst k; simp
  · have h₁ : 1 ≤ k := by omega
    rw [abs_of_pos (by omega : 4*k > 0)]
    refine ⟨?_, ?_, fun _ => ?_⟩ <;> nlinarith

variable {A : Mat n}

theorem cost_nn (h : Normal A) (i j : Fin n) : 0 ≤ cost A i j :=
  le_trans (by positivity) (charges (h.row i j)).1

theorem mass_nn (h : Normal A) (i : Fin n) : 0 ≤ mass A i :=
  sum_nonneg fun j _ => cost_nn h i j

theorem regular_iff (h : Normal A) (i : Fin n) :
    i ∈ regular A ↔ ∀ j, err A i j = 0 := by
  simp only [regular, mem_filter, mem_univ, true_and]
  constructor
  · intro hx j
    have a : cost A i j ≤ mass A i :=
      single_le_sum (f:=cost A i) (fun k _ => cost_nn h i k) (mem_univ j)
    have b : 2 * |err A i j| ≤ cost A i j := (charges (h.row i j)).1
    have := le_trans b a
    rw [hx] at this
    exact abs_nonpos_iff.mp (by omega)
  · intro h0; simp [mass,cost,h0]

theorem bad_entry (h : Normal A) {i : Fin n} (hi : i ∉ regular A) :
    ∃ j, 16 ≤ err A i j ^ 2 := by
  by_contra! h0
  apply hi
  rw [regular_iff h]
  intro j
  by_contra hj
  exact not_le.mpr (h0 j) ((charges (h.row i j)).2.2 hj)

theorem weights (h : Normal A) (i : Fin n) :
    ∑ j, err A i j ^ 2 ≤ 2 * mass A i := by
  rw [mass, Finset.mul_sum]
  exact sum_le_sum fun j _ => (charges (h.row i j)).2.1

theorem weight_floor (h : Normal A) {i : Fin n} (hi : i ∉ regular A) : 8 ≤ mass A i := by
  obtain ⟨j,hj⟩ := bad_entry h hi
  have hx := single_le_sum (s:=univ) (f:=fun u => err A i u ^ 2)
    (fun u _ => sq_nonneg _) (mem_univ j)
  have := weights h i
  omega

theorem card_bad (A : Mat n) : (univ \ regular A).card = defects A := by
  simp [card_sdiff_of_subset (subset_univ _), defects]

theorem card_reg (A : Mat n) : ((regular A).card:ℤ) = n - (defects A:ℤ) := by
  have h := card_le_univ (regular A)
  rw [Fintype.card_fin] at h
  unfold defects
  omega

theorem defect_floor (h : Normal A) : 8 * (defects A:ℤ) ≤ energy A := by
  calc
    _ = ∑ _i ∈ univ \ regular A, (8:ℤ) := by
      rw [sum_const,card_bad,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ i ∈ univ \ regular A, mass A i :=
      sum_le_sum fun _ hi => weight_floor h (mem_sdiff.mp hi).2
    _ ≤ energy A := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => mass_nn h i)

theorem mass_half (h : Normal A) (i : Fin n) : 2 * mass A i ≤ energy A := by
  have hx : mass A i ≤ ∑ k ∈ univ.erase i, mass A k := by
    unfold mass
    rw [← add_sum_erase _ _ (mem_univ i),cost_diag h.sign,zero_add]
    apply sum_le_sum
    intro k _
    rw [cost_symm]
    exact single_le_sum (f:=cost A k) (fun j _ => cost_nn h k j) (mem_univ i)
  unfold energy
  rw [← add_sum_erase _ _ (mem_univ i)]
  omega

theorem corr_sq {A : Mat n} (h : IsSignMatrix A) (i : Fin n) :
    ∑ k, corr A i k ^ 2 = (n:ℤ)^2 + n - 1 + mass A i := by
  have hx (k : Fin n) : corr A i k ^ 2 =
      (if i = k then (n:ℤ)^2 - 1 else 0) + 1 + cost A i k := by
    by_cases e : i = k
    · subst k
      rw [cost_diag h,diagonal h,ite_eq_left rfl]
      ring
    · simp only [cost,err, ite_eq_right e]
      ring
  simp_rw [hx]
  rw [sum_add_distrib,sum_add_distrib]
  simp [mass]
  ring

theorem exchange (A : Mat n) (i : Fin n) :
    ∑ k, corr A i k ^ 2 = ∑ j, ∑ l, A i j * A i l * corr Aᵀ j l := by
  simp only [corr,sq,transpose_apply, Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  ring

theorem trace_exchange (A : Mat n) :
    (∑ i, ∑ k, corr A i k ^ 2) = ∑ j, ∑ l, corr Aᵀ j l ^ 2 := by
  simp_rw [exchange A]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [← Finset.sum_mul, sq]
  rfl

theorem trace_energy (h : IsSignMatrix A) :
    (∑ i, ∑ k, corr A i k ^ 2) = n * ((n:ℤ)^2 + n - 1) + energy A := by
  simp_rw [corr_sq h]
  simp [sum_add_distrib,energy]
  ring

theorem energy_eq (h : IsSignMatrix A) : energy Aᵀ = energy A := by
  have t := trace_exchange A
  rw [trace_energy h, trace_energy (transSign h)] at t
  exact (add_left_cancel t).symm

theorem corr_expand (A : Mat n) (i j : Fin n) :
    corr A i j = (if i = j then (n:ℤ) - 1 else 0) + 1 + err A i j := by
  unfold err
  ring

theorem total_identity (h : IsSignMatrix A) (i : Fin n) :
    total A i ^ 2 = 2 * (n:ℤ) - 1 + mass A i -
      ∑ j, ∑ l, A i j * A i l * err Aᵀ j l := by
  have ht := (corr_sq h i).symm.trans (exchange A i)
  have step (j : Fin n) :
      ∑ l, A i j * A i l * corr Aᵀ j l = ((n:ℤ) - 1) + A i j * total A i +
        ∑ l, A i j * A i l * err Aᵀ j l := by
    simp_rw [corr_expand Aᵀ j, mul_add]
    rw [sum_add_distrib, sum_add_distrib]
    simp only [mul_ite, mul_zero, mul_one, sum_ite_eq,mem_univ,ite_true,
      ← sq, sqsign h, one_mul, total, Finset.mul_sum]
  simp_rw [step] at ht
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_mul] at ht
  unfold total at *
  linarith

theorem total_cap (h : Normal A) (i : Fin n) :
    total A i ^ 2 ≤ 2 * (n:ℤ) - 1 + energy A := by
  have he : -(2 * ∑ j, ∑ l, A i j * A i l * err Aᵀ j l) ≤ energy Aᵀ := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro l _
    have hh := (charges (h.col j l)).1
    have h1 := le_abs_self (err Aᵀ j l)
    have h2 := neg_le_abs (err Aᵀ j l)
    unfold cost
    rcases h.sign i j with hj|hj <;> rcases h.sign i l with hl|hl <;>
      rw [hj,hl] <;> linarith
  rw [energy_eq h.sign] at he
  linarith [total_identity h.sign i, mass_half h i]

theorem pos_energy (h : Normal A) (hn : 0 < n)
    (ns : ∀ z : ℤ, z ^ 2 ≠ 2 * (n:ℤ) - 1) : 0 < energy A := by
  by_contra! he
  have hz {B : Mat n} (hb : Normal B) (he' : energy B ≤ 0) : ∀ i j, err B i j = 0 := by
    intro i
    apply (regular_iff hb i).mp
    simp only [regular, mem_filter, mem_univ, true_and]
    have := mass_half hb i
    have := mass_nn hb i
    omega
  have h₁ := hz h he
  have h₂ := hz h.swap ((energy_eq h.sign).trans_le he)
  let i : Fin n := ⟨0,hn⟩
  apply ns (total A i)
  rw [total_identity h.sign]
  simp [mass,cost,h₁,h₂]

theorem regular_exists (h : Normal A) (hs : energy A < 8 * (n:ℤ)) :
    ∃ i, i ∈ regular A := by
  have h₁ := card_reg A
  have h₂ := defect_floor h
  exact Finset.card_pos.mp (by omega)

theorem association (A : Mat n) (i j : Fin n) :
    (∑ k, corr A i k * A k j) = ∑ l, A i l * corr Aᵀ j l := by
  simp only [corr,transpose_apply,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro k _
  ring

theorem regular_sum (h : Normal A) (i : Fin n) {j : Fin n} (hj : j ∈ regular Aᵀ) :
    (∑ k, err A i k * A k j) = total A i - total Aᵀ j := by
  have a := association A i j
  have b := (regular_iff h.swap j).mp hj
  simp_rw [corr_expand A i, corr_expand Aᵀ j, b] at a
  simp only [add_mul,mul_add,add_zero,one_mul,mul_one,ite_mul,mul_ite,mul_zero,zero_mul,
    sum_add_distrib, sum_ite_eq, mem_univ, ite_true] at a
  simp only [total, transpose_apply]
  linarith

theorem contrast (h : Normal A) (hs : energy A < 8 * (n:ℤ)) (i : Fin n) :
    ∃ c, ∀ j ∈ regular Aᵀ, (∑ k, err A i k * A k j) = c := by
  obtain ⟨u,hu⟩ := regular_exists h hs
  refine ⟨total A i - total A u, ?_⟩
  intro j hj
  have t := regular_sum h u hj
  simp only [(regular_iff h u).mp hu, zero_mul,sum_const_zero] at t
  rw [regular_sum h i hj]
  linarith

theorem good_corr (h : Normal A) {j : Fin n} (hj : j ∈ regular Aᵀ) (l : Fin n) :
    (∑ k, A k j * A k l) = (if j = l then (n:ℤ)-1 else 0) + 1 := by
  have t := corr_expand Aᵀ j l
  rw [(regular_iff h.swap j).mp hj l, add_zero] at t
  exact t

theorem good_cap (h : Normal A) {K : ℕ} (hK : 2 * (n:ℤ) - 1 + energy A < ((K:ℤ)+1)^2)
    (k : Fin n) : |∑ j ∈ regular Aᵀ, A k j| ≤ K + (defects Aᵀ : ℤ) := by
  have ht : |total A k| ≤ (K:ℤ) := by
    have a : total A k ^ 2 < ((K:ℤ)+1)^2 := (total_cap h k).trans_lt hK
    have b : |total A k| < (K:ℤ) + 1 := by
      by_contra! hh
      have hpow := pow_le_pow_left₀ (by positivity) hh 2
      rw [sq_abs] at hpow
      exact not_le.mpr a hpow
    omega
  have hx : |∑ j ∈ univ \ regular Aᵀ, A k j| ≤ (defects Aᵀ : ℤ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hy (j : Fin n) : |A k j| = 1 := by
      rcases h.sign k j with u|u <;> simp [u]
    simp [hy,card_bad]
  have hy : ∑ j ∈ regular Aᵀ, A k j = total A k - ∑ j ∈ univ \ regular Aᵀ, A k j := by
    rw [eq_sub_iff_add_eq,add_comm]
    exact sum_sdiff (subset_univ _)
  rw [hy]
  exact (abs_sub _ _).trans (add_le_add ht hx)

end LeapsInBounds.Proofs.HadamardGap
