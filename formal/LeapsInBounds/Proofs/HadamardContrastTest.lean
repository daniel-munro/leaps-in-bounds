module
public import LeapsInBounds.Proofs.HadamardResidue

/-! Integer certificate for the joint small-support, projection and moment tests. -/
@[expose] public section
namespace LeapsInBounds.Proofs.HadamardContrast
open LeapsInBounds.HadamardMaxdet LeapsInBounds.Proofs.HadamardGap Matrix Finset
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

def budget (n M a d : ℕ) : ℕ :=
  2*n-1 + 4*M + min (4*M) (8*M - 8*d*(a-1))

def margin (M a d s : ℕ) : ℤ :=
  (s:ℤ)*(s-1:ℤ)+8*M-8*d*((a:ℤ)-s)

def thinTest (n M : ℕ) : Prop :=
  2 ≤ n ∧ 3*M < 2*n ∧ M+6 < n ∧
  2*(n:ℤ)-1+8*M < ((n:ℤ)-M-6)^2 ∧ 8*(M:ℤ)+2 < 2*((n:ℤ)-M)^2

def test (n M : ℕ) : Prop :=
  thinTest n M ∧
  ∀ a : Fin (M/3+1), 4 ≤ a.val →
    ∀ d : Fin (M/a.val+1), 3 ≤ d.val →
      let K := Nat.sqrt (budget n M a d)
      (budget n M a d:ℤ) < ((K:ℤ)+1)^2 ∧
      (2 * scaleFactor n a ≤ (a.val:ℤ) * allowance n a K →
        ∀ s : Fin (min d.val (a.val-1)+1), 3 ≤ s.val →
          scaleFactor n a ≤ (s.val:ℤ) * allowance n a K →
          let L := Nat.sqrt (margin M a d s).toNat + 1
          margin M a d s < (L:ℤ)^2 ∧
            ((n:ℤ)-a.val)*(maxC n a d K:ℤ)^2 ≤
              (s.val:ℤ)*((n:ℤ)-a.val*(s.val:ℤ)-L))

instance (n M : ℕ) : Decidable (thinTest n M) := by unfold thinTest; infer_instance
instance (n M : ℕ) : Decidable (test n M) := by unfold test; infer_instance

theorem support_three {n M : ℕ} {A : Mat n} (h : Normal A)
    (ho : defects Aᵀ ≤ defects A) (hc : thinTest n M)
    (he : energy A ≤ 8 * (M:ℤ)) {i : Fin n} (hi : i ∉ regular A) :
    3 ≤ (nbr A i).card := by
  obtain ⟨hn,small,big,k0,ex⟩ := hc
  have hs : energy A < 8 * (n:ℤ) := by omega
  have ha := defect_floor h
  have fc := flat_count h (by omega)
  have ch := charge h hs
  have no_one (j : Fin n) : (nbr A j).card ≠ 1 := by
    intro single
    obtain ⟨k,hk⟩ := one_flat h hs single
    have bound := good_cap (K:=n-M-7) h (by
      have step : ((n-M-7:ℕ):ℤ)+1 = (n:ℤ)-M-6 := by omega
      rw [step]
      omega) k
    have eq := (mem_filter.mp hk).2
    rw [card_reg] at eq
    have sqle := pow_le_pow_left₀ (abs_nonneg _) bound 2
    rw [sq_abs,eq] at sqle
    have strict := pow_lt_pow_left₀
      (show ((n-M-7:ℕ):ℤ)+defects Aᵀ < (n:ℤ)-defects Aᵀ by omega)
      (by positivity) (by decide : (2:ℕ) ≠ 0)
    omega
  have two (j : Fin n) (hj : j ∉ regular A) : 2 ≤ (nbr A j).card := by
    obtain ⟨k,hk⟩ := bad_entry h hj
    have ne : err A j k ≠ 0 := by intro z; rw [z] at hk; norm_num at hk
    have mem : k ∈ nbr A j := mem_filter.mpr ⟨mem_univ _,ne⟩
    have pos := card_pos.mpr ⟨k,mem⟩
    have := no_one j
    omega
  have twoall : 16 * (defects A:ℤ) ≤ energy A := by
    let B := univ \ regular A
    calc
      _ = ∑ _j ∈ B, (16:ℤ) := by rw [sum_const,nsmul_eq_mul,show B.card = _ from card_bad A,mul_comm]
      _ ≤ ∑ j ∈ B, mass A j := by
        apply sum_le_sum
        intro j hj
        have := two j (mem_sdiff.mp hj).2
        have := nbr_mass h j
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => mass_nn h j
  by_contra! lt
  have pr := two_corr h hs (show (nbr A i).card = 2 from by have := two i hi; omega) (by omega)
  have sq := pow_le_pow_left₀ (show 0 ≤ (n:ℤ)-M by omega)
    (show (n:ℤ)-M ≤ (n:ℤ)-2*defects Aᵀ by omega) 2
  omega

theorem oriented {n M : ℕ} {A : Mat n} (h : Normal A)
    (ho : defects Aᵀ ≤ defects A) (hp : 0 < energy A)
    (hc : test n M) : 8 * (M:ℤ) < energy A := by
  by_contra! he
  obtain ⟨t0,tests⟩ := hc
  obtain ⟨hn,small,big,_,_⟩ := (show thinTest n M from t0)
  have hs : energy A < 8*(n:ℤ) := by omega
  have ha := defect_floor h
  have hb : 0 < defects Aᵀ := some_bad (by rw [energy_eq h.sign]; exact hp)
  let B := univ \ regular A
  have hB : B.card = defects A := card_bad A
  obtain ⟨i,hi,hmin⟩ := exists_min_image B (mass A) (card_pos.mp (by omega))
  have hi' := (mem_sdiff.mp hi).2
  let s := (nbr A i).card
  have hpos : 3 ≤ s := support_three h ho t0 he hi'
  have hsize : s+1 ≤ defects A := by
    have hsub : insert i (nbr A i) ⊆ B := insert_subset hi (nbr_subset h i)
    have hnot : i ∉ nbr A i := by simp [nbr,err_diag h.sign]
    have hle := card_le_card hsub
    rwa [card_insert_of_notMem hnot,hB] at hle
  let d := (mass A i).toNat / 8
  have ds : 8 * (s:ℤ) ≤ mass A i := nbr_mass h i
  have hd : mass A i = 8*(d:ℤ) := by
    have := mass_step h i
    unfold d
    omega
  have floorD : ∀ j ∈ univ \ regular A, 8 * (d:ℤ) ≤ mass A j := by
    intro j hj; rw [← hd]; exact hmin j hj
  have da : 8 * (d:ℤ) * defects A ≤ energy A := by
    calc
      _ = ∑ _j ∈ B, 8 * (d:ℤ) := by rw [sum_const,nsmul_eq_mul,hB,mul_comm]
      _ ≤ ∑ j ∈ B, mass A j := sum_le_sum floorD
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => mass_nn h j
  have daN : d * defects A ≤ M := by
    have q : (d:ℤ) * defects A ≤ (M:ℤ) := by linarith
    exact_mod_cast q
  have lim := (Nat.le_div_iff_mul_le (show 0 < defects A by omega)).mpr daN
  have smallA : defects A ≤ M/3 := by
    have := Nat.mul_le_mul_right (defects A) (show 3 ≤ d by omega)
    omega
  have checks := tests ⟨defects A,Nat.lt_succ_of_le smallA⟩ (show 4 ≤ defects A by omega)
    ⟨d,Nat.lt_succ_of_le lim⟩ (show 3 ≤ d by omega)
  let K := Nat.sqrt (budget n M (defects A) d)
  have cap : (budget n M (defects A) d:ℤ) < ((K:ℤ)+1)^2 := checks.1
  have ht (k : Fin n) : total A k^2 < ((K:ℤ)+1)^2 := by
    have res := residual h floorD k
    have hm := mass_half h k
    have tq := fine_cap h k
    have conv : ((8*d*(defects A-1):ℕ):ℤ) = 8*(d:ℤ)*((defects A:ℤ)-1) := by
      rw [Int.natCast_mul,Int.natCast_mul,Int.natCast_sub (by omega)]
      norm_num
    apply lt_of_le_of_lt _ cap
    unfold budget
    omega
  obtain ⟨j,hj⟩ := bad_entry h hi'
  have ne : err A i j ≠ 0 := by intro z; rw [z] at hj; norm_num at hj
  have p2 := pair_cap h hn hs ht hp ne
  have p1 := support_project h hn hs ht hi'
  have mono : allowance n (defects Aᵀ) K ≤ allowance n (defects A) K := by
    have g0 := mul_nonneg (show 0 ≤ (defects A:ℤ)-defects Aᵀ by omega)
      (show 0 ≤ (n:ℤ)+2*K+1 by positivity)
    unfold allowance
    linarith only [g0]
  have dec : scaleFactor n (defects A) ≤ scaleFactor n (defects Aᵀ) :=
    mul_le_mul_of_nonneg_right (by omega) (by omega)
  have proj2 := (mul_le_mul_of_nonneg_left dec (by decide : (0:ℤ) ≤ 2)).trans
    (p2.trans (mul_le_mul_of_nonneg_left mono (Int.natCast_nonneg _)))
  have proj1 := dec.trans (p1.trans (mul_le_mul_of_nonneg_left mono (Int.natCast_nonneg _)))
  have q := checks.2 proj2 ⟨s,Nat.lt_succ_of_le (show s ≤ min d (defects A-1) by omega)⟩ hpos proj1
  let L := Nat.sqrt (margin M (defects A) d s).toNat + 1
  exact cost_test h ho (by omega) hs hd floorD he ht (s:=s) (L:=L) rfl (by omega) q.1 q.2

theorem lower {n M : ℕ} (hn : n % 4 = 1)
    (ns : ∀ z : ℤ, z ^ 2 ≠ 2 * (n:ℤ) - 1) (hc : test n M)
    (A : Mat n) (hA : IsSignMatrix A) : 16 * ((M:ℤ) / 2 + 1) ≤ energy A := by
  have h := switch_normal hn hA
  have hp := pos_energy h (by omega) ns
  have he := energy_eq h.sign
  have bound : 8 * (M:ℤ) < energy (switched A) := by
    rcases le_total (defects (switched A)ᵀ) (defects (switched A)) with h₁|h₁
    · exact oriented h h₁ hp hc
    · rw [← he]
      exact oriented h.swap (by rwa [transpose_transpose]) (by omega) hc
  rw [← switch_energy hA]
  have hd := energy_dvd h
  omega

end LeapsInBounds.Proofs.HadamardContrast
