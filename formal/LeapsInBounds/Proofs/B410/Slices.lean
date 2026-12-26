module
public import LeapsInBounds.Proofs.B410.Slices10
public import LeapsInBounds.Proofs.B410.Slices4
public import LeapsInBounds.Proofs.B410.Slices5
public import LeapsInBounds.Proofs.B410.Slices6
public import LeapsInBounds.Proofs.B410.Slices8

@[expose] public section

namespace LeapsInBounds.Proofs.B410

section
open Finset Generate Catalog Lanes

theorem profiles12 (a b c : ℕ) (ab : a ≤ b) (bc : b ≤ c) (top : c ≤ 12)
    (lo : 30 ≤ a+b+c) (even : Even (a+b+c)) (twos : b ≤ a+3) (zeros : 11 ≤ c) :
    ∃ n seed, 0 < n ∧ ∀ z < n, slice12 a b c n seed z = true := by
  obtain ⟨k,hk⟩ := even
  have code : 169*a + 13*b + c = 1494 ∨
      169*a + 13*b + c = 1506 ∨
      169*a + 13*b + c = 1650 ∨
      169*a + 13*b + c = 1662 ∨
      169*a + 13*b + c = 1676 ∨
      169*a + 13*b + c = 1832 ∨
      169*a + 13*b + c = 1844 ∨
      169*a + 13*b + c = 1858 ∨
      169*a + 13*b + c = 2014 ∨
      169*a + 13*b + c = 2196 := by
    have low : 15 ≤ k := by omega
    have high : k ≤ 18 := by omega
    interval_cases k <;> interval_cases c <;> omega
  rcases code with h | h | h | h | h | h | h | h | h | h
  · obtain ⟨rfl,rfl,rfl⟩ : a = 8 ∧ b = 10 ∧ c = 12 := by omega
    exact ⟨21,36842030,by decide,scan0_21⟩
  · obtain ⟨rfl,rfl,rfl⟩ : a = 8 ∧ b = 11 ∧ c = 11 := by omega
    exact ⟨6,556340470,by decide,scan1_6⟩
  · obtain ⟨rfl,rfl,rfl⟩ : a = 9 ∧ b = 9 ∧ c = 12 := by omega
    exact ⟨2,219151484,by decide,scan2_2⟩
  · obtain ⟨rfl,rfl,rfl⟩ : a = 9 ∧ b = 10 ∧ c = 11 := by omega
    exact ⟨1,1,by decide,scan3_1⟩
  · obtain ⟨rfl,rfl,rfl⟩ : a = 9 ∧ b = 11 ∧ c = 12 := by omega
    exact ⟨8,472780152,by decide,scan4_8⟩
  · obtain ⟨rfl,rfl,rfl⟩ : a = 10 ∧ b = 10 ∧ c = 12 := by omega
    exact ⟨1,1,by decide,scan5_1⟩
  · obtain ⟨rfl,rfl,rfl⟩ : a = 10 ∧ b = 11 ∧ c = 11 := by omega
    exact ⟨1,1,by decide,scan6_1⟩
  · obtain ⟨rfl,rfl,rfl⟩ : a = 10 ∧ b = 12 ∧ c = 12 := by omega
    exact ⟨5,232587803,by decide,scan7_5⟩
  · obtain ⟨rfl,rfl,rfl⟩ : a = 11 ∧ b = 11 ∧ c = 12 := by omega
    exact ⟨1,1,by decide,scan8_1⟩
  · obtain ⟨rfl,rfl,rfl⟩ : a = 12 ∧ b = 12 ∧ c = 12 := by omega
    exact ⟨2,342805116,by decide,scan9_2⟩

theorem residual12 {A : M} (h : Avoid A) {u} (du : deg A u = 12) :
    ∃ i < 8, ∃ t : Root A 12 u, full t = graph12 i := by
  let R := redSet A u
  have cr : R.card = 12 := by exact_mod_cast (redSet_card h u).trans du
  obtain ⟨e,hs⟩ := Order.sorted A cr
  let t : Root A 12 u := ⟨h,fun v => (max12 h v).trans du.ge,du,e⟩
  let q := common A u
  let cnt (k : ℤ) := (R.filter fun i => k ≤ q i).card
  have cq (i) (mi : i ∈ R) : 0 ≤ q i ∧ q i ≤ 3 :=
    ⟨by rw [show q i = common A u i from rfl,← card_redCommon h]; omega,
      h.red_cap _ _ (mem_filter.mp mi).2⟩
  have mono {k l} (kl : l ≤ k) : cnt k ≤ cnt l :=
    card_le_card fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,kl.trans (mem_filter.mp hi).2⟩
  have cut (j) (hj : j < 12) (k) : j < cnt k ↔ k ≤ q (e.atV j) := by
    have sort (i l) (il : i < l) (hl : l < 12) : q (e.atV l) ≤ q (e.atV i) := by
      have := hs.degree i l il hl
      unfold R at this
      rwa [red_sum h,red_sum h] at this
    have num : (cnt k : ℤ) = ∑ i ∈ range 12, if k ≤ q (e.atV i) then (1 : ℤ) else 0 := by
      rw [← e.sum (fun v => if k ≤ q v then (1 : ℤ) else 0),← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at num
    have eq := Int.ofNat_inj.mp num
    rw [eq]
    constructor
    · intro big
      by_contra ng
      have sub : ((range 12).filter fun i => k ≤ q (e.atV i)) ⊆ range j := by
        intro i mi
        obtain ⟨hi,le⟩ := mem_filter.mp mi
        rw [mem_range] at hi ⊢
        rcases lt_trichotomy i j with ij | rfl | ji
        · exact ij
        · exact (ng le).elim
        exact (ng (le.trans (sort j i ji hi))).elim
      have := card_le_card sub
      rw [card_range] at this
      omega
    intro le
    have sub : range (j+1) ⊆ (range 12).filter fun i => k ≤ q (e.atV i) := by
      intro i mi
      rw [mem_range] at mi
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ mi) with ij | rfl
      · exact le.trans (sort i j ij hj)
      exact le
    have := card_le_card sub
    rw [card_range] at this
    omega
  have count (k) : (cnt k : ℤ) = ∑ i ∈ R, if k ≤ q i then (1 : ℤ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have eq : ((cnt 3 + cnt 2 + cnt 1 : ℕ) : ℤ) = ∑ v ∈ R, toSet A R v := by
    push_cast
    rw [count,count,count,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i mi
    have := cq i mi
    change _ = toSet A (redSet A u) i
    rw [red_sum h]
    unfold q at *
    split_ifs <;> omega
  have lo : 30 ≤ cnt 3 + cnt 2 + cnt 1 := by
    exact_mod_cast (show (30 : ℤ) ≤ ↑(cnt 3 + cnt 2 + cnt 1) from (fifteen12 h du).trans_eq eq.symm)
  obtain ⟨k,hk⟩ := handshake_sub h R
  have par : Even (cnt 3 + cnt 2 + cnt 1) := by
    have hh := eq.trans hk
    exact ⟨k.toNat,by omega⟩
  have two : cnt 2 ≤ cnt 3 + 3 := by
    have e2 : (cnt 2 : ℤ) - cnt 3 = (layer A u 2).card := by
      rw [count,count,← sum_sub_distrib,layer,card_filter]
      push_cast
      apply sum_congr rfl
      intro i _
      unfold q
      split_ifs <;> omega
    have := at_most_three_twos h du
    omega
  have zero : 11 ≤ cnt 1 := by
    have e0 : 12 - (cnt 1 : ℤ) = ∑ i ∈ R, if q i = 0 then (1 : ℤ) else 0 := by
      rw [count,show (12 : ℤ) = ∑ _i ∈ R, (1 : ℤ) by rw [sum_const,nsmul_eq_mul,cr]; decide,
        ← sum_sub_distrib]
      apply sum_congr rfl
      intro i mi
      have := cq i mi
      split_ifs <;> omega
    have he : ∑ i ∈ R, (if q i = 0 then (1 : ℤ) else 0) ≤ 1 := isolated_bound h du
    omega
  obtain ⟨n,seed,hn,ok⟩ := profiles12 (cnt 3) (cnt 2) (cnt 1) (mono (by decide)) (mono (by decide))
    ((card_filter_le _ _).trans cr.le) lo par two zero
  apply sieve12 t
  apply scan_complete t hn hs _ ok
  intro j hj
  have size := rem_size t hj
  rw [red_sum h] at size
  change (remDeg t 12 j : ℤ) = q (e.atV j) at size
  have := cq (e.atV j) (e.mem hj)
  unfold shape12
  simp only [cut j hj]
  split_ifs <;> omega
