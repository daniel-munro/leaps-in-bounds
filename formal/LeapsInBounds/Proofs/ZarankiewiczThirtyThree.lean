module

public import LeapsInBounds.Proofs.ZarankiewiczPairs
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ZarankiewiczThirtyThree

open Finset Zarankiewicz ZarankiewiczPairs
open scoped BigOperators

private abbrev I := Fin 33

private def slackCost (d : ℕ) : ℕ := (d.choose 2 + 21) - 6 * d

private theorem choose_two_mul (d : ℕ) : 2 * d.choose 2 = d * (d - 1) := by
  rw [Nat.choose_two_right]
  rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have : k + k - 1 = 2 * k - 1 := by omega
    rw [show k + k = 2 * k by omega, Nat.mul_assoc 2 k (2 * k - 1),
      Nat.mul_div_cancel_left _ (by omega)]
  · have : 2 * k + 1 - 1 = 2 * k := by omega
    rw [this, Nat.mul_left_comm (2 * k + 1) 2 k, Nat.mul_div_cancel_left _ (by omega)]

private theorem two_mul_slackCost (d : ℕ) :
    2 * slackCost d = (d * (d - 1) + 42) - 12 * d := by
  have h2 := choose_two_mul d
  dsimp [slackCost]
  omega

private theorem slackCost_eq (d : ℕ) :
    d.choose 2 + 21 = 6 * d + slackCost d := by
  have h2 := choose_two_mul d
  have hsq : 12 * d ≤ d * (d - 1) + 42 := by
    rcases d with _ | d
    · omega
    · simp only [Nat.add_sub_cancel]
      zify
      have hpos : (0 : ℤ) ≤ ((d + 1 : ℤ) - 6) * ((d + 1 : ℤ) - 7) := by
        rcases le_or_gt (d + 1 : ℤ) 6 with h | h
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        · exact mul_nonneg (by omega) (by omega)
      nlinarith
  dsimp [slackCost]
  omega

private theorem slackCost_ge_ten {d : ℕ} (hd : 11 ≤ d) : 10 ≤ slackCost d := by
  have h2 := two_mul_slackCost d
  have hsq : 12 * d + 20 ≤ d * (d - 1) + 42 := by
    have hd1 : d = (d - 1) + 1 := by omega
    rw [hd1]
    simp only [Nat.add_sub_cancel]
    zify
    have hge : (10 : ℤ) ≤ ↑(d - 1) := by omega
    nlinarith
  omega

private theorem slackCost_le3_cases {d : ℕ} (hd : d ≤ 5) (hs : slackCost d ≤ 3) :
    d = 4 ∨ d = 5 := by
  have h2 := two_mul_slackCost d
  rcases d with _ | _ | _ | _ | _ | _ | d
  all_goals omega

private theorem transpose_free (M : I → I → Bool) (h : ¬ HasAllOnes 2 M) :
    ¬ HasAllOnes 2 (fun c r => M r c) := by
  rintro ⟨cols, rows, hc, hr, hall⟩
  exact h ⟨rows, cols, hr, hc, fun r hr' c hc' => hall c hc' r hr'⟩

private theorem sum_row_choose_le (M : I → I → Bool) (h : ¬ HasAllOnes 2 M) :
    ∑ r : I, (row M r).card.choose 2 ≤ 528 := by
  let P : Finset (Finset I) := univ.powersetCard 2
  have cap := count_pairs M h P fun p hp => (mem_powersetCard.mp hp).2
  have hP : P.card = 528 := by
    simp [P, card_powersetCard]
    norm_num [Nat.choose_two_right]
  rw [hP] at cap
  have heq : ∀ r : I, (P.filter fun p => p ⊆ row M r).card = (row M r).card.choose 2 := by
    intro r
    have hset : P.filter (fun p => p ⊆ row M r) = (row M r).powersetCard 2 := by
      ext p
      simp only [P, mem_filter, mem_powersetCard]
      exact ⟨fun ⟨⟨_, hc⟩, hsub⟩ => ⟨hsub, hc⟩,
        fun ⟨hsub, hc⟩ => ⟨⟨subset_univ _, hc⟩, hsub⟩⟩
    rw [hset, card_powersetCard]
  simpa [heq] using cap

private theorem sum_col_choose_le (M : I → I → Bool) (h : ¬ HasAllOnes 2 M) :
    ∑ c : I, (degree M c).choose 2 ≤ 528 := by
  have hT := sum_row_choose_le (fun c r => M r c) (transpose_free M h)
  have hdeg : ∀ c : I, (row (fun c r => M r c) c).card = degree M c := by
    intro c
    simp [row, degree]
  simpa [hdeg] using hT

private theorem sum_row_slackCost_le (M : I → I → Bool) (h : ¬ HasAllOnes 2 M)
    (htotal : 203 ≤ ones M) :
    ∑ r : I, slackCost (row M r).card ≤ 3 := by
  have hchoose := sum_row_choose_le M h
  have heq : ∑ r : I, ((row M r).card.choose 2 + 21) =
      ∑ r : I, (6 * (row M r).card + slackCost (row M r).card) :=
    sum_congr rfl fun r _ => slackCost_eq _
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_rows] at heq
  have h21 : (∑ _r : I, 21) = 693 := by simp
  rw [h21] at heq
  linarith only [hchoose, heq, htotal]

private theorem sum_col_slackCost_le (M : I → I → Bool) (h : ¬ HasAllOnes 2 M)
    (htotal : 203 ≤ ones M) :
    ∑ c : I, slackCost (degree M c) ≤ 3 := by
  have hchoose := sum_col_choose_le M h
  have hsum_deg : ∑ c : I, degree M c = ones M := by
    have hrow : ∑ c : I, (row (fun c r => M r c) c).card = ∑ c : I, degree M c :=
      sum_congr rfl fun c _ => by simp [row, degree]
    rw [← hrow, sum_rows]
    simp only [ones, card_filter, Fintype.sum_prod_type]
    exact sum_comm
  have heq : ∑ c : I, ((degree M c).choose 2 + 21) =
      ∑ c : I, (6 * degree M c + slackCost (degree M c)) :=
    sum_congr rfl fun c _ => slackCost_eq _
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hsum_deg] at heq
  have h21 : (∑ _c : I, 21) = 693 := by simp
  rw [h21] at heq
  linarith only [hchoose, heq, htotal]

private theorem two_heavy_rows (M : I → I → Bool) (h : ¬ HasAllOnes 2 M)
    (htotal : 203 ≤ ones M) :
    ∃ r₁ r₂ : I, r₁ ≠ r₂ ∧ 7 ≤ (row M r₁).card ∧ 7 ≤ (row M r₂).card := by
  let H : Finset I := univ.filter fun r : I => 7 ≤ (row M r).card
  have hH2 : 2 ≤ H.card := by
    by_contra! hlt
    have hcases : H.card = 0 ∨ H.card = 1 := by omega
    rcases hcases with h0 | h1
    · have hsmall : ∀ r : I, (row M r).card ≤ 6 := by
        intro r
        by_contra! hr
        have hmem : r ∈ H := mem_filter.mpr ⟨mem_univ r, hr⟩
        rw [Finset.card_eq_zero.mp h0] at hmem
        simp at hmem
      have hcap : ∑ r : I, (row M r).card ≤ ∑ _r : I, 6 := sum_le_sum fun r _ => hsmall r
      rw [sum_rows] at hcap
      have h198 : (∑ _r : I, 6) = 198 := by simp
      linarith only [htotal, hcap, h198]
    · obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp h1
      have hrest : ∀ r ∈ univ.erase r₀, (row M r).card ≤ 6 := by
        intro r hr
        by_contra! h7
        have hmem : r ∈ H := mem_filter.mpr ⟨mem_univ r, h7⟩
        rw [hr₀, mem_singleton] at hmem
        exact (mem_erase.mp hr).1 hmem
      have hsplit : (∑ r ∈ univ.erase r₀, (row M r).card) + (row M r₀).card = ones M := by
        rw [← sum_rows M]
        exact sum_erase_add univ (fun r => (row M r).card) (mem_univ r₀)
      have hrest_sum : ∑ r ∈ univ.erase r₀, (row M r).card ≤ 192 := by
        calc ∑ r ∈ univ.erase r₀, (row M r).card
            ≤ ∑ _r ∈ univ.erase r₀, 6 := sum_le_sum fun r hr => hrest r hr
          _ = 192 := by simp [card_erase_of_mem]
      have hr₀_ge : 11 ≤ (row M r₀).card := by linarith only [hsplit, hrest_sum, htotal]
      have hslack_r₀ : 10 ≤ slackCost (row M r₀).card := slackCost_ge_ten hr₀_ge
      have hslack_sum := sum_row_slackCost_le M h htotal
      have hle_sum : slackCost (row M r₀).card ≤ ∑ r : I, slackCost (row M r).card :=
        single_le_sum (f := fun r : I => slackCost (row M r).card) (fun _ _ => Nat.zero_le _) (mem_univ r₀)
      linarith only [hslack_r₀, hslack_sum, hle_sum]
  obtain ⟨H₂, hH₂sub, hH₂card⟩ := exists_subset_card_eq hH2
  obtain ⟨r₁, r₂, hne, hEq⟩ := Finset.card_eq_two.mp hH₂card
  have hr₁ : r₁ ∈ H := hH₂sub (by rw [hEq]; simp)
  have hr₂ : r₂ ∈ H := hH₂sub (by rw [hEq]; simp)
  exact ⟨r₁, r₂, hne, (mem_filter.mp hr₁).2, (mem_filter.mp hr₂).2⟩

private theorem heavy_row_deficit (M : I → I → Bool) (h : ¬ HasAllOnes 2 M)
    {r : I} (hr : 7 ≤ (row M r).card) :
    3 ≤ ∑ c ∈ (row M r).filter (fun c => degree M c ≤ 5), (6 - degree M c) := by
  have hcap := neighborhood_capacity M h (Subset.refl (row M r))
  set P := row M r
  set P₅ := P.filter (fun c => degree M c ≤ 5)
  set P₆ := P.filter (fun c => ¬ degree M c ≤ 5)
  have hpart : P = P₅ ∪ P₆ := by
    ext x
    simp only [P₅, P₆, mem_union, mem_filter]
    tauto
  have hdisj : Disjoint P₅ P₆ := disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hdeg_split : ∑ c ∈ P, degree M c = (∑ c ∈ P₅, degree M c) + ∑ c ∈ P₆, degree M c := by
    conv_lhs => rw [hpart]
    exact sum_union hdisj
  have hcard_split : P.card = P₅.card + P₆.card := by
    conv_lhs => rw [hpart]
    exact card_union_of_disjoint hdisj
  have hP₆ : 6 * P₆.card ≤ ∑ c ∈ P₆, degree M c := by
    calc 6 * P₆.card = ∑ _c ∈ P₆, 6 := by simp [Nat.mul_comm]
      _ ≤ ∑ c ∈ P₆, degree M c := sum_le_sum fun c hc => by
          have := (mem_filter.mp hc).2
          omega
  have hP₅ : ∑ c ∈ P₅, (degree M c + (6 - degree M c)) = 6 * P₅.card := by
    calc ∑ c ∈ P₅, (degree M c + (6 - degree M c))
        = ∑ _c ∈ P₅, 6 := sum_congr rfl fun c hc => by
            have := (mem_filter.mp hc).2
            omega
      _ = 6 * P₅.card := by simp [Nat.mul_comm]
  rw [sum_add_distrib] at hP₅
  linarith only [hr, hcap, hdeg_split, hcard_split, hP₆, hP₅]

/-- No 33 by 33 rectangle-free matrix has 203 ones. -/
public theorem upper : UpperBound 33 2 202 := by
  intro M h
  by_contra! htotal
  obtain ⟨r₁, r₂, hne, hr₁, hr₂⟩ := two_heavy_rows M h htotal
  have hslack := sum_col_slackCost_le M h htotal
  set S : Finset I := univ.filter fun c : I => degree M c ≤ 5
  have hS_cases : ∀ c ∈ S, degree M c = 4 ∨ degree M c = 5 := by
    intro c hc
    have hle : slackCost (degree M c) ≤ ∑ x : I, slackCost (degree M x) :=
      single_le_sum (f := fun x : I => slackCost (degree M x)) (fun _ _ => Nat.zero_le _) (mem_univ c)
    exact slackCost_le3_cases (mem_filter.mp hc).2 (hle.trans hslack)
  have hno4 : ∀ c ∈ S, degree M c = 5 := by
    intro c hc
    rcases hS_cases c hc with h4 | h5
    · have h4_cost : slackCost (degree M c) = 3 := by
        rw [h4]; dsimp [slackCost]; decide
      have hother : ∀ c' ∈ S, c' ≠ c → False := by
        intro c' hc' hne'
        have hc'_le : 1 ≤ slackCost (degree M c') := by
          rcases hS_cases c' hc' with h4' | h5' <;> [rw [h4']; rw [h5']] <;>
            (dsimp [slackCost]; decide)
        have hsum2 : slackCost (degree M c) + slackCost (degree M c') ≤
            ∑ x : I, slackCost (degree M x) := by
          have hsub : ({c, c'} : Finset I) ⊆ univ := subset_univ _
          have hle : ∑ x ∈ ({c, c'} : Finset I), slackCost (degree M x) ≤ ∑ x : I, slackCost (degree M x) := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
          rw [sum_pair hne'.symm] at hle
          exact hle
        linarith only [h4_cost, hc'_le, hsum2, hslack]
      have hS_eq : S = {c} := by
        ext c'
        simp only [mem_singleton]
        constructor
        · intro hc'
          by_contra hne'
          exact hother c' hc' hne'
        · rintro rfl; exact hc
      have hdef := heavy_row_deficit M h hr₁
      have hsub : (row M r₁).filter (fun x => degree M x ≤ 5) ⊆ S := by
        intro x hx
        exact mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
      have hsum_le : ∑ x ∈ (row M r₁).filter (fun x => degree M x ≤ 5), (6 - degree M x) ≤
          ∑ x ∈ S, (6 - degree M x) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      rw [hS_eq, sum_singleton, h4] at hsum_le
      linarith only [hdef, hsum_le]
    · exact h5
  have hS_card : S.card ≤ 3 := by
    calc S.card = ∑ _c ∈ S, 1 := by simp
      _ = ∑ c ∈ S, slackCost (degree M c) := by
          refine sum_congr rfl fun c hc => ?_
          rw [hno4 c hc]
          dsimp [slackCost]; decide
      _ ≤ ∑ c : I, slackCost (degree M c) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Nat.zero_le _)
      _ ≤ 3 := hslack
  have hsub_both : ∀ {r : I}, 7 ≤ (row M r).card → S ⊆ row M r := by
    intro r hr
    set P₅ := (row M r).filter (fun c => degree M c ≤ 5)
    have hP₅_sub_S : P₅ ⊆ S := fun c hc => mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2⟩
    have hdef := heavy_row_deficit M h hr
    have hP₅_card : P₅.card = ∑ c ∈ P₅, (6 - degree M c) := by
      calc P₅.card = ∑ _c ∈ P₅, 1 := by simp
        _ = ∑ c ∈ P₅, (6 - degree M c) := by
            refine sum_congr rfl fun c hc => ?_
            rw [hno4 c (hP₅_sub_S hc)]
    change 3 ≤ ∑ c ∈ P₅, (6 - degree M c) at hdef
    have hP₅_eq_S : P₅ = S := eq_of_subset_of_card_le hP₅_sub_S (by linarith only [hdef, hP₅_card, hS_card])
    intro c hc
    rw [← hP₅_eq_S] at hc
    exact (mem_filter.mp hc).1
  have hS_sub₁ : S ⊆ row M r₁ := hsub_both hr₁
  have hS_sub₂ : S ⊆ row M r₂ := hsub_both hr₂
  have hS_ge2 : 2 ≤ S.card := by
    have hdef := heavy_row_deficit M h hr₁
    have hP₅_sub_S : (row M r₁).filter (fun c => degree M c ≤ 5) ⊆ S :=
      fun c hc => mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2⟩
    have hle : ∑ c ∈ (row M r₁).filter (fun c => degree M c ≤ 5), (6 - degree M c) ≤
        ∑ c ∈ S, (6 - degree M c) :=
      sum_le_sum_of_subset_of_nonneg hP₅_sub_S (fun _ _ _ => Nat.zero_le _)
    have hS_eq_card : ∑ c ∈ S, (6 - degree M c) = S.card := by
      calc ∑ c ∈ S, (6 - degree M c) = ∑ _c ∈ S, 1 := by
            refine sum_congr rfl fun c hc => by rw [hno4 c hc]
        _ = S.card := by simp
    linarith only [hdef, hle, hS_eq_card]
  obtain ⟨p, hpS, hpcard⟩ := exists_subset_card_eq hS_ge2
  have hcom := common_rows M h p hpcard
  have h2_rows : ({r₁, r₂} : Finset I) ⊆ univ.filter fun r => p ⊆ row M r := by
    intro r hr
    refine mem_filter.mpr ⟨mem_univ r, ?_⟩
    rcases mem_insert.mp hr with rfl | hr'
    · exact hpS.trans hS_sub₁
    · rw [mem_singleton.mp hr']
      exact hpS.trans hS_sub₂
  have hle_card := card_le_card h2_rows
  rw [card_pair hne] at hle_card
  linarith only [hcom, hle_card]

end LeapsInBounds.Proofs.ZarankiewiczThirtyThree
