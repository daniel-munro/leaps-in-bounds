module

public import LeapsInBounds.Proofs.HeilbronnRationalAngle
public import LeapsInBounds.Proofs.HeilbronnSquareAffineBounds

/-!
# Upper bounds from the rational swept angle

This file uses the hull inequalities proved in `HeilbronnSquareAffineBounds`. For small hulls, triangulation suffices.
For large hulls, the unweighted ear bound suffices. For each intermediate
integer hull size we supply two rational parameters and apply the rational
angle bound. No quadrature or floating point computation is needed to check
the inequalities.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.HeilbronnRationalSquare

open LeapsInBounds.Proofs.HeilbronnRationalAngle

private theorem area_nonneg {n k : ℕ} (h : 3 ≤ k) (hk : k ≤ n) :
    (0 : ℝ) ≤ ((2*n-k-2 : ℕ) : ℝ) - k * (683 / 8192) := by
  have hh : (k : ℝ) ≤ 3 * ((2*n-k-2 : ℕ) : ℝ) := by
    exact_mod_cast (show k ≤ 3 * (2*n-k-2) by omega)
  linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem small {n k : ℕ} {B : ℝ} (r : ℕ) (hk : k ≤ r) (hb : 0 ≤ B)
    (h : 1 ≤ ((2*n-r-2 : ℕ) : ℝ) * B) : 1 ≤ ((2*n-k-2 : ℕ) : ℝ) * B := by
  have hh : ((2*n-r-2 : ℕ) : ℝ) ≤ ((2*n-k-2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2*n-r-2 ≤ 2*n-k-2 by omega)
  exact h.trans (mul_le_mul_of_nonneg_right hh hb)

private theorem large {k : ℕ} {B c : ℝ} (r : ℕ) (hk : r ≤ k) (hb : 0 ≤ B)
    (h : c ≤ B * (r : ℝ)^3) : c ≤ B * (k : ℝ)^3 := by
  have hh : (r : ℝ) ≤ k := by exact_mod_cast hk
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 3) hb)

private theorem sq {n k : ℕ} {B : ℝ} (θ κ : ℝ) (ht : 0 ≤ θ) (hp : 0 < κ)
    (hε : 0 ≤ ((2*n-k-2 : ℕ) : ℝ) - k * (683 / 8192))
    (h : 4 * ((4/(4+θ)) * P (4/(4+θ)) / Q (4/(4+θ))) *
        (4 + θ * (2 + 4*κ^2/3 - (((2*n-k-2 : ℕ) : ℝ) - k * (683 / 8192)) * (2*B)) / (2*κ))^2 ≤
        2 * B * (k : ℝ)^3) : HeilbronnSquareAffineBounds.Cert n k B :=
  Or.inr ⟨θ, κ, _, ht, swept ht, hp, hε, h⟩

theorem square_upper_10 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 10 [(92, 1)] 1065 := by
  refine HeilbronnSquareAffineBounds.square_upper_of_cert (p := 92) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 6
  · exact Or.inl (small 6 ha (by positivity) (by norm_num))
  by_cases hb : 8 ≤ k
  · exact HeilbronnSquareAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 8 hb (by positivity) (by norm_num))
  have : k = 7 := by omega
  subst k
  exact sq (27 / 10) (521 / 1344) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem square_upper_11 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 11 [(148, 1)] 1965 := by
  refine HeilbronnSquareAffineBounds.square_upper_of_cert (p := 148) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 6
  · exact Or.inl (small 6 ha (by positivity) (by norm_num))
  by_cases hb : 8 ≤ k
  · exact HeilbronnSquareAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 8 hb (by positivity) (by norm_num))
  have : k = 7 := by omega
  subst k
  exact sq (27 / 5) (604 / 1937) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem square_upper_12 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 12 [(95, 1)] 1436 := by
  refine HeilbronnSquareAffineBounds.square_upper_of_cert (p := 95) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 6
  · exact Or.inl (small 6 ha (by positivity) (by norm_num))
  by_cases hb : 8 ≤ k
  · exact HeilbronnSquareAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 8 hb (by positivity) (by norm_num))
  have : k = 7 := by omega
  subst k
  exact sq (39 / 5) (191 / 725) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem square_upper_13 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 13 [(185, 1)] 3147 := by
  refine HeilbronnSquareAffineBounds.square_upper_of_cert (p := 185) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 6
  · exact Or.inl (small 6 ha (by positivity) (by norm_num))
  by_cases hb : 9 ≤ k
  · exact HeilbronnSquareAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 9 hb (by positivity) (by norm_num))
  have hlo : 7 ≤ k := by omega
  have hhi : k ≤ 8 := by omega
  interval_cases k
  · exact sq 10 (454 / 1983) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact sq 3 (1152 / 2995) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem square_upper_14 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 14 [(228, 1)] 4277 := by
  refine HeilbronnSquareAffineBounds.square_upper_of_cert (p := 228) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 7
  · exact Or.inl (small 7 ha (by positivity) (by norm_num))
  by_cases hb : 9 ≤ k
  · exact HeilbronnSquareAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 9 hb (by positivity) (by norm_num))
  have : k = 8 := by omega
  subst k
  exact sq (22 / 5) (365 / 1081) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem square_upper_15 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 15 [(207, 1)] 4252 := by
  refine HeilbronnSquareAffineBounds.square_upper_of_cert (p := 207) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 7
  · exact Or.inl (small 7 ha (by positivity) (by norm_num))
  by_cases hb : 9 ≤ k
  · exact HeilbronnSquareAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 9 hb (by positivity) (by norm_num))
  have : k = 8 := by omega
  subst k
  exact sq (121 / 20) (766 / 2579) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem square_upper_16 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 16 [(491, 1)] 10993 := by
  refine HeilbronnSquareAffineBounds.square_upper_of_cert (p := 491) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 7
  · exact Or.inl (small 7 ha (by positivity) (by norm_num))
  by_cases hb : 9 ≤ k
  · exact HeilbronnSquareAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 9 hb (by positivity) (by norm_num))
  have : k = 8 := by omega
  subst k
  exact sq (153 / 20) (495 / 1861) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem square_upper_17 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 17 [(40, 1)] 971 := by
  refine HeilbronnSquareAffineBounds.square_upper_of_cert (p := 40) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 7
  · exact Or.inl (small 7 ha (by positivity) (by norm_num))
  by_cases hb : 10 ≤ k
  · exact HeilbronnSquareAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 10 hb (by positivity) (by norm_num))
  have hlo : 8 ≤ k := by omega
  have hhi : k ≤ 9 := by omega
  interval_cases k
  · exact sq (46 / 5) (711 / 2947) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact sq 3 (277 / 783) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem square_upper_18 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 18 [(70, 1)] 1833 := by
  refine HeilbronnSquareAffineBounds.square_upper_of_cert (p := 70) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 7
  · exact Or.inl (small 7 ha (by positivity) (by norm_num))
  by_cases hb : 10 ≤ k
  · exact HeilbronnSquareAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 10 hb (by positivity) (by norm_num))
  have hlo : 8 ≤ k := by omega
  have hhi : k ≤ 9 := by omega
  interval_cases k
  · exact sq (21 / 2) (608 / 2751) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact sq 4 (717 / 2153) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem square_upper_19 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 19 [(107, 1)] 3006 := by
  refine HeilbronnSquareAffineBounds.square_upper_of_cert (p := 107) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 7
  · exact Or.inl (small 7 ha (by positivity) (by norm_num))
  by_cases hb : 10 ≤ k
  · exact HeilbronnSquareAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 10 hb (by positivity) (by norm_num))
  have hlo : 8 ≤ k := by omega
  have hhi : k ≤ 9 := by omega
  interval_cases k
  · exact sq 12 (510 / 2531) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact sq (53 / 10) (481 / 1533) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem square_upper_20 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 20 [(76, 1)] 2273 := by
  refine HeilbronnSquareAffineBounds.square_upper_of_cert (p := 76) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 8
  · exact Or.inl (small 8 ha (by positivity) (by norm_num))
  by_cases hb : 10 ≤ k
  · exact HeilbronnSquareAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 10 hb (by positivity) (by norm_num))
  have : k = 9 := by omega
  subst k
  exact sq (13 / 2) (77 / 267) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem square_upper_21 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 21 [(155, 1)] 4923 := by
  refine HeilbronnSquareAffineBounds.square_upper_of_cert (p := 155) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 8
  · exact Or.inl (small 8 ha (by positivity) (by norm_num))
  by_cases hb : 11 ≤ k
  · exact HeilbronnSquareAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 11 hb (by positivity) (by norm_num))
  have hlo : 9 ≤ k := by omega
  have hhi : k ≤ 10 := by omega
  interval_cases k
  · exact sq (15 / 2) (373 / 1396) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact sq 2 (871 / 2488) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem square_upper_22 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 22 [(120, 1)] 4037 := by
  refine HeilbronnSquareAffineBounds.square_upper_of_cert (p := 120) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 8
  · exact Or.inl (small 8 ha (by positivity) (by norm_num))
  by_cases hb : 11 ≤ k
  · exact HeilbronnSquareAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 11 hb (by positivity) (by norm_num))
  have hlo : 9 ≤ k := by omega
  have hhi : k ≤ 10 := by omega
  interval_cases k
  · exact sq (43 / 5) (503 / 2019) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact sq 3 (898 / 2703) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem square_upper_23 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 23 [(24, 1)] 853 := by
  refine HeilbronnSquareAffineBounds.square_upper_of_cert (p := 24) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 8
  · exact Or.inl (small 8 ha (by positivity) (by norm_num))
  by_cases hb : 11 ≤ k
  · exact HeilbronnSquareAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 11 hb (by positivity) (by norm_num))
  have hlo : 9 ≤ k := by omega
  have hhi : k ≤ 10 := by omega
  interval_cases k
  · exact sq (49 / 5) (301 / 1289) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact sq 4 (638 / 2015) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem square_upper_24 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 24 [(127, 1)] 4757 := by
  refine HeilbronnSquareAffineBounds.square_upper_of_cert (p := 127) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 8
  · exact Or.inl (small 8 ha (by positivity) (by norm_num))
  by_cases hb : 11 ≤ k
  · exact HeilbronnSquareAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 11 hb (by positivity) (by norm_num))
  have hlo : 9 ≤ k := by omega
  have hhi : k ≤ 10 := by omega
  interval_cases k
  · exact sq (107 / 10) (631 / 2870) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact sq 5 (858 / 2833) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem square_upper_25 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 25 [(107, 1)] 4214 := by
  refine HeilbronnSquareAffineBounds.square_upper_of_cert (p := 107) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 8
  · exact Or.inl (small 8 ha (by positivity) (by norm_num))
  by_cases hb : 11 ≤ k
  · exact HeilbronnSquareAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 11 hb (by positivity) (by norm_num))
  have hlo : 9 ≤ k := by omega
  have hhi : k ≤ 10 := by omega
  interval_cases k
  · exact sq (59 / 5) (283 / 1362) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact sq 6 (401 / 1380) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem square_upper_26 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 26 [(47, 1)] 1942 := by
  refine HeilbronnSquareAffineBounds.square_upper_of_cert (p := 47) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 8
  · exact Or.inl (small 8 ha (by positivity) (by norm_num))
  by_cases hb : 11 ≤ k
  · exact HeilbronnSquareAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 11 hb (by positivity) (by norm_num))
  have hlo : 9 ≤ k := by omega
  have hhi : k ≤ 10 := by omega
  interval_cases k
  · exact sq (127 / 10) (40 / 203) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact sq 7 (487 / 1742) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem square_upper_27 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 27 [(107, 1)] 4629 := by
  refine HeilbronnSquareAffineBounds.square_upper_of_cert (p := 107) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 8
  · exact Or.inl (small 8 ha (by positivity) (by norm_num))
  by_cases hb : 12 ≤ k
  · exact HeilbronnSquareAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 12 hb (by positivity) (by norm_num))
  have hlo : 9 ≤ k := by omega
  have hhi : k ≤ 11 := by omega
  interval_cases k
  · exact sq 14 (467 / 2493) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact sq (15 / 2) (331 / 1228) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact sq 3 (412 / 1241) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem square_upper_28 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 28 [(191, 1)] 8621 := by
  refine HeilbronnSquareAffineBounds.square_upper_of_cert (p := 191) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 8
  · exact Or.inl (small 8 ha (by positivity) (by norm_num))
  by_cases hb : 12 ≤ k
  · exact HeilbronnSquareAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 12 hb (by positivity) (by norm_num))
  have hlo : 9 ≤ k := by omega
  have hhi : k ≤ 11 := by omega
  interval_cases k
  · exact sq 15 (23 / 134) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact sq (41 / 5) (131 / 512) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact sq 3 (768 / 2411) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem square_upper_29 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 29 [(75, 1)] 3527 := by
  refine HeilbronnSquareAffineBounds.square_upper_of_cert (p := 75) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 8
  · exact Or.inl (small 8 ha (by positivity) (by norm_num))
  by_cases hb : 12 ≤ k
  · exact HeilbronnSquareAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 12 hb (by positivity) (by norm_num))
  have hlo : 9 ≤ k := by omega
  have hhi : k ≤ 11 := by omega
  interval_cases k
  · exact sq 16 (412 / 2617) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact sq 9 (609 / 2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact sq 4 (391 / 1276) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem square_upper_30 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 30 [(43, 1)] 2104 := by
  refine HeilbronnSquareAffineBounds.square_upper_of_cert (p := 43) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 9
  · exact Or.inl (small 9 ha (by positivity) (by norm_num))
  by_cases hb : 12 ≤ k
  · exact HeilbronnSquareAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 12 hb (by positivity) (by norm_num))
  have hlo : 10 ≤ k := by omega
  have hhi : k ≤ 11 := by omega
  interval_cases k
  · exact sq (49 / 5) (353 / 1518) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact sq 5 (733 / 2481) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem square_upper_31 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 31 [(122, 1)] 6203 := by
  refine HeilbronnSquareAffineBounds.square_upper_of_cert (p := 122) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 9
  · exact Or.inl (small 9 ha (by positivity) (by norm_num))
  by_cases hb : 12 ≤ k
  · exact HeilbronnSquareAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 12 hb (by positivity) (by norm_num))
  have hlo : 10 ≤ k := by omega
  have hhi : k ≤ 11 := by omega
  interval_cases k
  · exact sq (21 / 2) (362 / 1627) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact sq 5 (558 / 1955) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem square_upper_32 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 32 [(116, 1)] 6121 := by
  refine HeilbronnSquareAffineBounds.square_upper_of_cert (p := 116) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 9
  · exact Or.inl (small 9 ha (by positivity) (by norm_num))
  by_cases hb : 12 ≤ k
  · exact HeilbronnSquareAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 12 hb (by positivity) (by norm_num))
  have hlo : 10 ≤ k := by omega
  have hhi : k ≤ 11 := by omega
  interval_cases k
  · exact sq (56 / 5) (16 / 75) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact sq 6 (608 / 2201) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem square_upper_33 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 33 [(43, 1)] 2352 := by
  refine HeilbronnSquareAffineBounds.square_upper_of_cert (p := 43) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 9
  · exact Or.inl (small 9 ha (by positivity) (by norm_num))
  by_cases hb : 13 ≤ k
  · exact HeilbronnSquareAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 13 hb (by positivity) (by norm_num))
  have hlo : 10 ≤ k := by omega
  have hhi : k ≤ 12 := by omega
  interval_cases k
  · exact sq 12 (133 / 649) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact sq 7 (689 / 2573) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact sq 2 (678 / 2129) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem square_upper_34 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 34 [(52, 1)] 2945 := by
  refine HeilbronnSquareAffineBounds.square_upper_of_cert (p := 52) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 9
  · exact Or.inl (small 9 ha (by positivity) (by norm_num))
  by_cases hb : 13 ≤ k
  · exact HeilbronnSquareAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 13 hb (by positivity) (by norm_num))
  have hlo : 10 ≤ k := by omega
  have hhi : k ≤ 12 := by omega
  interval_cases k
  · exact sq (25 / 2) (240 / 1217) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact sq 7 (339 / 1304) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact sq 3 (184 / 593) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem square_upper_35 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 35 [(26, 1)] 1523 := by
  refine HeilbronnSquareAffineBounds.square_upper_of_cert (p := 26) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 9
  · exact Or.inl (small 9 ha (by positivity) (by norm_num))
  by_cases hb : 13 ≤ k
  · exact HeilbronnSquareAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 13 hb (by positivity) (by norm_num))
  have hlo : 10 ≤ k := by omega
  have hhi : k ≤ 12 := by omega
  interval_cases k
  · exact sq (27 / 2) (371 / 1952) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact sq 8 (721 / 2853) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact sq 3 (760 / 2511) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem square_upper_36 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 36 [(124, 1)] 7505 := by
  refine HeilbronnSquareAffineBounds.square_upper_of_cert (p := 124) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 9
  · exact Or.inl (small 9 ha (by positivity) (by norm_num))
  by_cases hb : 13 ≤ k
  · exact HeilbronnSquareAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 13 hb (by positivity) (by norm_num))
  have hlo : 10 ≤ k := by omega
  have hhi : k ≤ 12 := by omega
  interval_cases k
  · exact sq 14 (337 / 1837) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact sq 8 (489 / 1988) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact sq 4 (459 / 1553) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

end LeapsInBounds.Proofs.HeilbronnRationalSquare
