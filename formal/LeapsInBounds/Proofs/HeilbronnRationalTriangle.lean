module

public import LeapsInBounds.Proofs.HeilbronnRationalAngle
public import LeapsInBounds.Proofs.HeilbronnTriangleAffineBounds

/-!
# Upper bounds from the rational swept angle

This file uses the hull inequalities proved in `HeilbronnTriangleAffineBounds`. For small hulls, triangulation suffices.
For large hulls, the unweighted ear bound suffices. For each intermediate
integer hull size we supply two rational parameters and apply the rational
angle bound. No quadrature or floating point computation is needed to check
the inequalities.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.HeilbronnRationalTriangle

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

private theorem tri {n k : ℕ} {B : ℝ} (θ κ : ℝ) (ht : 0 ≤ θ) (hp : 0 < κ)
    (hε : 0 ≤ ((2*n-k-2 : ℕ) : ℝ) - k * (683 / 8192))
    (h : 3 * ((4/(4+θ)) * P (4/(4+θ)) / Q (4/(4+θ))) *
        (3 + θ * (1 + κ^2 - (((2*n-k-2 : ℕ) : ℝ) - k * (683 / 8192)) * B) / (2*κ))^2 ≤
        B * (k : ℝ)^3) : HeilbronnTriangleAffineBounds.Cert n k B :=
  Or.inr ⟨θ, κ, _, ht, swept ht, hp, hε, h⟩

theorem triangle_upper_9 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 9 [(697, 1)] 7241 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 697) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 5
  · exact Or.inl (small 5 ha (by positivity) (by norm_num))
  by_cases hb : 7 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 7 hb (by positivity) (by norm_num))
  have : k = 6 := by omega
  subst k
  exact tri (31 / 5) (98 / 335) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem triangle_upper_10 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 10 [(154, 1)] 1879 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 154) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 5
  · exact Or.inl (small 5 ha (by positivity) (by norm_num))
  by_cases hb : 7 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 7 hb (by positivity) (by norm_num))
  have : k = 6 := by omega
  subst k
  exact tri (46 / 5) (628 / 2619) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem triangle_upper_11 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 11 [(203, 1)] 2859 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 203) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 5
  · exact Or.inl (small 5 ha (by positivity) (by norm_num))
  by_cases hb : 8 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 8 hb (by positivity) (by norm_num))
  have hlo : 6 ≤ k := by omega
  have hhi : k ≤ 7 := by omega
  interval_cases k
  · exact tri 12 (258 / 1267) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 4 (427 / 1241) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem triangle_upper_12 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 12 [(143, 1)] 2276 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 143) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 6
  · exact Or.inl (small 6 ha (by positivity) (by norm_num))
  by_cases hb : 8 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 8 hb (by positivity) (by norm_num))
  have : k = 7 := by omega
  subst k
  exact tri (28 / 5) (97 / 316) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem triangle_upper_13 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 13 [(117, 1)] 2069 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 117) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 6
  · exact Or.inl (small 6 ha (by positivity) (by norm_num))
  by_cases hb : 8 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 8 hb (by positivity) (by norm_num))
  have : k = 7 := by omega
  subst k
  exact tri (15 / 2) (752 / 2809) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem triangle_upper_14 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 14 [(181, 1)] 3533 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 181) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 6
  · exact Or.inl (small 6 ha (by positivity) (by norm_num))
  by_cases hb : 9 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 9 hb (by positivity) (by norm_num))
  have hlo : 7 ≤ k := by omega
  have hhi : k ≤ 8 := by omega
  interval_cases k
  · exact tri (19 / 2) (440 / 1851) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 3 (997 / 2979) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem triangle_upper_15 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 15 [(48, 1)] 1027 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 48) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 6
  · exact Or.inl (small 6 ha (by positivity) (by norm_num))
  by_cases hb : 9 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 9 hb (by positivity) (by norm_num))
  have hlo : 7 ≤ k := by omega
  have hhi : k ≤ 8 := by omega
  interval_cases k
  · exact tri (56 / 5) (279 / 1304) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 4 (875 / 2818) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem triangle_upper_16 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 16 [(117, 1)] 2726 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 117) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 6
  · exact Or.inl (small 6 ha (by positivity) (by norm_num))
  by_cases hb : 9 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 9 hb (by positivity) (by norm_num))
  have hlo : 7 ≤ k := by omega
  have hhi : k ≤ 8 := by omega
  interval_cases k
  · exact tri 13 (502 / 2579) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 5 (547 / 1883) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem triangle_upper_17 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 17 [(104, 1)] 2623 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 104) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 6
  · exact Or.inl (small 6 ha (by positivity) (by norm_num))
  by_cases hb : 9 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 9 hb (by positivity) (by norm_num))
  have hlo : 7 ≤ k := by omega
  have hhi : k ≤ 8 := by omega
  interval_cases k
  · exact tri (73 / 5) (219 / 1226) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 7 (759 / 2774) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem triangle_upper_18 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 18 [(168, 1)] 4561 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 168) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 6
  · exact Or.inl (small 6 ha (by positivity) (by norm_num))
  by_cases hb : 10 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 10 hb (by positivity) (by norm_num))
  have hlo : 7 ≤ k := by omega
  have hhi : k ≤ 9 := by omega
  interval_cases k
  · exact tri 16 (34 / 207) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 8 (15 / 58) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 2 (682 / 2087) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem triangle_upper_19 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 19 [(106, 1)] 3073 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 106) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 7
  · exact Or.inl (small 7 ha (by positivity) (by norm_num))
  by_cases hb : 10 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 10 hb (by positivity) (by norm_num))
  have hlo : 8 ≤ k := by omega
  have hhi : k ≤ 9 := by omega
  interval_cases k
  · exact tri (47 / 5) (659 / 2756) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 3 (226 / 735) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem triangle_upper_20 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 20 [(50, 1)] 1543 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 50) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 7
  · exact Or.inl (small 7 ha (by positivity) (by norm_num))
  by_cases hb : 10 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 10 hb (by positivity) (by norm_num))
  have hlo : 8 ≤ k := by omega
  have hhi : k ≤ 9 := by omega
  interval_cases k
  · exact tri (21 / 2) (446 / 2005) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 4 (454 / 1561) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem triangle_upper_21 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 21 [(1265, 1)] 41429 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 1265) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 7
  · exact Or.inl (small 7 ha (by positivity) (by norm_num))
  by_cases hb : 10 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 10 hb (by positivity) (by norm_num))
  have hlo : 8 ≤ k := by omega
  have hhi : k ≤ 9 := by omega
  interval_cases k
  · exact tri (937 / 80) (555 / 2668) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 5 (811 / 2935) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem triangle_upper_22 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 22 [(32, 1)] 1109 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 32) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 7
  · exact Or.inl (small 7 ha (by positivity) (by norm_num))
  by_cases hb : 10 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 10 hb (by positivity) (by norm_num))
  have hlo : 8 ≤ k := by omega
  have hhi : k ≤ 9 := by omega
  interval_cases k
  · exact tri 13 (17 / 87) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 6 (307 / 1165) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem triangle_upper_23 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 23 [(40, 1)] 1463 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 40) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 7
  · exact Or.inl (small 7 ha (by positivity) (by norm_num))
  by_cases hb : 10 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 10 hb (by positivity) (by norm_num))
  have hlo : 8 ≤ k := by omega
  have hhi : k ≤ 9 := by omega
  interval_cases k
  · exact tri 14 (75 / 407) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 7 (323 / 1281) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem triangle_upper_24 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 24 [(129, 1)] 4967 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 129) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 7
  · exact Or.inl (small 7 ha (by positivity) (by norm_num))
  by_cases hb : 11 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 11 hb (by positivity) (by norm_num))
  have hlo : 8 ≤ k := by omega
  have hhi : k ≤ 10 := by omega
  interval_cases k
  · exact tri (76 / 5) (388 / 2225) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 8 (143 / 591) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 3 (517 / 1756) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem triangle_upper_25 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 25 [(127, 1)] 5136 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 127) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 7
  · exact Or.inl (small 7 ha (by positivity) (by norm_num))
  by_cases hb : 11 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 11 hb (by positivity) (by norm_num))
  have hlo : 8 ≤ k := by omega
  have hhi : k ≤ 10 := by omega
  interval_cases k
  · exact tri (33 / 2) (481 / 2906) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 9 (419 / 1800) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 4 (317 / 1114) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem triangle_upper_26 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 26 [(187, 1)] 7926 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 187) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 7
  · exact Or.inl (small 7 ha (by positivity) (by norm_num))
  by_cases hb : 11 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 11 hb (by positivity) (by norm_num))
  have hlo : 8 ≤ k := by omega
  have hhi : k ≤ 10 := by omega
  interval_cases k
  · exact tri (35 / 2) (95 / 603) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 10 (279 / 1243) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 5 (132 / 479) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem triangle_upper_27 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 27 [(224, 1)] 9931 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 224) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 7
  · exact Or.inl (small 7 ha (by positivity) (by norm_num))
  by_cases hb : 11 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 11 hb (by positivity) (by norm_num))
  have hlo : 8 ≤ k := by omega
  have hhi : k ≤ 10 := by omega
  interval_cases k
  · exact tri (37 / 2) (187 / 1244) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 11 (635 / 2928) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 5 (266 / 995) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem triangle_upper_28 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 28 [(451, 1)] 20875 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 451) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 7
  · exact Or.inl (small 7 ha (by positivity) (by norm_num))
  by_cases hb : 11 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 11 hb (by positivity) (by norm_num))
  have hlo : 8 ≤ k := by omega
  have hhi : k ≤ 10 := by omega
  interval_cases k
  · exact tri 20 (420 / 2927) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri (231 / 20) (499 / 2379) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 6 (695 / 2677) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem triangle_upper_29 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 29 [(101, 1)] 4867 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 101) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 7
  · exact Or.inl (small 7 ha (by positivity) (by norm_num))
  by_cases hb : 11 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 11 hb (by positivity) (by norm_num))
  have hlo : 8 ≤ k := by omega
  have hhi : k ≤ 10 := by omega
  interval_cases k
  · exact tri 21 (73 / 548) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri (25 / 2) (565 / 2817) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 7 (747 / 2983) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem triangle_upper_30 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 30 [(10, 1)] 501 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 10) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 7
  · exact Or.inl (small 7 ha (by positivity) (by norm_num))
  by_cases hb : 12 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 12 hb (by positivity) (by norm_num))
  have hlo : 8 ≤ k := by omega
  have hhi : k ≤ 11 := by omega
  interval_cases k
  · exact tri 22 (134 / 1083) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri (66 / 5) (408 / 2123) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 7 (151 / 624) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 3 (809 / 2857) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem triangle_upper_31 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 31 [(99, 1)] 5150 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 99) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 7
  · exact Or.inl (small 7 ha (by positivity) (by norm_num))
  by_cases hb : 12 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 12 hb (by positivity) (by norm_num))
  have hlo : 8 ≤ k := by omega
  have hhi : k ≤ 11 := by omega
  interval_cases k
  · exact tri 23 (187 / 1627) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 14 (157 / 851) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 8 (568 / 2425) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 4 (419 / 1523) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem triangle_upper_32 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 32 [(210, 1)] 11329 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 210) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 8
  · exact Or.inl (small 8 ha (by positivity) (by norm_num))
  by_cases hb : 12 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 12 hb (by positivity) (by norm_num))
  have hlo : 9 ≤ k := by omega
  have hhi : k ≤ 11 := by omega
  interval_cases k
  · exact tri (74 / 5) (344 / 1939) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 9 (146 / 643) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 4 (235 / 878) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem triangle_upper_33 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 33 [(42, 1)] 2347 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 42) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 8
  · exact Or.inl (small 8 ha (by positivity) (by norm_num))
  by_cases hb : 12 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 12 hb (by positivity) (by norm_num))
  have hlo : 9 ≤ k := by omega
  have hhi : k ≤ 11 := by omega
  interval_cases k
  · exact tri (31 / 2) (360 / 2107) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 9 (54 / 245) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 5 (688 / 2639) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem triangle_upper_34 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 34 [(50, 1)] 2891 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 50) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 8
  · exact Or.inl (small 8 ha (by positivity) (by norm_num))
  by_cases hb : 12 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 12 hb (by positivity) (by norm_num))
  have hlo : 9 ≤ k := by omega
  have hhi : k ≤ 11 := by omega
  interval_cases k
  · exact tri (82 / 5) (162 / 983) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 10 (301 / 1405) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 5 (736 / 2895) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem triangle_upper_35 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 35 [(55, 1)] 3287 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 55) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 8
  · exact Or.inl (small 8 ha (by positivity) (by norm_num))
  by_cases hb : 12 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 12 hb (by positivity) (by norm_num))
  have hlo : 9 ≤ k := by omega
  have hhi : k ≤ 11 := by omega
  interval_cases k
  · exact tri (86 / 5) (99 / 622) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 10 (187 / 897) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 6 (373 / 1503) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

theorem triangle_upper_36 :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 36 [(97, 1)] 5986 := by
  refine HeilbronnTriangleAffineBounds.triangle_upper_of_cert (p := 97) (by norm_num) (by norm_num)
    (by norm_num) fun k hk => ?_
  obtain ⟨hk3, hkn⟩ := Finset.mem_Icc.mp hk
  by_cases ha : k ≤ 8
  · exact Or.inl (small 8 ha (by positivity) (by norm_num))
  by_cases hb : 12 ≤ k
  · exact HeilbronnTriangleAffineBounds.cert_classical (area_nonneg hk3 hkn)
      (large 12 hb (by positivity) (by norm_num))
  have hlo : 9 ≤ k := by omega
  have hhi : k ≤ 11 := by omega
  interval_cases k
  · exact tri 18 (416 / 2703) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 11 (356 / 1753) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])
  · exact tri 6 (129 / 532) (by norm_num) (by norm_num) (by norm_num) (by norm_num [P, Q])

end LeapsInBounds.Proofs.HeilbronnRationalTriangle
