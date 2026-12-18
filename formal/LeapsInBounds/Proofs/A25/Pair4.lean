import LeapsInBounds.Proofs.A25.Stars4
namespace A25
open Finset
set_option maxHeartbeats 4000000
variable {m : ℕ} {x : Code m} {i j : Fin m}

def both (x : Code m) (i j : Fin m) (r : ℤ) := shell x i r ∪ shell x j r
lemma inBoth {v : Fin m} {r : ℤ} : v ∈ both x i j r ↔ D x i v = r ∨ D x j v = r := by
  simp [both,shell]
lemma cardBoth (x : Code m) (i j : Fin m) (h : 20 ≤ D x i j) (r : ℤ) (hr : 16 ≤ r) :
    ((both x i j r).card:ℤ) = deg x r i + deg x r j := by
  have dis : Disjoint (shell x i r) (shell x j r) := by
    apply disjoint_left.mpr; intro v a b
    have := (mem_filter.mp a).2; have := (mem_filter.mp b).2; have := perimeter x i j v; omega
  rw [both,card_union_of_disjoint dis,Nat.cast_add,shell_card,shell_card]
lemma pickBoth (h : 20 ≤ D x i j) (r : ℤ) (hr : 16 ≤ r) (n : ℕ)
    (hn : (n:ℤ) ≤ deg x r i + deg x r j) :
    ∃ T ⊆ both x i j r, T.card = n := by
  have := cardBoth x i j h r hr; exact exists_subset_card_eq (by omega)

def U (x : Code m) (i j : Fin m) (a : J) := X x i a + X x j a
lemma U2 (x : Code m) (i j : Fin m) : ∑ a, U x i j a ^ 2 = 100-4*D x i j := by
  have e (a : J) : U x i j a ^ 2 = 2 + 2*(X x i a * X x j a) := by
    unfold U; rw [add_sq,Xsq,Xsq]; ring
  simp only [e,sum_add_distrib,← mul_sum]; have h := dot_dist x i j; unfold dot at h; rw [h]; simp; ring
lemma Uvec (g : Good x) (h : 20 ≤ D x i j) {r : ℤ} (hr : r ≤ 18)
    {T : Finset (Fin m)} (sub : T ⊆ both x i j r) :
    ∑ a, U x i j a * vec x T a ≤ (T.card:ℤ)*(26-2*r) := by
  simp only [U,add_mul,sum_add_distrib,rowVec]; rw [← sum_add_distrib]
  have q (v : Fin m) (hv : v ∈ T) : dot x i v + dot x j v ≤ 26-2*r := by
    rcases inBoth.mp (sub hv) with f|f
    · have ne : j ≠ v := by rintro rfl; omega
      have := dotMax g ne; rw [dot_dist x i v]; omega
    · have ne : i ≠ v := by rintro rfl; rw [Dsymm] at f; omega
      have := dotMax g ne; rw [dot_dist x j v]; omega
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum q
lemma jointSOS (g : Good x) (h : 20 ≤ D x i j) {S T : Finset (Fin m)}
    (sub : S ⊆ both x i j 18) (sub' : T ⊆ both x i j 16) (a : ℤ) (ha : 0 ≤ a) :
    0 ≤ a^2*(100-4*D x i j) + 4*((S.card:ℤ)^2+24*S.card) + ((T.card:ℤ)^2+24*T.card)
      + 4*a*(S.card*(-10:ℤ)) + 2*a*(T.card*(-6:ℤ)) + 4*((S.card:ℤ)*T.card) := by
  have dis : Disjoint S T := by
    apply disjoint_left.mpr; intro v hv hv'
    have := inBoth.mp (sub hv); have := inBoth.mp (sub' hv'); have := perimeter x i j v; omega
  have q (z : J) : 0 ≤ a^2*U x i j z ^ 2 + 4*vec x S z ^ 2 + vec x T z ^ 2 +
      4*a*(U x i j z * vec x S z) + 2*a*(U x i j z * vec x T z) + 4*(vec x S z * vec x T z) := by
    nlinarith only [sq_nonneg (a*U x i j z + 2*vec x S z + vec x T z)]
  have hh := sum_nonneg (s:=univ) (fun z _ => q z)
  simp only [sum_add_distrib,← mul_sum,U2] at hh
  have p := mul_le_mul_of_nonneg_left (Uvec g h (by decide) sub) ha
  have p' := mul_le_mul_of_nonneg_left (Uvec g h (by decide) sub') ha
  nlinarith only [hh,p,p',vecBound g S,vecBound g T,crossBound g S T dis]

theorem edge20 (g : Good x) (h : D x i j = 20) :
    deg x 18 i + deg x 18 j ≤ 6 ∧
    (6 ≤ deg x 18 i + deg x 18 j → deg x 16 i + deg x 16 j ≤ 0) ∧
    (5 ≤ deg x 18 i + deg x 18 j → deg x 16 i + deg x 16 j ≤ 4) := by
  have f (d c : ℕ) (hd : (d:ℤ) ≤ deg x 18 i + deg x 18 j) (hc : (c:ℤ) ≤ deg x 16 i + deg x 16 j) :
      0 ≤ 720 + 4*((d:ℤ)^2+24*d) + ((c:ℤ)^2+24*c) + 24*(d*(-10:ℤ)) + 12*(c*(-6:ℤ)) + 4*((d:ℤ)*c) := by
    obtain ⟨S,sub,u⟩ := pickBoth h.ge 18 (by decide) d hd
    obtain ⟨T,sub',v⟩ := pickBoth h.ge 16 (by decide) c hc
    have z := jointSOS g h.ge sub sub' 6 (by decide)
    rw [h,u,v] at z; exact z
  have := deg_nn x 16 i; have := deg_nn x 16 j
  refine ⟨?_,?_,?_⟩
  · by_contra bad; exact (by decide : ¬ (0:ℤ) ≤ 720 + 4*(7^2+24*7) + (0^2+24*0) + 24*(7*(-10)) + 12*(0*(-6)) + 4*(7*0)) (f 7 0 (by omega) (by omega))
  · intro hd; by_contra bad; have v := f 6 1 (by omega) (by omega); norm_num at v
  · intro hd; by_contra bad; have v := f 5 5 (by omega) (by omega); norm_num at v


lemma farIso (g : Good x) (h : 20 ≤ D x i j) :
    deg x 20 i + deg x 22 i + deg x 24 i = 1 ∧
    (22 ≤ D x i j → deg x 18 i = 0) ∧ (24 ≤ D x i j → deg x 16 i = 0) := by
  have q (k : Fin m) (ne : j ≠ k) : D x i k + D x i j ≤ 38 := by
    have := (g j k ne).1; have := perimeter x i j k; omega
  have ij : i ≠ j := by rintro rfl; rw [Dself] at h; omega
  have l := lengths g i j ij
  unfold deg E
  refine ⟨?_,?_,?_⟩
  · rw [← sum_add_distrib,← sum_add_distrib]
    rw [sum_eq_single j]; · split_ifs <;> omega
    · intro k _ ne; have := q k ne.symm; split_ifs <;> omega
    · simp
  · intro h'; apply sum_eq_zero; intro k _; by_cases ne : j=k
    · subst k; split <;> omega
    have := q k ne; split <;> omega
  · intro h'; apply sum_eq_zero; intro k _; by_cases ne : j=k
    · subst k; split <;> omega
    have := q k ne; split <;> omega
lemma degHere (x : Code m) (i j : Fin m) : 1 ≤ deg x (D x i j) i := by
  rw [deg_count]; have : j ∈ univ.filter (fun v => D x i v = D x i j) := by simp
  have := card_pos.mpr ⟨j,this⟩; omega

theorem edge22 (g : Good x) (h : D x i j = 22) : deg x 16 i + deg x 16 j ≤ 12 := by
  by_contra bad
  have hi : 20 ≤ D x i j := by omega
  obtain ⟨T,sub,v⟩ := pickBoth hi 16 (by decide) 13 (by omega)
  have z := jointSOS g hi (empty_subset _) sub 6 (by decide)
  rw [h,card_empty,v] at z; norm_num at z
end A25