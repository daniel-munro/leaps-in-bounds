module
public import LeapsInBounds.Proofs.EvenDetPairs

/-!
# Relating the third and second moments

On three blocks, sum over the third index first and apply Cauchy-Schwarz.
For a mixed term, put a rectangular block on the first edge. This gives
an estimate sharp when the shifted Gram matrix is two blocks of twos.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.EvenDet
open LeapsInBounds.HadamardMaxdet LeapsInBounds.Proofs.HadamardGap Matrix Finset
set_option maxHeartbeats 1800000
variable {n : ℕ} {M : Mat n} {s : Finset (Fin n)}

def area (M : Mat n) (s t : Finset (Fin n)) := ∑ i ∈ s, ∑ j ∈ t, R M i j ^ 2
def tri (M : Mat n) (s t u : Finset (Fin n)) :=
  ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, R M i j * R M j k * R M k i

theorem area_symm (M : Mat n) (s t : Finset (Fin n)) : area M s t = area M t s := by
  unfold area
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [flip M i j]

theorem rotate (M : Mat n) (s t u : Finset (Fin n)) : tri M s t u = tri M t u s := by
  unfold tri
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  ring

theorem area_nn (M : Mat n) (s t : Finset (Fin n)) : 0 ≤ area M s t :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem area_floor (h : Split M s) : (n:ℤ)^2 ≤ area M s s := by
  calc
    _ = ∑ _i ∈ s, ∑ _j ∈ s, (4:ℤ) := by
      simp only [sum_const,nsmul_eq_mul]
      have e : (2:ℤ)*s.card = n := by exact_mod_cast h.half
      rw [← e]
      ring
    _ ≤ area M s s := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      simpa [ideal,club,hi,hj] using h.bound i j

theorem tri_bound (M : Mat n) (s t u : Finset (Fin n)) :
    2*(n:ℤ)*tri M s t u ≤ (n:ℤ)^2*area M s t + area M u s * area M t u := by
  have row (i j : Fin n) :
      2*(n:ℤ)*(∑ k ∈ u, R M i j * R M j k * R M k i) ≤
      (n:ℤ)^2 * R M i j ^ 2 + (∑ k ∈ u, R M k i ^ 2)*(∑ k ∈ u, R M j k ^ 2) := by
    have cs := sum_mul_sq_le_sq_mul_sq u (fun k => R M j k) (fun k => R M k i)
    have e : (∑ k ∈ u, R M i j * R M j k * R M k i) =
        R M i j * ∑ k ∈ u, R M j k * R M k i := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun _ _ => mul_assoc _ _ _
    rw [e]
    nlinarith only [cs,sq_nonneg ((n:ℤ)*R M i j - ∑ k ∈ u, R M j k * R M k i)]
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ t, ((n:ℤ)^2 * R M i j ^ 2 +
        (∑ k ∈ u, R M k i ^ 2)*(∑ k ∈ u, R M j k ^ 2)) := by
      unfold tri
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro i _
      rw [Finset.mul_sum]
      exact sum_le_sum fun j _ => row i j
    _ = _ := by
      simp only [sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,area]
      rw [sum_comm (s:=s) (t:=u)]

theorem split_two (M : Mat n) (s : Finset (Fin n)) :
    second M = area M s s + area M sᶜ sᶜ + 2*area M s sᶜ := by
  have aux (t : Finset (Fin n)) : area M t s + area M t sᶜ = area M t univ := by
    unfold area
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_add_sum_compl s _
  calc
    _ = area M s univ + area M sᶜ univ := (sum_add_sum_compl s _).symm
    _ = _ := by rw [← aux,← aux,area_symm M sᶜ s]; ring

theorem split_three (M : Mat n) (s : Finset (Fin n)) :
    third M = tri M s s s + tri M sᶜ sᶜ sᶜ + 3*tri M s sᶜ s + 3*tri M sᶜ s sᶜ := by
  have cut (t u : Finset (Fin n)) : tri M univ t u = tri M s t u + tri M sᶜ t u :=
    (sum_add_sum_compl s _).symm
  have cut2 (t u : Finset (Fin n)) : tri M t univ u = tri M t s u + tri M t sᶜ u := by
    rw [rotate,cut,rotate M s u t,rotate M u t s,rotate M sᶜ u t,rotate M u t sᶜ]
  have cut3 (t u : Finset (Fin n)) : tri M t u univ = tri M t u s + tri M t u sᶜ := by
    rw [rotate,cut2,rotate M u s t,rotate M s t u,rotate M u sᶜ t,rotate M sᶜ t u]
  change tri M univ univ univ = _
  rw [cut,cut2,cut2,cut3,cut3,cut3,cut3]
  rw [rotate M sᶜ s s,rotate M s s sᶜ,rotate M s sᶜ sᶜ,rotate M sᶜ sᶜ s]
  ring

theorem third_bound (hn : 1 ≤ n) (h : Split M s) (cap : second M ≤ 4*(n:ℤ)^2) :
    third M ≤ 2*(n:ℤ)^3 + 3*(n:ℤ)*(second M - 2*(n:ℤ)^2) := by
  have A := area_floor h
  have B := area_floor h.dual
  have C := area_nn M s sᶜ
  have a := tri_bound M s s s
  have b := tri_bound M sᶜ sᶜ sᶜ
  have c := tri_bound M s sᶜ s
  have d := tri_bound M sᶜ s sᶜ
  rw [area_symm M sᶜ s] at c d
  rw [split_two M s] at cap ⊢
  rw [split_three M s]
  have z : (0:ℤ) < n := by omega
  apply le_of_mul_le_mul_left _ (show 0 < 2*(n:ℤ) by omega)
  have u : 0 ≤ (area M s s - (n:ℤ)^2) *
      (4*(n:ℤ)^2 - area M s s - 3*area M s sᶜ) :=
    mul_nonneg (by linarith) (by linarith)
  have v : 0 ≤ (area M sᶜ sᶜ - (n:ℤ)^2) *
      (4*(n:ℤ)^2 - area M sᶜ sᶜ - 3*area M s sᶜ) :=
    mul_nonneg (by linarith) (by linarith)
  linarith only [a,b,c,d,u,v]

end LeapsInBounds.Proofs.EvenDet
