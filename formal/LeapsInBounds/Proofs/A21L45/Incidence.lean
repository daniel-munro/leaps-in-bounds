import LeapsInBounds.Proofs.A21L45.Fees
namespace A21L45
open Finset
set_option maxHeartbeats 2500000
variable {x : Code}

def profile (x : Code) : Profile :=
  ⟨N x 12, N x 14, N x 16, N x 18, N x 20, A x, B x,
    ∑ i, big x i, ∑ i, active x i * deg x 12 i⟩

theorem prof_rules (g : Good x) (c : Caps x) (a : Arms x) (z : Far x) : (profile x).Rules := by
  have h (i : R) : 0 ≤ active x i := by unfold active; have := isolated g i; omega
  have de (k : ℤ) : 0 ≤ N x k := sum_nonneg (fun i _ => deg_nn x k i)
  have sumh : N x 20 ≤ 46 := by
    have eq := sum_le_sum (s := univ) (fun i _ => show deg x 20 i ≤ 1 by
      have := (isolated g i).1; unfold far at this; have := deg_nn x 18 i; omega)
    simpa [N] using eq
  have c1 := totalCharge g c a
  have c2 := (far_bounds z 0 (fun _ _ h => h)).1
  have split (k : ℤ) : ∑ i, active x i * deg x k i = N x k - ∑ i, far x i * deg x k i := by
    simp [N,active,sub_mul,sum_sub_distrib]
  rw [split] at c1
  refine ⟨de 18, de 20, sumh, momentA g, ?_, (columns g).1, (columns g).2, ?_, ?_, ?_, ?_⟩
  · simp only [profile,B]; ring
  · simp only [profile]; apply sum_nonneg; intro i _; unfold big; split <;> omega
  · simp only [profile]; exact sum_nonneg fun i _ => mul_nonneg (h i) (deg_nn x 12 i)
  · simp only [Profile.F,Profile.n,profile]; omega
  · intro u hu; have := (far_bounds z u hu).2
    simp only [profile,split]; omega

/-- Double-count the directed edges from vertices of degree four. -/
theorem many (g : Good x) (c : Caps x) : (profile x).d - 2*(profile x).n ≤ ((triples x).card : ℤ) := by
  let pay := fun i => if deg x 16 i = 4 then (1:ℤ) else 0
  let recv := fun i => ∑ j, E x 16 i j * pay j
  have bal : ∑ i, recv i = ∑ i, deg x 16 i * pay i := by
    unfold recv; rw [sum_comm]; apply sum_congr rfl; intro i _
    unfold deg; rw [sum_mul]; apply sum_congr rfl; intro j _; rw [Esymm]
  have eq (i : R) : deg x 16 i + recv i ≤ 2*active x i + (if deg x 16 i = 3 then 1 else 0) + deg x 16 i * pay i := by
    have hi : recv i ≤ if deg x 16 i = 1 then 1 else 0 := by
      by_cases o : deg x 16 i = 1
      · rw [ite_eq_left o,← o]; unfold recv deg; apply sum_le_sum; intro j _
        unfold E pay; split_ifs <;> decide
      · rw [ite_eq_right o]; apply sum_nonpos; intro j _
        have l := c.leaf j i; rw [Dsymm] at l; unfold E pay; split_ifs <;> first | decide | omega
    have hh := c.four i; have hf := isolated g i
    have nn := deg_nn x 16 i
    unfold pay active; split_ifs <;> omega
  have v := sum_le_sum (s := univ) (fun i _ => eq i)
  simp only [sum_add_distrib,← mul_sum,bal,active,far,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one,sum_boole] at v
  unfold triples; simp only [Profile.n,profile,N]; omega

theorem ten (g : Good x) (c : Caps x) (h : 10 ≤ (profile x).d - 2*(profile x).n) :
    540 ≤ 48*(profile x).f + 24*(profile x).T + 9*(profile x).A := by
  have n := many g c
  obtain ⟨S,u,sz⟩ := exists_subset_card_eq (show 10 ≤ (triples x).card by omega)
  have hi (i : R) (m : i ∈ S) : 14-8*big x i-4*(active x i*deg x 12 i) ≤ H x i := by
    have hd := (mem_filter.mp (u m)).2
    have hc := c.three i hd
    have e := (isolated g i).2 (by omega)
    have ee := deg_nn x 18 i; have eh := deg_nn x 20 i
    rw [rowH g,show active x i = 1 by simp [active,e],one_mul]
    unfold far at e; unfold big; split_ifs <;> omega
  have z := sum_le_sum hi
  simp only [sum_sub_distrib,← mul_sum,sum_const,sz,nsmul_eq_mul,Nat.cast_ofNat] at z
  have ff : (∑ i ∈ S, big x i) ≤ ∑ i, big x i := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ S); intro i _ _; unfold big; split <;> omega
  have tt : (∑ i ∈ S, active x i*deg x 12 i) ≤ ∑ i, active x i*deg x 12 i := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ S); intro i _ _
    exact mul_nonneg (by unfold active; have := isolated g i; omega) (deg_nn x 12 i)
  have := ten_energy g S sz
  simp only [profile]; omega

theorem contradiction (g : Good x) (c : Caps x) (a : Arms x) (z : Far x) : False :=
  noProfile (profile x) (prof_rules g c a z) (ten g c)
end A21L45