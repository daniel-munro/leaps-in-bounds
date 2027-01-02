module

public import LeapsInBounds.Proofs.BookRamsey719.Levels
public import LeapsInBounds.Proofs.BookRamsey719.Clique

@[expose] public section

/-!
# Codegrees and unused pages on an edge of two vertices of degree 23
-/

namespace LeapsInBounds.Proofs.BookRamsey719

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o v : V}

theorem tax_four (h : Avoiding 6 18 A) (cap : ∀ i, loss A 23 i ≤ 6) (s : Finset V) :
    3*(∑ i ∈ s, tax A s 23 0 3 i) + ∑ i ∈ s, tax A s 23 1 3 i ≤ 0 := by
  rw [mul_sum,← sum_add_distrib]
  refine sum_nonpos fun x _ => ?_
  dsimp only [tax]
  have g := phi_nn 0 (contacts A s x)
  unfold phi at g
  nlinarith only [mul_nonneg (show 0 ≤ 6-loss A 23 x by have := cap x; omega) (cn h s x),
    g]

theorem tax_five (h : Avoiding 6 18 A) (mx : ∀ i, deg A i ≤ 23)
    (cap : ∀ i, loss A 23 i ≤ 6) (s : Finset V) :
    6*(∑ i ∈ s, tax A s 23 1 4 i) ≤ ∑ i ∈ s, loss A 23 i := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  dsimp only [tax]
  have m : 0 ≤ loss A 23 i := sub_nonneg.mpr (mx i)
  have c := cn h s i
  by_cases p : loss A 23 i = 6
  · have r := sq_nonneg (contacts A s i - 1)
    rw [p]
    linarith only [r]
  have a : 2*loss A 23 i ≤ 10 := by have := cap i; omega
  have r := phi_nn 0 (contacts A s i)
  unfold phi at r
  nlinarith only [r, m, mul_nonneg (sub_nonneg.mpr a) c]

theorem full_or_small (h : Avoiding 6 18 A) (mx : ∀ i, deg A i ≤ 23) (e : A o v = 1)
    (ho : deg A o = 23) (hv : deg A v = 23) : common A o v = 6 ∨ common A o v ≤ 1 := by
  obtain ⟨b,n,cap⟩ := price23 h mx ho
  have r := red h e
  have sm := ds h e
  have m := missing_le h mx o v
  have g := gaps_nn h o v
  have t := dn h o v
  by_cases q : common A o v = 2
  · have z := edge_budget h e q 23 0 1
    have w := tax23 h mx cap (t:=0) (u:=1) (p:=1) q (by decide) (by decide) (by omega)
    have := fine_nn A o v 0 1
    norm_num [ho,hv,budgetE,phi] at z w
    omega
  by_cases q3 : common A o v = 3
  · have z := edge_budget h e q3 23 0 2
    have w := tax23 h mx cap (t:=0) (u:=2) (p:=0) q3 (by decide) (by decide) (by omega)
    have := fine_nn A o v 0 2
    norm_num [ho,hv,budgetE,phi] at z w
    omega
  by_cases q4 : common A o v = 4
  · have z := edge_budget h e q4 23 0 3
    have y := edge_budget h e q4 23 1 3
    have w := tax_four h cap (pages A o v)
    have := fine_nn A o v 0 3
    have := fine_nn A o v 1 3
    norm_num [ho,hv,budgetE,phi] at z y w
    exfalso
    linarith!
  by_cases q5 : common A o v = 5
  · have z := edge_budget h e q5 23 1 4
    have w := tax_five h mx cap (pages A o v)
    change _ ≤ missing A o v 23 at w
    have := fine_nn A o v 1 4
    norm_num [ho,hv,budgetE,phi] at z w
    exfalso
    linarith!
  omega

theorem full_loss (h : Avoiding 6 18 A) (mx : ∀ i, deg A i ≤ 23) (e : A o v = 1)
    (ho : deg A o = 23) (hv : deg A v = 23) (q : common A o v = 6) :
    missing A o v 23 ≤ 3 := by
  obtain ⟨_,_,cap⟩ := price23 h mx ho
  have z := edge_budget h e q 23 1 4
  have w := tax_five h mx cap (pages A o v)
  change _ ≤ missing A o v 23 at w
  have := fine_nn A o v 1 4
  have := gaps_nn h o v
  norm_num [ho,hv,budgetE,phi] at z w
  linarith!

theorem page_loss (mx : ∀ i, deg A i ≤ 23) {i : V} (hi : i ∈ pages A o v) :
    loss A 23 i ≤ missing A o v 23 :=
  single_le_sum (f:=loss A 23) (fun x _ => sub_nonneg.mpr (mx x)) hi

theorem independent (h : Avoiding 6 18 A) (mx : ∀ i, deg A i ≤ 23) (e : A o v = 1)
    (ho : deg A o = 23) (hv : deg A v = 23) (q : common A o v = 6)
    {i j : V} (hi : i ∈ pages A o v) (hj : j ∈ pages A o v) : A i j = 0 := by
  rcases h.binary i j with a|a
  · exact a
  have r := full_loss h mx e ho hv q
  have pi := (page_loss mx hi).trans r
  have pj := (page_loss mx hj).trans r
  obtain ⟨oi,vi⟩ := mem_redCommon.mp hi
  obtain ⟨oj,vj⟩ := mem_redCommon.mp hj
  have := four_bound h e oi oj vi vj a
  unfold loss at pi pj
  omega

theorem fine_bounds (h : Avoiding 6 18 A) (mx : ∀ i, deg A i ≤ 23) (e : A o v = 1)
    (ho : deg A o = 23) (hv : deg A v = 23) (q : common A o v = 6) :
    gaps A o v = 0 ∧ fine A o v 1 4 + 2*missing A o v 23 ≤ 6 ∧ fine A o v 1 5 ≤ 4 := by
  have t (u : ℤ) : ∑ i ∈ pages A o v, tax A (pages A o v) 23 1 u i = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have z : contacts A (pages A o v) i = 0 :=
      sum_eq_zero fun j hj => independent h mx e ho hv q hi hj
    simp [tax,z]
  have a := edge_budget h e q 23 1 4
  have b := edge_budget h e q 23 1 5
  rw [t] at a b
  norm_num [ho,hv,budgetE,phi] at a b
  have := gaps_nn h o v
  have := fine_nn A o v 1 5
  omega

theorem saturated (h : Avoiding 6 18 A) (mx : ∀ i, deg A i ≤ 23) (e : A o v = 1)
    (ho : deg A o = 23) (hv : deg A v = 23) (q : common A o v = 6)
    {i : V} (hi : i ∈ pages A o v) : common A o i = 6 ∧ common A v i = 6 := by
  have a := (fine_bounds h mx e ho hv q).1
  have z : D A o i + D A v i ≤ gaps A o v := single_le_sum
    (f:=fun j => D A o j + D A v j) (fun j _ => add_nonneg (dn h o j) (dn h v j)) hi
  obtain ⟨oi,vi⟩ := mem_redCommon.mp hi
  rw [red h oi,red h vi]
  have := dn h o i
  have := dn h v i
  omega
end LeapsInBounds.Proofs.BookRamsey719
