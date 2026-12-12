module

public import LeapsInBounds.Proofs.U10.High
public import LeapsInBounds.Proofs.U10.Low
import Mathlib.Tactic.NormNum

/-!
# Ten points determine at most twenty unit distances

Schade (1993) determined the exact value. Here the eight- and nine-point
bounds reduce a hypothetical counterexample to two local obstructions.
Deleting a vertex of degree three would leave a four-regular graph on nine
vertices. Otherwise every degree is at least four, and the degree sum
forces at least one vertex with five or more neighbors.
-/

namespace LeapsInBounds.Proofs.UnitDistanceTen
open Finset U10 LeapsInBounds.UnitDistance

private theorem regular_nine {t : Finset Plane} (ht : t.card = 9)
    (he : 18 ≤ unitPairs t) : ∀ x ∈ t, (near x t).card = 4 := by
  have eq := UnitDistanceNine.upper t ht
  have lower (x : Plane) (hx : x ∈ t) : 4 ≤ (near x t).card := by
    have small := UnitDistanceEight.upper (t.erase x) (by rw [card_erase_of_mem hx, ht])
    have := erase_count t hx
    omega
  intro v hv
  by_contra hne
  have hlt : 4 < (near v t).card := lt_of_le_of_ne (lower v hv) (Ne.symm hne)
  have strict := Finset.sum_lt_sum (s := t) (f := fun _ => 4)
    (g := fun x => (near x t).card) lower ⟨v,hv,hlt⟩
  rw [degree_sum] at strict
  simp only [Finset.sum_const, smul_eq_mul, ht] at strict
  omega

public theorem upper : UnitDistance.UpperBound 10 20 := by
  classical
  intro s hs
  by_contra! he
  have minimum (x : Plane) (hx : x ∈ s) : 4 ≤ (near x s).card := by
    by_contra! hsmall
    have ht : (s.erase x).card = 9 := by rw [card_erase_of_mem hx, hs]
    have upper9 := UnitDistanceNine.upper _ ht
    have count := erase_count s hx
    have hd : (near x s).card = 3 := by omega
    have same : near x (s.erase x) = near x s := by
      ext y
      simp only [mem_near, mem_erase]
      exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨fun hxy => by
        have := h.2
        rw [hxy, dist_self] at this
        norm_num at this, h.1⟩,h.2⟩⟩
    exact low_impossible ht (notMem_erase _ _) (by rw [same, hd])
      (regular_nine ht (by omega))
  by_cases high : ∃ o ∈ s, 5 ≤ (near o s).card
  · obtain ⟨o, ho, hd⟩ := high
    exact high_impossible hs ho minimum hd
  push Not at high
  have bound : ∀ x ∈ s, (near x s).card ≤ 4 := fun x hx => Nat.le_of_lt_succ (high x hx)
  have total := Finset.sum_le_sum bound
  rw [degree_sum] at total
  simp only [Finset.sum_const, smul_eq_mul, hs] at total
  omega

end LeapsInBounds.Proofs.UnitDistanceTen
