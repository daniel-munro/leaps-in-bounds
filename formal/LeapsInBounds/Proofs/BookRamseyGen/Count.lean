module

public import LeapsInBounds.Proofs.BookRamseyGen.States

/-!
# R(B_m, B_n) <= N, generic cell: a graph fits a profile; its states are admissible

`Fits G p cl` bundles what a graph and a class map must satisfy for the counting model of profile `p`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

structure Fits (p : Prof) (cl : V → ℕ) : Prop where
  hk : p.k ≤ 15
  hcl : ∀ v, cl v < p.k
  hsz : ∀ b, b < p.k → (#(univ.filter (fun v => cl v = b)) : ℤ) = p.h b
  hdeg : ∀ u, degR G u = p.d (cl u)
  hN : (Fintype.card V : ℤ) = NV
  red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m
  blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n
  hr : ∀ u r, p.r (cl u) = some r → rhoAct G u = r

omit [Cell] in
theorem list_range_sum_nat (g : ℕ → ℕ) (k : ℕ) : ((List.range k).map g).sum = ∑ b ∈ range k, g b := by
  induction k with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

omit [Cell] [DecidableEq V] [LinearOrder V] in
theorem degR_card (u : V) : degR G u = (#(univ.filter (fun w => G.Adj u w)) : ℤ) := by
  simp only [degR, ar, card_filter, Nat.cast_sum]
  apply sum_congr rfl; intro w _; split_ifs <;> simp

omit [Cell] [DecidableEq V] [LinearOrder V] in
theorem stOf_sum (cl : V → ℕ) (k : ℕ) (hcl : ∀ v, cl v < k) (u : V) :
    (stOf G cl k u).sum = #(univ.filter (fun w => G.Adj u w)) := by
  rw [stOf, list_range_sum_nat]
  rw [card_eq_sum_card_fiberwise (f := cl) (t := range k) (fun w _ => mem_range.mpr (hcl w))]
  apply sum_congr rfl
  intro b _
  rw [filter_filter]

omit [Cell] [LinearOrder V] in
theorem stOf_le (cl : V → ℕ) (u : V) (b : ℕ) :
    #(univ.filter (fun w => G.Adj u w ∧ cl w = b)) + (if b = cl u then 1 else 0) ≤
      #(univ.filter (fun v => cl v = b)) := by
  by_cases hb : b = cl u
  · rw [ite_eq_left hb]
    have : univ.filter (fun w => G.Adj u w ∧ cl w = b) ⊆ (univ.filter (fun v => cl v = b)).erase u := by
      intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw
      simp only [mem_erase, mem_filter, mem_univ, true_and]
      exact ⟨fun h => G.loopless.irrefl u (h ▸ hw.1), hw.2⟩
    have hu : u ∈ univ.filter (fun v => cl v = b) := by simp [hb]
    have := card_le_card this
    rw [card_erase_of_mem hu] at this
    have : 0 < #(univ.filter (fun v => cl v = b)) := card_pos.mpr ⟨u, hu⟩
    omega
  · rw [ite_eq_right hb, add_zero]
    exact card_le_card (fun w hw => by simp only [mem_filter, mem_univ, true_and] at hw ⊢; exact hw.2)

/-- Every vertex's red-neighbour vector is one of the enumerated admissible states of its class. -/
theorem stOf_mem_states {p : Prof} {cl : V → ℕ} (F : Fits G p cl) (u : V) :
    stOf G cl p.k u ∈ p.states (cl u) := by
  unfold Prof.states
  rw [List.mem_filter]
  constructor
  · apply mem_comps
    · rw [stOf]
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro b hb
      have hb' := List.mem_range.mp hb
      have h1 := stOf_le G cl u b
      have h2 := F.hsz b hb'
      unfold Prof.bound
      have : (#(univ.filter (fun v => cl v = b))) = p.h b := by exact_mod_cast h2
      split_ifs at h1 ⊢ <;> omega
    · rw [stOf_sum G cl p.k F.hcl u]
      have h := F.hdeg u
      rw [degR_card, Prof.d] at h
      exact_mod_cast h
  · have e := rhoAct_eq_prof G p cl F.hcl F.hsz F.hdeg F.hN u
    unfold Prof.stateOk
    cases hr : p.r (cl u) with
    | some r =>
      have := F.hr u r hr
      simp only [decide_eq_true_eq]
      rw [← e, this]
    | none =>
      obtain ⟨z, hz⟩ := rhoAct_par G u
      have nn : 0 ≤ rhoAct G u := sum_nonneg (fun v _ => tdef_nonneg G F.red F.blue u v)
      have hd := F.hdeg u
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [← e, parBit, ← hd, ← F.hN, hz]
      omega

end LeapsInBounds.Proofs.BookRamseyGen
