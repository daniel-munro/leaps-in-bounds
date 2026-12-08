module

public import LeapsInBounds.Proofs.BookRamseyGen.Rows

/-!
# R(B_m, B_n) <= N, generic cell: every actual pair is admissible

For `u ≠ v` the deficit `tN u v` lies in `p.tvals (cl u) (cl v) (colN u v)`: it is at most the cap (6 or 10,
and the fixed row deficits of refined classes), and its four page counts are non-negative.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Cell] [Fintype V] [DecidableEq V] [LinearOrder V] in
theorem ar_nonneg (u w : V) : 0 ≤ ar G u w := by unfold ar; split_ifs <;> norm_num

omit [Cell] [Fintype V] [LinearOrder V] in
theorem ab_nonneg (u w : V) : 0 ≤ ab G u w := by
  unfold ab ar
  by_cases h : w = u
  · subst w; simp
  · simp only [h, ite_false]; split_ifs <;> norm_num

omit [LinearOrder V] in
theorem tdef_symm (u v : V) : tdef G u v = tdef G v u := by
  have h1 : cRR G u v = cRR G v u := by simp only [cRR]; apply sum_congr rfl; intro w _; ring
  have h2 : cBB G u v = cBB G v u := by simp only [cBB]; apply sum_congr rfl; intro w _; ring
  simp only [tdef, h1, h2, ar_symm G u v, ab_symm G u v]

omit [LinearOrder V] in
theorem tdef_le_rho (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m)
    (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n) (u v : V) : tdef G u v ≤ rhoAct G u :=
  single_le_sum (fun w _ => tdef_nonneg G red blue u w) (mem_univ v)

omit [LinearOrder V] in
theorem tN_cast (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m)
    (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n) (u v : V) : (tN G u v : ℤ) = tdef G u v :=
  Int.toNat_of_nonneg (tdef_nonneg G red blue u v)

omit [LinearOrder V] in
theorem pair_adm {p : Prof} {cl : V → ℕ} (F : Fits G p cl) {u v : V} (ne : u ≠ v) :
    tN G u v ∈ p.tvals (cl u) (cl v) (colN G u v) := by
  have ht := tN_cast G F.red F.blue u v
  unfold Prof.tvals
  rw [List.mem_filter, List.mem_range]
  constructor
  · -- the cap
    have base : (tN G u v : ℤ) ≤ (if colN G u v = 1 then CR else CB : ℕ) := by
      rw [ht]
      by_cases adj : G.Adj u v
      · have h1 : ar G u v = 1 := by simp [ar, adj]
        have h2 : ab G u v = 0 := by rw [ab_of_ne G ne, h1]; ring
        have c : 0 ≤ cRR G u v := sum_nonneg (fun w _ => mul_nonneg (ar_nonneg G u w) (ar_nonneg G v w))
        simp only [colN, adj, ite_true, tdef, h1, h2]; linarith
      · have h1 : ar G u v = 0 := by simp [ar, adj]
        have h2 : ab G u v = 1 := by rw [ab_of_ne G ne, h1]; ring
        have c : 0 ≤ cBB G u v := sum_nonneg (fun w _ => mul_nonneg (ab_nonneg G u w) (ab_nonneg G v w))
        simp only [colN, adj, ite_false, show ¬ ((0 : ℕ) = 1) from by decide, tdef, h1, h2]
        linarith
    have ra : ∀ r, p.r (cl u) = some r → (tN G u v : ℤ) ≤ r := by
      intro r hr; rw [ht, ← F.hr u r hr]; exact tdef_le_rho G F.red F.blue u v
    have rb : ∀ r, p.r (cl v) = some r → (tN G u v : ℤ) ≤ r := by
      intro r hr; rw [ht, tdef_symm, ← F.hr v r hr]; exact tdef_le_rho G F.red F.blue v u
    unfold Prof.cap
    cases h1 : p.r (cl u) <;> cases h2 : p.r (cl v) <;> simp only [Nat.lt_succ_iff, le_min_iff] <;>
      first
      | (refine ⟨⟨?_, ?_⟩, ?_⟩ <;> [exact_mod_cast base; exact_mod_cast ra _ h1; exact_mod_cast rb _ h2])
      | (refine ⟨?_, ?_⟩ <;> [exact_mod_cast base; exact_mod_cast rb _ h2])
      | (refine ⟨?_, ?_⟩ <;> [exact_mod_cast base; exact_mod_cast ra _ h1])
      | exact_mod_cast base
  · -- the four page counts are non-negative
    have e := counts_eq G p cl F.hdeg F.hN ne (tN G u v) ht
    unfold Prof.countsOk
    rw [show (if G.Adj u v then 1 else 0) = colN G u v from rfl] at e
    rw [e]
    have n1 : 0 ≤ cRR G u v := sum_nonneg (fun w _ => mul_nonneg (ar_nonneg G u w) (ar_nonneg G v w))
    have n2 : 0 ≤ cBB G u v := sum_nonneg (fun w _ => mul_nonneg (ab_nonneg G u w) (ab_nonneg G v w))
    have n3 : 0 ≤ cRB G u v := sum_nonneg (fun w _ => mul_nonneg (ar_nonneg G u w) (ab_nonneg G v w))
    have n4 : 0 ≤ cBR G u v := sum_nonneg (fun w _ => mul_nonneg (ab_nonneg G u w) (ar_nonneg G v w))
    simp [n1, n2, n3, n4]

end LeapsInBounds.Proofs.BookRamseyGen
