import LeapsInBounds.Proofs.A21L45.Geometry
namespace A21L45
open Finset LeapsInBounds.BinaryCode
set_option maxHeartbeats 1500000

def wt (u : Word) := ∑ a, bit (u a)
def parity (u : Word) : Word := fun a =>
  if a = 0 then decide ((wt u - bit (u 0)) % 2 = 1) else u a

theorem wt_even (u : Word) : wt (parity u) % 2 = 0 := by
  have h (a : J) : bit (parity u a) = bit (u a) +
      if a = 0 then (wt u - bit (u 0)) % 2 - bit (u 0) else 0 := by
    by_cases e : a = 0
    · subst a; simp only [parity,ite_true]
      rcases Int.emod_two_eq_zero_or_one (wt u - bit (u 0)) with f|f <;> rw [f] <;> simp [bit]
    · simp [parity,e]
  have eq := sum_congr (s₁ := univ) rfl (fun a _ => h a)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at eq
  change wt (parity u) = wt u + _ at eq
  omega

theorem norm_bound (u v : Word) (h : 10 ≤ dist u v) :
    10 ≤ dist (parity u) (parity v) ∧ dist (parity u) (parity v) % 2 = 0 := by
  have q (a b : Bool) : bit (a ^^ b) = bit a + bit b - 2*(bit a * bit b) := by
    cases a <;> cases b <;> decide
  have e : dist (parity u) (parity v) = wt (parity u) + wt (parity v) -
      2 * ∑ j, bit (parity u j)*bit (parity v j) := by
    simp only [dist,wt,q,sum_sub_distrib,sum_add_distrib,← mul_sum]
  have l (a : J) : bit (u a ^^ v a) ≤ bit (parity u a ^^ parity v a) + if a=0 then 1 else 0 := by
    by_cases eq : a=0
    · rw [ite_eq_left eq]; have := bit_bounds (u a ^^ v a); have := bit_bounds (parity u a ^^ parity v a); omega
    · simp [parity,eq]
  have z := sum_le_sum (s := univ) (fun a _ => l a)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at z
  change dist u v ≤ dist (parity u) (parity v) + 1 at z
  have := wt_even u; have := wt_even v; omega

def encode (u : J → Fin 2) : Word := fun a => decide (u a = 1)
theorem encoded (u v : J → Fin 2) : dist (encode u) (encode v) = (hammingDist u v : ℤ) := by
  have q : ∀ a b : Fin 2, bit (decide (a = 1) ^^ decide (b = 1)) = if a ≠ b then 1 else 0 := by decide +kernel
  simp only [dist,encode,q,sum_boole,hammingDist]

/-- Only the threshold is preserved, not the original distance profile. -/
theorem normalize (bad : ¬ UpperBound 21 10 45) : ∃ x : Code, Good x := by
  unfold UpperBound at bad; push Not at bad
  obtain ⟨C,hC,large⟩ := bad
  let e := C.equivFin.symm
  let f (i : R) := e (Fin.castLE (show 46 ≤ C.card by omega) i)
  refine ⟨fun i => parity (encode (f i).val), ?_⟩
  intro i j ne
  apply norm_bound; rw [encoded]
  have w : (f i).val ≠ (f j).val := by
    intro eq; apply ne; apply Fin.ext
    exact congrArg (@Fin.val C.card) (e.injective (Subtype.ext eq : f i = f j))
  exact_mod_cast hC _ (f i).property _ (f j).property w
end A21L45