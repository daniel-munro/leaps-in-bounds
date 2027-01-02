import Mathlib.Tactic

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Fringe38
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000


section
variable {α β : Type} [DecidableEq β]

theorem incidence (I : Finset α) (A : α → Finset β) (S : Finset β) :
    ∑ i ∈ I, (A i ∩ S).card = ∑ b ∈ S, (I.filter fun i => b ∈ A i).card := by
  have eq (i : α) : A i ∩ S = S.filter (· ∈ A i) := by
    ext x
    simp [and_comm]
  simp only [eq,card_filter]
  exact sum_comm

theorem sumInc (I : Finset α) (A : α → Finset β) (S : Finset β) (f : β → ℤ) :
    ∑ i ∈ I, ∑ b ∈ A i ∩ S, f b =
      ∑ b ∈ S, ((I.filter fun i => b ∈ A i).card : ℤ) * f b := by
  have eq (i : α) : A i ∩ S = S.filter (· ∈ A i) := by
    ext x
    simp [and_comm]
  simp only [eq,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [← sum_filter, sum_const,nsmul_eq_mul]

theorem countInc (I : Finset α) (A : α → Finset β) (S : Finset β)
    (n : ℕ) (h : ∀ b ∈ S, (I.filter fun i => b ∈ A i).card = n) :
    ∑ i ∈ I, (A i ∩ S).card = S.card * n := by
  rw [incidence,sum_congr rfl h,sum_const,smul_eq_mul]

theorem counted [Fintype β] (I : Finset α) (A : α → Finset β) (f : β → ℤ) :
    ∑ i ∈ I, ∑ b ∈ A i, f b =
      ∑ b, ((I.filter fun i => b ∈ A i).card : ℤ) * f b := by
  simpa using sumInc I A univ f

theorem sumCards [Fintype β] (I : Finset α) (A : α → Finset β) :
    ∑ i ∈ I, (A i).card = ∑ b, (I.filter fun i => b ∈ A i).card := by
  simpa using incidence I A univ

theorem piece_sum {s : Finset β} (f : β → ℤ) {x : β}
    (hx : x ∈ s) (c : ℤ) (h : ∀ y ∈ s, y ≠ x → f y = c) :
    ∑ y ∈ s, f y = f x + (s.card-1 : ℤ)*c := by
  rw [← add_sum_erase _ _ hx]
  have e : ∑ y ∈ s.erase x, f y = ∑ _y ∈ s.erase x, c :=
    sum_congr rfl (fun y hy => h _ (mem_erase.mp hy).2 (mem_erase.mp hy).1)
  rw [e,sum_const,nsmul_eq_mul,card_erase_of_mem hx,
    Nat.cast_sub (card_pos.mpr ⟨_,hx⟩ : 1 ≤ s.card),Nat.cast_one]

end
