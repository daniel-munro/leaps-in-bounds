module

public import LeapsInBounds.Proofs.C1794.Six

/-!
A second moment dichotomy from the independent audit, counted on ordered
pairs with the diagonal. No division and no classification of links.
-/
@[expose] public section
namespace C1794
open Finset

theorem sq_cross {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : α → Finset β) (g : β → Finset α)
    (mem : ∀ i r, r ∈ f i ↔ i ∈ g r) :
    (∑ i, ∑ j, (f i ∩ f j).card * (f i ∩ f j).card) =
    ∑ r, ∑ s, (g r ∩ g s).card * (g r ∩ g s).card := by
  have sq {γ : Type} [Fintype γ] [DecidableEq γ] (U : Finset γ) :
      U.card * U.card = ∑ a : γ, ∑ b : γ, if a ∈ U ∧ b ∈ U then 1 else 0 := by
    have v (a : γ) : (∑ b : γ, if a ∈ U ∧ b ∈ U then 1 else 0) =
        if a ∈ U then U.card else 0 := by
      by_cases m : a ∈ U
      · simp only [m,true_and,ite_true]
        rw [← sum_filter,← card_eq_sum_ones]
        simp
      · simp [m]
    simp_rw [v]
    rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,filter_mem_eq_inter,univ_inter]
  simp_rw [sq]
  have reorder {A B : Type} [Fintype A] [Fintype B] (t : A → A → B → B → ℕ) :
      (∑ i, ∑ j, ∑ r, ∑ s, t i j r s) = ∑ r, ∑ s, ∑ i, ∑ j, t i j r s := by
    have swap (k : A → B → B → ℕ) :
        (∑ i, ∑ r, ∑ s, k i r s) = ∑ r, ∑ s, ∑ i, k i r s := by
      rw [sum_comm]
      exact sum_congr rfl fun r _ => sum_comm
    simp_rw [swap (t _)]
    exact swap _
  rw [reorder]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [mem_inter,mem,and_assoc,and_left_comm]

namespace Link
variable {S : Matrix} (h : Link S)
include h

theorem row_lower (r : Row) :
    244 ≤ ∑ s, occ S (row S r) s * occ S (row S r) s := by
  let k := occ S (row S r)
  have count : ∑ s, k s = 56 := by unfold k; rw [h.inc_sum,h.balance]
  have diag : k r = 8 := by simp [k,occ,h.balance]
  have l (s : Row) (_ : s ∈ univ.erase r) : 7*k s ≤ k s * k s + 12 := by
    by_cases b : 7 ≤ k s
    · have := Nat.mul_le_mul_right (k s) b
      omega
    have t : k s = 0 ∨ k s = 1 ∨ k s = 2 ∨ k s = 3 ∨
        k s = 4 ∨ k s = 5 ∨ k s = 6 := by omega
    rcases t with z|z|z|z|z|z|z <;> rw [z]
    all_goals decide
  have b := sum_le_sum l
  have m := sum_erase_add univ k (mem_univ r)
  have n := sum_erase_add univ (fun s => k s * k s) (mem_univ r)
  rw [diag,count] at m
  rw [diag] at n
  rw [← mul_sum,sum_add_distrib,sum_const,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_fin,Nat.nsmul_eq_mul] at b
  change 244 ≤ ∑ s, k s * k s
  omega

theorem point_upper (light : ∀ i j, i ≠ j → multL S i j ≤ 4) (i : Point) :
    (∑ j, multL S i j * multL S i j) ≤ 212 := by
  have p (j : Point) (hj : j ∈ univ.erase i) :
      multL S i j * multL S i j = 9 + 7 * extra S i j := by
    have b := light i j (mem_erase.mp hj).1.symm
    have d := h.pair_eq i j
    have op : extra S i j = 0 ∨ extra S i j = 1 := by omega
    rcases op with e|e <;> rw [d,e]
  rw [← sum_erase_add _ _ (mem_univ i),sum_congr rfl p,sum_add_distrib,← mul_sum,
      h.excess,sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
      show multL S i i = 7 by simp [multL,h.weight]]
  decide

theorem heavy : ∃ i j, i ≠ j ∧ 5 ≤ multL S i j := by
  by_contra no
  have light (i j : Point) (ne : i ≠ j) : multL S i j ≤ 4 := by
    by_contra bad
    exact no ⟨i,j,ne,by omega⟩
  have lo := sum_le_sum (s:=univ) (fun r _ => h.row_lower r)
  have hi := sum_le_sum (s:=univ) (fun i _ => h.point_upper light i)
  have eq := sq_cross S (row S) (fun _ _ => row_iff.symm)
  rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at lo hi
  unfold occ at lo
  unfold multL at hi
  rw [sum_comm] at lo
  rw [eq] at hi
  exact (by decide : ¬(14*244:ℕ) ≤ 16*212) (lo.trans hi)

theorem five_or_twins : (∃ x y, multL S x y = 5) ∨ (∃ x y, x ≠ y ∧ S x = S y) := by
  obtain ⟨x,y,ne,ge⟩ := h.heavy
  by_cases twins : S x = S y
  · exact .inr ⟨x,y,ne,twins⟩
  · exact .inl ⟨x,y,le_antisymm (h.cap twins) ge⟩

end Link
end C1794
