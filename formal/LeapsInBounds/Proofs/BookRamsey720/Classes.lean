module

public import LeapsInBounds.Proofs.BookRamsey720.Levels

@[expose] public section

/-!
# The two degree classes and their incidences
-/

namespace LeapsInBounds.Proofs.BookRamsey720

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {i j : V}

def low (A : Graph) : Finset V := univ.filter fun i => deg A i = 22
def high (A : Graph) : Finset V := univ.filter fun i => deg A i = 23
def inside (A : Graph) := ∑ i ∈ low A, near A 23 i

@[simp] theorem mem_low : i ∈ low A ↔ deg A i = 22 := by simp [low]
@[simp] theorem mem_high : i ∈ high A ↔ deg A i = 23 := by simp [high]

theorem sum_eq_of_nonneg {s : Finset V} (f : V → ℤ)
    (nn : ∀ i ∈ s, 0 ≤ f i) (sm : ∑ i ∈ s, f i = 0) (hi : i ∈ s) : f i = 0 := by
  have u := single_le_sum nn hi
  exact le_antisymm (u.trans_eq sm) (nn i hi)

theorem sum_pair {s : Finset V} {f : V → ℤ} (nn : ∀ x ∈ s, 0 ≤ f x)
    (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) : f i + f j ≤ ∑ x ∈ s, f x := by
  have sub : ({i,j} : Finset V) ⊆ s := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  have e := sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun x hx _ => nn x hx)
  simpa [ne] using e

theorem num_contacts (A : Graph) (s : Finset V) (i : V) (h : Avoiding 6 19 A) :
    contacts A s i = ((s.filter fun x => A i x = 1).card : ℤ) := by
  rw [← sum_boole]
  unfold contacts
  refine sum_congr rfl fun x _ => ?_
  rcases h.binary i x with e|e <;> simp [e]

variable (h : Avoiding 6 19 A)
include h

theorem sum_split (f : V → ℤ) : (∑ i ∈ low A, f i) + (∑ i ∈ high A, f i) = ∑ i, f i := by
  have e : high A = univ \ low A := by
    ext i
    simp only [mem_high, mem_sdiff, mem_univ, true_and, mem_low]
    have := levels h i
    omega
  rw [e, add_comm, sum_sdiff (subset_univ _)]

theorem sum_low (f : V → ℤ) : ∑ i ∈ low A, f i = ∑ i, loss A 23 i * f i := by
  rw [low, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rcases levels h i with e|e <;> simp [loss,e]

theorem low_card : ((low A).card : ℤ) = mass A 23 := by
  simpa [mass] using sum_low h (fun _ => (1:ℤ))

theorem high_card : ((high A).card : ℤ) = 55 - mass A 23 := by
  have r := sum_split h (fun _ => (1:ℤ))
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin, low_card h] at r
  omega

theorem low_contacts (i : V) : contacts A (low A) i = near A 23 i := by
  rw [contacts, sum_low h]
  exact sum_congr rfl fun x _ => mul_comm _ _

theorem low_count (i : V) : ∑ j ∈ low A, A i j = near A 23 i := low_contacts h i

theorem high_count (i : V) : ∑ j ∈ high A, A i j = deg A i - near A 23 i := by
  have r := sum_split h (A i)
  rw [low_count h] at r
  change _ + _ = deg A i at r
  omega

theorem total_near : ∑ i, near A 23 i = 22 * mass A 23 := by
  simp_rw [← low_contacts h]
  rw [contacts_sum _ h]
  have e : ∑ i ∈ low A, deg A i = ∑ _ ∈ low A, (22:ℤ) := sum_congr rfl fun _ hi => mem_low.mp hi
  rw [e, sum_const, nsmul_eq_mul, low_card h, mul_comm]

theorem high_near_sum : ∑ i ∈ high A, near A 23 i = 22*mass A 23 - inside A := by
  have e := sum_split h (near A 23)
  rw [total_near h] at e
  unfold inside
  omega

theorem inside_even : Even (inside A) := by
  let f := fun i j => loss A 23 i * (A i j * loss A 23 j)
  have fs (x y) : f x y = f y x := by dsimp [f]; rw [h.symm x y]; ring
  have fd (x) : f x x = 0 := by simp [f,h.loopless]
  unfold inside
  rw [sum_low h]
  simp only [near, mul_sum]
  exact BookRamsey520.even_sym_sum f fs fd

theorem near_lt (li : deg A i = 22) : near A 23 i < mass A 23 := by
  have z := near_le h (cap h) i
  simp only [loss,li] at z
  omega

theorem near_nonneg (i : V) : 0 ≤ near A 23 i := near_nn h (cap h) i

theorem low_hit (pos : 0 < near A 23 i) : ∃ j ∈ low A, A i j = 1 := by
  by_contra! bad
  have z : ∑ j ∈ low A, A i j = 0 := by
    refine sum_eq_zero fun j hj => ?_
    exact (h.binary i j).resolve_right (bad j hj)
  rw [low_count h] at z
  omega

theorem no_low (z : near A 23 i = 0) (lj : deg A j = 22) : A i j = 0 :=
  sum_eq_of_nonneg (A i) (fun x _ => nonneg h i x) ((low_count h i).trans z) (mem_low.mpr lj)

theorem all_other (li : deg A i = 22) (cnt : near A 23 i = mass A 23 - 1)
    (lj : deg A j = 22) (ne : i ≠ j) : A i j = 1 := by
  let f := fun x => (1:ℤ) - A i x
  have f0 (x) (_ : x ∈ low A) : 0 ≤ f x := sub_nonneg.mpr (bit h i x)
  have r := sum_pair f0 (mem_low.mpr li) (mem_low.mpr lj) ne
  dsimp [f] at r
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, low_card h, low_count h, h.loopless] at r
  have := bit h i j
  omega

end LeapsInBounds.Proofs.BookRamsey720
