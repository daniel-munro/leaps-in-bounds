module

public import LeapsInBounds.Proofs.BookRamsey719.Square

@[expose] public section

/-!
# Counting paths of length at most two
-/

namespace LeapsInBounds.Proofs.BookRamsey719

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {s t : Finset V} {i j o : V}

def nb (A : Graph) (s : Finset V) (i : V) := s.filter fun j => A i j = 1
def fringe (A : Graph) (o : V) := redNeighbors A o \ good A o

@[simp] theorem mem_nb : j ∈ nb A s i ↔ j ∈ s ∧ A i j = 1 := mem_filter

theorem good_sub (A : Graph) (o : V) : good A o ⊆ redNeighbors A o := filter_subset _ _

theorem nb_sub (A : Graph) (s : Finset V) (i : V) : nb A s i ⊆ s := filter_subset _ _

theorem nb_mono (h : s ⊆ t) (A : Graph) (i : V) : nb A s i ⊆ nb A t i :=
  fun _ x => mem_nb.mpr ⟨h (mem_nb.mp x).1,(mem_nb.mp x).2⟩

theorem split_set (A : Graph) (o : V) (f : V → ℤ) :
    (∑ i ∈ fringe A o, f i) + ∑ i ∈ good A o, f i = ∑ i ∈ redNeighbors A o, f i :=
  sum_sdiff (good_sub A o)

theorem nb_pages (A : Graph) (o i : V) : nb A (redNeighbors A o) i = pages A o i := by
  ext
  simp [pages]

theorem nb_split (A : Graph) (o i : V) :
    nb A (fringe A o) i = pages A o i \ nb A (good A o) i := by
  ext j
  simp [pages,fringe]
  tauto

variable (h : Avoiding 6 18 A)
include h

theorem nb_sum (s : Finset V) (i : V) (f : V → ℤ) :
    ∑ x ∈ nb A s i, f x = ∑ x ∈ s, A i x * f x := by
  rw [nb, sum_filter]
  exact sum_congr rfl fun x _ => by rcases h.binary i x with e|e <;> simp [e]

theorem nb_card (s : Finset V) (i : V) :
    ((nb A s i).card:ℤ) = contacts A s i := by
  simpa [contacts] using nb_sum h s i (fun _ => 1)

theorem fringe_card (ho : deg A o = 23) :
    ((fringe A o).card:ℤ) = 23 - (good A o).card := by
  have a := split_set A o fun _ => 1
  rw [sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,card_redNeighbors h,ho] at a
  omega

theorem fringe_degree (hi : i ∈ good A o) :
    ((nb A (fringe A o) i).card:ℤ) = 6 - count A o i := by
  rw [nb_card h]
  have a := split_set A o (A i)
  change contacts A (fringe A o) i + count A o i = contacts A (redNeighbors A o) i at a
  rw [contacts_nei h, (mem_good.mp hi).2.2] at a
  omega

theorem contacts_le (sub : s ⊆ t) (x : V) : contacts A s x ≤ contacts A t x :=
  sum_le_sum_of_subset_of_nonneg sub fun y _ _ => nonneg h x y

theorem exchange (s t : Finset V) :
    ∑ i ∈ s, contacts A t i = ∑ j ∈ t, contacts A s j := by
  unfold contacts
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => h.symm i j

theorem second_total (s : Finset V) (i : V) :
    ∑ x ∈ s, contacts A (nb A s i) x = ∑ x ∈ s, A i x * contacts A s x := by
  rw [exchange h, nb_sum h]

theorem contact_one (i : V) (s : Finset V) :
    contacts A (nb A s i) i = contacts A s i := by
  rw [← nb_card h s i, contacts]
  have e (x) (hx : x ∈ nb A s i) : A i x = 1 := (mem_nb.mp hx).2
  rw [sum_congr rfl e, sum_const,nsmul_eq_mul,mul_one]

theorem at_most_one (ho : deg A o = 23) (hi : i ∈ good A o)
    (hj : j ∈ good A o) (ne : i ≠ j) :
    contacts A (nb A (good A o) i) j ≤ 1 := by
  rw [← nb_card h]
  have q : (nb A (nb A (good A o) i) j).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    simp only [mem_nb] at hx
    obtain ⟨⟨gx,ix⟩,jx⟩ := hx
    simp only [mem_nb] at hy
    obtain ⟨⟨gy,iy⟩,jy⟩ := hy
    by_contra! xy
    exact no_square h ho hi gx hj gy ix (flip h jx) jy (flip h iy) ne xy
  exact_mod_cast q

variable (mx : ∀ i, deg A i ≤ 23) (ho : deg A o = 23)
include mx ho

theorem dist_two (hi : i ∈ good A o) (hj : j ∈ good A o) (ne : i ≠ j) :
    A i j + contacts A (nb A (good A o) i) j ≤ 1 := by
  rcases h.binary i j with e|e
  · simpa only [e,zero_add] using at_most_one h ho hi hj ne
  have z : contacts A (nb A (good A o) i) j = 0 := by
    refine sum_eq_zero fun x hx => ?_
    obtain ⟨gx,ix⟩ := mem_nb.mp hx
    exact no_triangle h mx ho hi hj gx e ix
  omega

theorem dist_budget (hi : i ∈ good A o) :
    ∑ j ∈ good A o, A i j * count A o j ≤ (good A o).card - (1:ℤ) := by
  let s := good A o
  have per (j : V) (hj : j ∈ s) : A i j + contacts A (nb A s i) j ≤
      1 + (if i = j then count A o i-1 else 0) := by
    by_cases ne : i = j
    · subst j; simp [contact_one h, h.loopless, count, s]
    rw [ite_eq_right ne, add_zero]
    exact dist_two h mx ho hi hj ne
  have r := sum_le_sum per
  rw [sum_add_distrib,sum_add_distrib,second_total h,sum_const,nsmul_eq_mul,
      sum_ite_eq,ite_eq_left hi] at r
  change count A o i + (∑ j ∈ s, A i j * count A o j) ≤ (s.card : ℤ)*1 + (count A o i-1) at r
  unfold s at r
  omega

theorem weak_degree (hi : i ∈ good A o) : 3*count A o i ≤ (good A o).card - (1:ℤ) := by
  refine le_trans ?_ (dist_budget h mx ho hi)
  rw [count,contacts,mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (count_range h mx ho hx).1 (nonneg h i x)
end LeapsInBounds.Proofs.BookRamsey719
