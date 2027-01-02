module

public import LeapsInBounds.Proofs.BookRamsey719.Root

@[expose] public section

/-!
# Charging edges in the red neighbourhood
-/

namespace LeapsInBounds.Proofs.BookRamsey719

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {k : ℤ} {o : V}

def truncated (A : Graph) (k t : ℤ) (i : V) := min (loss A k i) t
def partialLoss (A : Graph) (k t : ℤ) (o : V) := ∑ i ∈ redNeighbors A o, truncated A k t i

theorem triangle (h : Avoiding 6 18 A) {x y z : V}
    (xy : A x y = 1) (xz : A x z = 1) (yz : A y z = 1) :
    deg A x + deg A y + deg A z ≤ 71 := by
  have r := BookRamseyRow4.tri_sum h x y z
  norm_num at r
  linarith [h.red_cap _ _ xy, h.red_cap _ _ xz, h.red_cap _ _ yz]

/-- Each neighbour is in at most six ordered pairs in either position. -/
theorem charge (h : Avoiding 6 18 A) (mx : ∀ i, deg A i ≤ k) (ko : deg A o = k)
    (t : ℤ) (tn : 0 ≤ t) (td : t ≤ 3*k-71) :
    t*(6*k-spent A o) ≤ 12*partialLoss A k t o := by
  let s := redNeighbors A o
  let f := truncated A k t
  have nn (x : V) : 0 ≤ f x := le_min (sub_nonneg.mpr (mx x)) tn
  have sc : (s.card:ℤ) = k := (card_redNeighbors h o).trans ko
  have pt (i : V) (hi : i ∈ s) (j : V) (hj : j ∈ s) :
      t*A i j ≤ A i j * f i + A i j * f j := by
    rcases h.binary i j with e|e
    · simp [e]
    have z := triangle h (mem_redNeighbors.mp hi) (mem_redNeighbors.mp hj) e
    rw [e, mul_one, one_mul, one_mul]
    dsimp [f, truncated, loss]
    have := mx i
    have := mx j
    omega
  have z := sum_le_sum (s:=s) fun i hi => sum_le_sum (s:=s) fun j hj => pt i hi j hj
  have cc (i : V) (hi : i ∈ s) : contacts A s i = 6 - D A o i := by
    rw [contacts_nei h, red h (mem_redNeighbors.mp hi)]
  have u : (∑ i ∈ s, ∑ j ∈ s, A i j) = 6*k-spent A o := by
    change ∑ i ∈ s, contacts A s i = _
    rw [sum_congr rfl cc, sum_sub_distrib, sum_const, nsmul_eq_mul, sc, mul_comm k,
      show (∑ i ∈ s, D A o i) = spent A o from spent_nei h o]
  have q : (∑ i ∈ s, ∑ j ∈ s, A i j * f i) = ∑ i ∈ s, contacts A s i * f i := by
    simp only [contacts, sum_mul]
  have r : (∑ i ∈ s, contacts A s i * f i) ≤ 6*partialLoss A k t o := by
    rw [partialLoss, mul_sum]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (nn i)
    rw [cc i hi]
    exact sub_le_self _ (dn h o i)
  simp only [sum_add_distrib, ← mul_sum] at z
  rw [u, q, contacts_trans s h f] at z
  linarith only [r,z]

theorem partial_le (h : Avoiding 6 18 A) (k t : ℤ) (o : V) :
    partialLoss A k t o ≤ near A k o := by
  rw [← near_nei h]
  exact sum_le_sum fun i _ => min_le_left _ _
end LeapsInBounds.Proofs.BookRamsey719
