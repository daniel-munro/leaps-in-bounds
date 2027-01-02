module

public import LeapsInBounds.Proofs.BookRamsey720.Centre

@[expose] public section

/-!
# The four units of slack at the universal low vertex cannot be assigned
-/

namespace LeapsInBounds.Proofs.BookRamsey720

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {i j x u : V}

variable (h : Avoiding 6 19 A) (m : mass A 23 = 5) (t : inside A = 16)
include h m t

def across (A : Graph) (u : V) := ∑ i ∈ high A, A u i * walk A u i
def overlap (A : Graph) (u x : V) := ∑ i ∈ high A, A u i * A i x

omit t m h in
theorem across_eq (u : V) : across A u = ∑ x, overlap A u x * D A u x := by
  unfold across walk overlap
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable (lu : deg A u = 22) (cu : near A 23 u = 4)
include lu cu

theorem centre_dot : ∑ i ∈ high A, A u i * near A 23 i = 34 := by
  have z := near_full h lu (by omega : near A 23 u = mass A 23-1)
  rw [lowD_zero u (fun _ lj => centre_zero h m t lu cu lj), m] at z
  have p (i : V) (hi : i ∈ low A) : A u i * near A 23 i = 3*A u i := by
    by_cases e : i = u
    · subst i; simp [h.loopless]
    rw [peripheral h m t lu cu (mem_low.mp hi) e, mul_comm]
  rw [← sum_split h, sum_congr rfl p, ← mul_sum, low_count h, cu] at z
  omega

theorem centre_spent :
    ∑ i ∈ high A, A u i * D A u i = spent A u := by
  have z : ∑ i ∈ low A, A u i * D A u i = 0 :=
    sum_eq_zero fun i hi => by rw [centre_zero h m t lu cu (mem_low.mp hi), mul_zero]
  rw [spent, ← sum_split h, z, zero_add]

theorem across_le : across A u + 2*spent A u ≤ 16 := by
  have p (i : V) (hi : i ∈ high A) : A u i * walk A u i + 2*(A u i * D A u i)
      ≤ A u i * near A 23 i - A u i := by
    rcases h.binary u i with e|e
    · simp [e]
    have a := walk_mixed h (mem_high.mp hi) lu
    rw [flip h e, dsymm h i u] at a
    have r := walk_le h i u
    rw [dsymm h i u] at r
    have := high_row (mem_high.mp hi)
    simp only [e, one_mul]
    omega
  have a := sum_le_sum p
  rw [sum_add_distrib, ← mul_sum, centre_spent h m t lu cu, sum_sub_distrib,
    centre_dot h m t lu cu, high_count h, lu, cu] at a
  exact a

omit t in
theorem overlap_eq (x : V) : overlap A u x = common A u x - near A 23 x + A u x := by
  have p (i : V) (hi : i ∈ low A) : A u i * A i x =
      A x i - (if u=i then A u x else 0) := by
    by_cases e : u = i
    · subst i; simp [h.loopless,h.symm x u]
    rw [centre_edge h m lu cu (mem_low.mp hi) (Ne.symm e),one_mul,ite_eq_right e,sub_zero,h.symm i x]
  have z := sum_split h (fun i => A u i * A i x)
  rw [sum_congr rfl p, sum_sub_distrib, low_count h, sum_ite_eq,
    ite_eq_left (mem_low.mpr lu)] at z
  change _ + overlap A u x = common A u x at z
  omega

private theorem cost (x : V) : D A u x = 0 ∨
    (4 ≤ overlap A u x + 2*A u x ∧ (overlap A u x + 2*A u x = 4 → D A u x = 3)) := by
  by_cases dx : D A u x = 0
  · exact Or.inl dx
  right
  rcases levels h x with lx|hx
  · exact (dx (centre_zero h m t lu cu lx)).elim
  rw [overlap_eq h m lu cu]
  have hi := high_row hx
  have l := low_row lu
  have bn := budget23 h hx
  have snn := sn h x
  have nd := dn h u x
  rcases h.binary u x with e|e
  · have ne : u ≠ x := by intro q; rw [q] at lu; omega
    have b := (mixed_blue h hx lu (flip h e)).2
    rw [dsymm h x u] at b
    rw [e, blue ne e]
    omega
  have b := mixed_red h hx lu (flip h e)
  have s := ds h (flip h e)
  rw [dsymm h x u] at b s
  rw [red h e, e]
  omega

private theorem cost_zero (x : V) :
    D A u x = 0 ∨ D A u x = 3 := by
  let f := fun i => overlap A u i * D A u i + 2 * (A u i * D A u i) - 4 * D A u i
  have nn (i : V) (_ : i ∈ univ) : 0 ≤ f i := by
    rcases cost h m t lu cu i with b|⟨b,_⟩
    · simp [f,b]
    dsimp [f]
    nlinarith only [mul_nonneg (sub_nonneg.mpr b) (dn h u i)]
  have eq : ∑ i, f i = 0 := by
    apply le_antisymm _ (sum_nonneg nn)
    dsimp [f]
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← across_eq]
    change across A u + 2*spent A u - 4*row A u ≤ 0
    have := low_row lu
    have := across_le h m t lu cu
    omega
  have z := sum_eq_of_nonneg f nn eq (mem_univ x)
  have r : (overlap A u x + 2*A u x - 4) * D A u x = 0 := by
    dsimp [f] at z
    linarith only [z]
  rcases mul_eq_zero.mp r with a|a
  · exact (cost h m t lu cu x).imp_right (fun b => b.2 (sub_eq_zero.mp a))
  exact Or.inl a

omit lu cu in
theorem five : False := by
  obtain ⟨u,lu,cu⟩ := centre h m t
  have r : (3:ℤ) ∣ row A u := by
    change (3:ℤ) ∣ ∑ x, D A u x
    apply Finset.dvd_sum
    intro x _
    rcases cost_zero h m t lu cu x with e|e <;> rw [e]
    exact dvd_zero _
  have := low_row lu
  omega

end LeapsInBounds.Proofs.BookRamsey720
