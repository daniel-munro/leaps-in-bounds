import LeapsInBounds.Proofs.JointBase

namespace LeapsInBounds.Proofs.JointDegree
open Finset LeapsInBounds.Proofs.RamseyCounting
set_option maxHeartbeats 2000000

variable {V : Type} [DecidableEq V] {c : V → V → Fin 3} {S : Finset V} {k b : ℕ}
variable {x y z : V}

/- In two colors, the red graph is triangle free. Deleting a vertex x
   and all its neighbors removes exactly the sum of their degrees. -/
theorem no_joint_triangle (sy : ∀ x y, c x y = c y x) (ok : Free c S ![3,2,k])
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (p : x ≠ y ∧ c x y ≠ 2) (q : x ≠ z ∧ c x z ≠ 2) (r : y ≠ z) :
    c y z = 2 := by
  have u := no_blue sy ok hx hy p.1
  have v := no_blue sy ok hx hz q.1
  have g := no_blue sy ok hy hz r
  have a := mono sy ok (Or.inl rfl) hx hy hz p.1 q.1 p.2 (by
    have := p.2
    have := q.2
    omega) r
  have := p.2
  omega

theorem split_two (sy : ∀ x y, c x y = c y x) (ok : Free c S ![3,2,k])
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    edge c y z =
      (if x ≠ y ∧ c x y = 2 then (if x ≠ z ∧ c x z = 2 then edge c y z else 0) else 0) +
      edge c x y * edge c y z + edge c x z * edge c z y := by
  rw [esym sy z y]
  by_cases yz : y ≠ z ∧ c y z ≠ 2
  · by_cases e : x = y
    · subst y
      simp [edge,yz]
    by_cases f : x = z
    · subst z
      have l : c x y ≠ 2 := by rw [sy]; exact yz.2
      simp [edge,e,yz.1,yz.2,l]
    have p : ¬(c x y ≠ 2 ∧ c x z ≠ 2) := fun h =>
      yz.2 (no_joint_triangle sy ok hx hy hz ⟨e,h.1⟩ ⟨f,h.2⟩ yz.1)
    have m : ∀ a b : Fin 3, ¬(a ≠ 2 ∧ b ≠ 2) →
        (1:ℤ) = (if a = 2 then (if b = 2 then 1 else 0) else 0) +
          (if a ≠ 2 then 1 else 0) + (if b ≠ 2 then 1 else 0) := by decide
    simpa [edge,e,f,yz] using m _ _ p
  · simp [edge,yz]

def removed (c : V → V → Fin 3) (S : Finset V) (x : V) :=
  ∑ y ∈ joint c S x, degree c S y

theorem del (sy : ∀ x y, c x y = c y x) (ok : Free c S ![3,2,k]) (hx : x ∈ S) :
    vol c S = vol c (nbhd c S 2 x) + 2 * removed c S x := by
  have t := sum_congr (rfl : S = S) (fun y hy =>
    sum_congr (rfl : S = S) (fun z hz => split_two sy ok hx hy hz))
  simp only [sum_add_distrib] at t
  rw [sum_comm (s := S) (t := S) (f := fun y z => edge c x z * edge c z y)] at t
  have u : ∑ y ∈ S, ∑ z ∈ S, edge c x y * edge c y z = (removed c S x : ℤ) := by
    simp only [← mul_sum,← deg_sum]
    rw [removed,Nat.cast_sum]
    simp only [joint,sum_filter,edge,ite_mul,one_mul,zero_mul]
  rw [u] at t
  have g : vol c (nbhd c S 2 x) = ∑ y ∈ S, ∑ z ∈ S,
      (if x ≠ y ∧ c x y = 2 then (if x ≠ z ∧ c x z = 2 then edge c y z else 0) else 0) := by
    simp only [vol,deg_sum,nbhd,sum_filter,ite_sum_zero]
  rw [← g] at t
  have e : vol c S = ∑ y ∈ S, ∑ z ∈ S, edge c y z := by simp only [vol,deg_sum]
  linarith

theorem reverse_mem (sy : ∀ x y, c x y = c y x) (hx : x ∈ S) (e : y ∈ joint c S x) :
    x ∈ joint c S y := by
  have h := (mem_filter.mp e).2
  exact mem_filter.mpr ⟨hx,Ne.symm h.1,by rw [sy];exact h.2⟩

theorem from_remove {d : ℕ} (h : ∀ y ∈ joint c S x, d ≤ degree c S y) :
    degree c S x * d ≤ removed c S x := by
  have l := sum_le_sum h
  rw [sum_const,Nat.nsmul_eq_mul] at l
  exact l

theorem rigid {d : ℕ} (h : ∀ y ∈ joint c S x, d ≤ degree c S y)
    (u : removed c S x ≤ degree c S x*d) {y : V} (p : y ∈ joint c S x) :
    degree c S y = d := by
  by_contra ne
  have l : ∑ _z ∈ joint c S x, d < ∑ z ∈ joint c S x, degree c S z :=
    sum_lt_sum h ⟨y,p,lt_of_le_of_ne (h y p) (Ne.symm ne)⟩
  rw [sum_const,Nat.nsmul_eq_mul] at l
  exact (Nat.not_lt_of_ge u) l

theorem low_step (sy : ∀ x y, c x y = c y x) (ok : Free c S ![3,2,k])
    (hx : x ∈ S) (dx : degree c S x = 2)
    (all : ∀ u ∈ S, degree c S u = 2 → ∀ v ∈ joint c S u, degree c S v = 2) :
    ∃ z ∈ nbhd c S 2 x, degree c (nbhd c S 2 x) z ≤ 1 := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (joint c S x).card by change 0 < degree c S x;omega)
  have ys := (mem_filter.mp hy).1
  have dy := all x hx dx y hy
  have p := reverse_mem sy hx hy
  obtain ⟨z,r⟩ := card_pos.mp (show 0 < ((joint c S y).erase x).card by
    rw [card_erase_of_mem p,show (joint c S y).card = 2 from dy];decide)
  obtain ⟨zx,hz⟩ := mem_erase.mp r
  obtain ⟨zs,yz⟩ := mem_filter.mp hz
  have dz := all y ys dy z hz
  have xz : c x z = 2 :=
    no_joint_triangle sy ok ys hx zs (mem_filter.mp p).2 yz (Ne.symm zx)
  refine ⟨z,mem_filter.mpr ⟨zs,Ne.symm zx,xz⟩,?_⟩
  have s : joint c (nbhd c S 2 x) z ⊆ (joint c S z).erase y := by
    intro a ha
    obtain ⟨b,w⟩ := mem_filter.mp ha
    obtain ⟨aS,_,q⟩ := mem_filter.mp b
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨aS,w⟩⟩
    rintro rfl
    exact (mem_filter.mp hy).2.2 q
  have h := card_le_card s
  rw [card_erase_of_mem (reverse_mem sy ys hz),show (joint c S z).card = 2 from dz] at h
  exact h

end LeapsInBounds.Proofs.JointDegree
