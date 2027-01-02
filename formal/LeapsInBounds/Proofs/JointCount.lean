import LeapsInBounds.Proofs.JointFan

namespace LeapsInBounds.Proofs.JointDegree
open Finset LeapsInBounds.Proofs.RamseyCounting
set_option maxHeartbeats 2000000

variable {V : Type} [DecidableEq V] {c : V → V → Fin 3} {S : Finset V} {k b : ℕ}
variable {x y z : V}

/-- When all three edges are red or blue at least two have the same color.
Their common endpoint pays for the twice-counted edge in the degree sum. -/
theorem split_edge (sym : ∀ x y, c x y = c y x) (x y z : V) :
    (if x ≠ y ∧ c x y = 2 then (if x ≠ z ∧ c x z = 2 then edge c y z else 0) else 0) +
      edge c x y * edge c y z + edge c x z * edge c z y ≤
      edge c y z + tip c x y z + tip c y z x + tip c z x y := by
  rw [esym sym z y]
  by_cases d : y = z
  · subst z
    simp [edge,tip,Match]
  by_cases a : x = y
  · subst x
    simp [edge,tip,Match,d,Ne.symm d]
    split <;> simp
  by_cases e : x = z
  · subst x
    simp [edge,tip,Match,d,Ne.symm d,sym z y]
    split <;> simp
  have j : ∀ p q r : Fin 3,
      (if p = 2 then (if q = 2 then (if r ≠ 2 then (1:ℤ) else 0) else 0) else 0) +
      (if p ≠ 2 then 1 else 0) * (if r ≠ 2 then 1 else 0) +
      (if q ≠ 2 then 1 else 0) * (if r ≠ 2 then 1 else 0) ≤
      (if r ≠ 2 then 1 else 0) +
      (if p ≠ 2 ∧ q = p ∧ r ≠ 2 then 1 else 0) +
      (if r ≠ 2 ∧ p = r ∧ q ≠ 2 then 1 else 0) +
      (if q ≠ 2 ∧ r = q ∧ p ≠ 2 then 1 else 0) := by decide
  simpa [edge,tip,Match,d,a,e,Ne.symm d,Ne.symm a,Ne.symm e,
    sym z x,sym y x,sym z y] using j (c x y) (c x z) (c y z)

omit [DecidableEq V] in
theorem rotate (S : Finset V) (f : V → V → V → ℤ) :
    ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, f y z x = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, f x y z := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem double (sym : ∀ x y, c x y = c y x) (S : Finset V) :
    ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, edge c x y * edge c y z =
      ∑ y ∈ S, (degree c S y : ℤ) * degree c S y := by
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro y _
  simp only [← mul_sum]
  rw [← sum_mul,deg_sum]
  congr 1
  exact sum_congr rfl fun x _ => esym sym x y

theorem tips (sym : ∀ x y, c x y = c y x) (ok : Free c S ![3,b,k+1]) (hb : b = 2 ∨ b = 3) :
    ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, tip c x y z ≤ (loss b k : ℤ) * vol c S := by
  have l := sum_le_sum (s := S) (fun x hx => sum_le_sum (s := S) (fun y hy => fan sym ok hb hx hy))
  simpa only [vol,deg_sum,← mul_sum] using l

theorem count (sym : ∀ x y, c x y = c y x) (ok : Free c S ![3,b,k+1]) (hb : b = 2 ∨ b = 3) :
    (∑ x ∈ S, (vol c (nbhd c S 2 x) + 2 * (degree c S x : ℤ) * degree c S x)) ≤
      ((#S:ℤ) + 3 * loss b k) * vol c S := by
  have h := sum_le_sum (s := S) (fun x _ => sum_le_sum (s := S) (fun y _ =>
    sum_le_sum (s := S) (fun z _ => split_edge sym x y z)))
  simp only [sum_add_distrib] at h
  have o : ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, edge c x z * edge c z y =
      ∑ y ∈ S, (degree c S y : ℤ) * degree c S y := by
    rw [← double sym S]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [double sym S,o,rotate S (tip c),rotate S (fun a b d => tip c b d a),rotate S (tip c)] at h
  have e : ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, edge c y z = (#S:ℤ) * vol c S := by
    simp only [vol,deg_sum,sum_const,nsmul_eq_mul]
  rw [e] at h
  have m := tips sym ok hb
  have g : ∀ x : V, vol c (nbhd c S 2 x) = ∑ y ∈ S, ∑ z ∈ S,
      (if x ≠ y ∧ c x y = 2 then (if x ≠ z ∧ c x z = 2 then edge c y z else 0) else 0) := by
    intro x
    simp only [vol,deg_sum,nbhd,sum_filter,ite_sum_zero]
  simp only [g,sum_add_distrib,mul_assoc,← mul_sum]
  linarith

end LeapsInBounds.Proofs.JointDegree
