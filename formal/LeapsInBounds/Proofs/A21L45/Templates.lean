import LeapsInBounds.Proofs.A21L45.Stars
namespace A21L45
open Finset
set_option maxHeartbeats 2000000

/-- To propagate the equality case of an odd weighted norm bound. -/
theorem force10 {u v : ℤ} {P : Prop} (m : ℤ) (pos : 0 < m) (h : 10 ≤ u)
    (tail : 0 ≤ v ∧ (v ≤ 0 → P)) :
    0 ≤ m*(u-10)+v ∧ (m*(u-10)+v ≤ 0 → u=10 ∧ P) := by
  have l := mul_nonneg pos.le (sub_nonneg.mpr h)
  have := tail.1
  refine ⟨by omega, fun lim => ⟨?_,tail.2 (by omega)⟩⟩
  have e := (mul_eq_zero.mp (show m*(u-10)=0 by omega)).resolve_left (ne_of_gt pos)
  omega

theorem emptyTail : (0:ℤ) ≤ 0 ∧ ((0:ℤ) ≤ 0 → True) := ⟨le_rfl,fun _ => trivial⟩

theorem pick14 {x : Code} (i : R) (n : ℕ) (h : (n:ℤ) ≤ deg x 14 i) :
    ∃ f : Fin n → R, Function.Injective f ∧ ∀ k, D x i (f k) = 14 := by
  rw [deg_count] at h
  let S := univ.filter fun j => D x i j = 14
  have sz : n ≤ S.card := by unfold S; omega
  let f := fun k : Fin n => S.equivFin.symm (Fin.castLE sz k)
  refine ⟨fun k => (f k).val,?_,fun k => (mem_filter.mp (f k).property).2⟩
  intro a b e; apply Fin.ext
  exact congrArg (@Fin.val S.card) (S.equivFin.symm.injective (Subtype.ext e : f a = f b))

theorem sep {x : Code} {i j k : R} {a b : ℤ}
    (p : D x i j = a) (q : D x i k = b) (ne : a ≠ b) : j ≠ k := by rintro rfl; omega

theorem sepAcross {x : Code} {i j k l : R} {a b : ℤ}
    (e : D x i j = 16) (p : D x i k = a) (q : D x j l = b) (h : 26 < a+b) : k ≠ l := by
  rintro rfl; have := perimeter x i j k; omega

theorem sepSelf {x : Code} {i j : R} {a : ℤ} (p : D x i j = a) (ne : a ≠ 0) : i ≠ j := by
  rintro rfl; rw [Dself] at p; omega

theorem extraArm {x : Code} {i j : R} (d : deg x 16 j = 2) :
    ∃ u, u ≠ i ∧ D x j u = 16 := by
  rw [deg_count] at d
  obtain ⟨u,hu,ne⟩ := exists_mem_ne (show 1 < (arms x j).card by unfold arms; omega) i
  exact ⟨u,ne,(mem_filter.mp hu).2⟩
end A21L45
