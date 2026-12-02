import LeapsInBounds.Proofs.CapSetExact.Small
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod

namespace LeapsInBounds.Proofs.CapSetExact.Internal
open LeapsInBounds.CapSet Finset

/-- The 13 normals are (1,a,b), (0,1,b) and (0,0,1). -/
def level (d : Fin 13) (p : Point 3) : ZMod 3 :=
  if d < 9 then p 0 + (d.val % 3 : ℕ) * p 1 + (d.val / 3 : ℕ) * p 2
  else if d < 12 then p 1 + ((d.val - 9 : ℕ) : ZMod 3) * p 2 else p 2

/-- Drop the pivot coordinate of the normal to get two coordinates within its plane. -/
def project (d : Fin 13) (p : Point 3) : Point 2 :=
  if d < 9 then ![p 1, p 2] else if d < 12 then ![p 0, p 2] else ![p 0, p 1]

/-- The level and the two retained coordinates determine the original point. -/
theorem point_ext (d) {p q : Point 3} (hl : level d p = level d q)
    (hp : project d p = project d q) : p = q := by
  have h₀ := congrFun hp 0
  have h₁ := congrFun hp 1
  unfold level at hl
  unfold project at h₀ h₁
  split at hl <;> rename_i h <;> simp [h] at h₀ h₁
  · ext i; fin_cases i <;> simp_all
  · split at hl <;> rename_i h' <;> simp [h'] at h₀ h₁ <;> ext i <;> fin_cases i <;> simp_all

/-- Projection preserves additive completions. -/
theorem project_third (d) (p q : Point 3) :
    project d (-(p+q)) = -(project d p + project d q) := by
  unfold project
  repeat' split
  all_goals ext i; fin_cases i <;> rfl

/-- Levels are linear in the point. -/
theorem level_sub (d) (p q : Point 3) : level d (p-q) = level d p - level d q := by
  unfold level
  repeat' split
  all_goals simp only [Pi.sub_apply]
  all_goals ring

/-- The additive completion of two points at the same level stays at that level. -/
theorem level_third (d) {p q : Point 3} {t} (hp : level d p = t) (hq : level d q = t) :
    level d (-(p+q)) = t := by
  have hel : level d (-(p+q)) = -(level d p + level d q) := by
    unfold level
    repeat' split
    all_goals simp only [Pi.neg_apply, Pi.add_apply]
    all_goals ring
  rw [hel, hp, hq]
  exact (by decide : ∀ z : ZMod 3, -(z+z) = z) t

/-- The intersection of a board set with one plane in family d. -/
def slice (s : Finset (Point 3)) (d : Fin 13) (t : ZMod 3) := s.filter (level d · = t)

/-- Every plane slice of a cap projects injectively to a plane cap, so upperTwo bounds its size. -/
theorem slice_le_four {s : Finset (Point 3)} (hs : IsCap s) (d t) : (slice s d t).card ≤ 4 := by
  let u := slice s d t
  have hu {p} (hp : p ∈ u) : p ∈ s ∧ level d p = t := mem_filter.mp hp
  have inj : Set.InjOn (project d) u := fun p hp q hq =>
    point_ext d ((hu hp).2.trans (hu hq).2.symm)
  have cap : IsCap (u.image (project d)) := by
    rw [cap_iff_completion]
    intro a ha b hb hab hc
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hb
    obtain ⟨r, hr, he⟩ := mem_image.mp hc
    have eq : r = -(p+q) := point_ext d ((hu hr).2.trans
      (level_third d (hu hp).2 (hu hq).2).symm) (he.trans (project_third d p q).symm)
    exact (cap_iff_completion s).mp hs p (hu hp).1 q (hu hq).1
      (fun e => hab (congrArg _ e)) (eq ▸ (hu hr).1)
  simpa [card_image_of_injOn inj] using upperTwo _ cap

/-- Every nonzero difference is orthogonal to exactly four of the thirteen normals. -/
private theorem zero_levels : ∀ a b c : ZMod 3, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
    (univ.filter fun d : Fin 13 => level d ![a,b,c] = 0).card = 4 := by decide

/-- Every distinct pair shares a plane in exactly four families. -/
theorem pair_families {p q : Point 3} (hne : p ≠ q) :
    (univ.filter fun d : Fin 13 => level d p = level d q).card = 4 := by
  let v := p-q
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  have eta : ![v 0, v 1, v 2] = v := by ext i; fin_cases i <;> rfl
  have nz : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra! h
    apply hv
    ext i; fin_cases i <;> simp_all
  simpa only [eta, v, level_sub, sub_eq_zero] using zero_levels _ _ _ nz

end LeapsInBounds.Proofs.CapSetExact.Internal
