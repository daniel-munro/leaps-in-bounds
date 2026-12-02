import LeapsInBounds.Proofs.CapSetExact.FourDefs
import LeapsInBounds.Proofs.CapSetExact.Counting

namespace LeapsInBounds.Proofs.CapSetExact.Internal.Four
open LeapsInBounds.CapSet Finset

/-- Drop the pivot, retaining three coordinates on the hyperplane. -/
def project (d : Fin 40) (p : Point 4) : Point 3 :=
  if d < 27 then ![p 1, p 2, p 3] else if d < 36 then ![p 0, p 2, p 3]
  else if d < 39 then ![p 0, p 1, p 3] else ![p 0, p 1, p 2]

/-- The level and three retained coordinates determine a four-dimensional point. -/
theorem point_ext (d) {p q : Point 4} (hl : level d p = level d q)
    (hp : project d p = project d q) : p = q := by
  have h₀ := congrFun hp 0
  have h₁ := congrFun hp 1
  have h₂ := congrFun hp 2
  unfold level at hl
  unfold project at h₀ h₁ h₂
  repeat' split at hl
  all_goals simp_all; ext i; fin_cases i <;> simp_all

/-- All projections preserve additive completion. -/
theorem project_third (d) (p q : Point 4) :
    project d (-(p+q)) = -(project d p + project d q) := by
  unfold project
  repeat' split
  all_goals ext i; fin_cases i <;> rfl

/-- Levels are linear in the point. -/
private theorem level_sub (d) (p q : Point 4) : level d (p-q) = level d p - level d q := by
  unfold level
  repeat' split
  all_goals simp only [Pi.sub_apply]
  all_goals ring

/-- Completing two levels gives the level of the completed point. -/
theorem level_completion (d) (p q : Point 4) :
    level d (-(p+q)) = -(level d p + level d q) := by
  unfold level
  repeat' split
  all_goals simp only [Pi.neg_apply, Pi.add_apply]
  all_goals ring

/-- Two points at the same level have their third point at that level. -/
private theorem level_third (d) {p q : Point 4} {t} (hp : level d p = t) (hq : level d q = t) :
    level d (-(p+q)) = t := by
  rw [level_completion, hp, hq]
  exact (by decide : ∀ z : ZMod 3, -(z+z) = z) t

/-- The section as a set of ordinary board points in three coordinates. -/
def layer (s : Finset (Point 4)) (d : Fin 40) (t : ZMod 3) := (slice s d t).image (project d)

/-- Dropping the pivot loses no points of one hyperplane. -/
theorem card_layer (s : Finset (Point 4)) (d t) : (layer s d t).card = (slice s d t).card :=
  card_image_of_injOn fun _ hp _ hq => point_ext d ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)

/-- A projected section of a cap is a cap. -/
theorem cap_layer {s : Finset (Point 4)} (hs : IsCap s) (d t) : IsCap (layer s d t) := by
  let u := slice s d t
  have hu {p} (hp : p ∈ u) : p ∈ s ∧ level d p = t := mem_filter.mp hp
  rw [cap_iff_completion]
  intro a ha b hb hab hc
  obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hb
  obtain ⟨r, hr, he⟩ := mem_image.mp hc
  have eq : r = -(p+q) := point_ext d ((hu hr).2.trans
    (level_third d (hu hp).2 (hu hq).2).symm) (he.trans (project_third d p q).symm)
  exact (cap_iff_completion s).mp hs p (hu hp).1 q (hu hq).1
    (fun e => hab (congrArg _ e)) (eq ▸ (hu hr).1)

/-- Each section inherits the public dimension-three bound. -/
theorem slice_le_nine {s : Finset (Point 4)} (hs : IsCap s) (d t) : (slice s d t).card ≤ 9 := by
  rw [← card_layer]
  exact upperThree _ (cap_layer hs d t)

/-- Every pair shares a hyperplane in thirteen parallel families. -/
private theorem pair_families {p q : Point 4} (hne : p ≠ q) :
    (univ.filter fun d : Fin 40 => level d p = level d q).card = 13 := by
  have tab : ∀ a b c e : ZMod 3, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ e ≠ 0) →
      (univ.filter fun d : Fin 40 => level d ![a,b,c,e] = 0).card = 13 := by decide
  let v := p-q
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  have eta : ![v 0, v 1, v 2, v 3] = v := by ext i; fin_cases i <;> rfl
  have nz : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0 := by
    by_contra! h
    apply hv
    ext i; fin_cases i <;> simp_all
  simpa only [eta, v, level_sub, sub_eq_zero] using tab _ _ _ _ nz

/-- With at most eight in any slice, one family contributes at most 132 ordered pairs. -/
private theorem family_capacity {s : Finset (Point 4)} (h21 : s.card = 21) (d)
    (h8 : ∀ t, (slice s d t).card ≤ 8) :
    (s.offDiag.filter fun e => level d e.1 = level d e.2).card ≤ 132 := by
  let pairs := s.offDiag.filter fun e => level d e.1 = level d e.2
  have part : pairs.card = ∑ t : ZMod 3, (pairs.filter fun e => level d e.1 = t).card :=
    card_eq_sum_card_fiberwise fun _ _ => mem_univ _
  have same (t) : pairs.filter (fun e => level d e.1 = t) = (slice s d t).offDiag := by
    ext e
    simp [pairs, slice, mem_offDiag]
    grind
  have sum3 (f : ZMod 3 → ℕ) : ∑ t, f t = f 0 + f 1 + f 2 := by
    rw [show (univ : Finset (ZMod 3)) = {0, 1, 2} by decide]
    simp [show (0 : ZMod 3) ≠ 2 by decide, show (1 : ZMod 3) ≠ 2 by decide, Nat.add_assoc]
  let size (t : ZMod 3) : Fin 9 := ⟨(slice s d t).card, Nat.lt_succ_of_le (h8 t)⟩
  have total : ∑ t : ZMod 3, (slice s d t).card = s.card := by
    simpa [slice] using sum_card_fiberwise_eq_card_filter s univ (level d)
  rw [sum3, h21] at total
  have cap : ∀ a b c : Fin 9, a.val + b.val + c.val = 21 →
      (a.val*a.val-a.val) + (b.val*b.val-b.val) + (c.val*c.val-c.val) ≤ 132 := by decide
  change pairs.card ≤ _
  rw [part, sum3, same, same, same]
  simp only [offDiag_card]
  exact cap (size 0) (size 1) (size 2) total

/-- A hypothetical 21-point cap contains a nine-point hyperplane section. -/
theorem nine_slice {s : Finset (Point 4)} (hs : IsCap s) (h21 : s.card = 21) :
    ∃ d t, (slice s d t).card = 9 := by
  by_contra! h
  have small (d t) : (slice s d t).card ≤ 8 := by
    have := slice_le_nine hs d t
    have := h d t
    omega
  let rel (e : Point 4 × Point 4) (d : Fin 40) := level d e.1 = level d e.2
  have count := card_nsmul_le_card_nsmul (s := s.offDiag) (t := (univ : Finset (Fin 40))) rel
    (m := 13) (n := 132) (fun e he => (pair_families (mem_offDiag.mp he).2.2).ge)
    (fun d _ => family_capacity h21 d (small d))
  simp [h21] at count

end LeapsInBounds.Proofs.CapSetExact.Internal.Four
