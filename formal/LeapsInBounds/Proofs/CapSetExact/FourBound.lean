import LeapsInBounds.Proofs.CapSetExact.Hyperplane
import LeapsInBounds.Proofs.CapSetExact.Orbit
import LeapsInBounds.Proofs.CapSetExact.Normalized

namespace LeapsInBounds.Proofs.CapSetExact.Internal.Four
open LeapsInBounds.CapSet Finset

/-- A line cannot take one point from each of the three layers. -/
private def Avoid (a b c : Finset (Point 3)) : Prop :=
  ∀ x ∈ c, ∀ y ∈ b, -(x+y) ∉ a

/-- The third point of a pair at different levels lies in the remaining layer. -/
private theorem avoid_layers {s : Finset (Point 4)} (hs : IsCap s) (d) {b c : ZMod 3} (hne : b ≠ c) :
    Avoid (layer s d (-(c+b))) (layer s d b) (layer s d c) := by
  intro x hx y hy hthird
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  obtain ⟨r,hr,he⟩ := mem_image.mp hthird
  obtain ⟨hps,hpl⟩ := mem_filter.mp hp
  obtain ⟨hqs,hql⟩ := mem_filter.mp hq
  obtain ⟨hrs,hrl⟩ := mem_filter.mp hr
  have eq : r = -(p+q) := point_ext d (by rw [level_completion, hpl, hql, hrl])
    (he.trans (project_third d p q).symm)
  have diff : p ≠ q := by rintro rfl; exact hne (hql.symm.trans hpl)
  exact (cap_iff_completion s).mp hs p hps q hqs diff (eq ▸ hrs)

/-- A common completion-preserving change of coordinates respects cross-layer exclusions. -/
private theorem avoid_image {a b c} (h : Avoid a b c) (f : Point 3 ≃ Point 3) (hf : Preserves f) :
    Avoid (a.image f) (b.image f) (c.image f) := by
  intro x hx y hy hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  obtain ⟨r,hr,he⟩ := mem_image.mp hz
  exact h p hp q hq (f.injective (he.trans (hf p q).symm) ▸ hr)

/-- Opposite translations anchor the smaller layer without moving the paraboloid. -/
private theorem anchor_bound {b c} (hb : IsCap b) (small : c.card ≤ b.card) (ok : Compatible b c) :
    b.card + c.card ≤ 11 := by
  rcases c.eq_empty_or_nonempty with rfl | ⟨p,hp⟩
  · have := upperThree _ hb
    simp; omega
  let f := Equiv.addRight p
  let g := Equiv.addRight (-p)
  have hB : (b.image f).card = b.card := card_image_of_injective _ f.injective
  have hC : (c.image g).card = c.card := card_image_of_injective _ g.injective
  have zero : index.symm 0 ∈ c.image g := by
    refine mem_image.mpr ⟨_,hp,?_⟩
    change p + -p = _
    rw [add_neg_cancel]
    decide
  have avoid : Compatible (b.image f) (c.image g) := by
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    change -((u + -p) + (v+p)) ∉ _
    simpa [add_assoc, add_left_comm, add_comm] using ok u hu v hv
  simpa only [hB,hC] using normalized_bound avoid zero (cap_image hb f (preserves_shift _))
    (by rwa [hB,hC])

/-- Alongside any nine-cap, the remaining layers of a cap contain at most eleven points. -/
private theorem remaining_bound {a b c} (ha : IsCap a) (h9 : a.card = 9) (hb : IsCap b)
    (hc : IsCap c) (ok : Avoid a b c) : b.card + c.card ≤ 11 := by
  obtain ⟨f,hf,he⟩ := nine_orbit ha h9
  have imageOk := avoid_image ok f hf
  rw [he] at imageOk
  have hB : (b.image f).card = b.card := card_image_of_injective _ f.injective
  have hC : (c.image f).card = c.card := card_image_of_injective _ f.injective
  rcases le_total c.card b.card with small | small
  · simpa only [hB,hC] using anchor_bound (cap_image hb f hf) (by rwa [hB,hC]) imageOk
  · have swap : Compatible (c.image f) (b.image f) := fun x hx y hy => by
      simpa only [add_comm x y] using imageOk y hy x hx
    simpa only [hB,hC, Nat.add_comm c.card b.card] using
      anchor_bound (cap_image hc f hf) (by rwa [hB,hC]) swap

/-- The three parallel hyperplanes partition the original set. -/
private theorem total (s : Finset (Point 4)) (d t) :
    (slice s d t).card + (layer s d (t+1)).card + (layer s d (t-1)).card = s.card := by
  have partition : ∑ j : ZMod 3, (slice s d j).card = s.card := by
    simpa [slice] using sum_card_fiberwise_eq_card_filter s univ (level d)
  have ut := (by decide : ∀ t : ZMod 3, (univ : Finset (ZMod 3)) = {t,t+1,t-1}) t
  have dist := (by decide : ∀ t : ZMod 3, t ≠ t+1 ∧ t ≠ t-1 ∧ t+1 ≠ t-1) t
  rw [ut] at partition
  simpa [card_layer, dist.1, dist.2.1, dist.2.2, Nat.add_assoc] using partition

/-- The board's four-dimensional cap sets have at most twenty points. -/
theorem upperFour : UpperBound 4 20 := by
  intro s hs
  by_contra! h
  obtain ⟨u,sub,h21⟩ := exists_subset_card_eq (show 21 ≤ s.card by omega)
  have hu : IsCap u := fun x hx y hy z hz => hs x (sub hx) y (sub hy) z (sub hz)
  obtain ⟨d,t,h9⟩ := nine_slice hu h21
  have lev := (by decide : ∀ t : ZMod 3, -((t-1)+(t+1)) = t ∧ t+1 ≠ t-1) t
  have ok := avoid_layers hu d lev.2
  rw [lev.1] at ok
  have hrem := remaining_bound (cap_layer hu d t) (by rwa [card_layer])
    (cap_layer hu d (t+1)) (cap_layer hu d (t-1)) ok
  have hsum := total u d t
  omega

/-- The three layers with masks 113286145, 113246798 and 513 realize the bound. -/
theorem lowerFour : LowerBound 4 20 :=
  lower_of_mask (m := 9256586163408378881) (by decide) (by decide)

end LeapsInBounds.Proofs.CapSetExact.Internal.Four
