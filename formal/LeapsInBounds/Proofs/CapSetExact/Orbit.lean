import LeapsInBounds.Proofs.CapSetExact.Frame
import LeapsInBounds.Proofs.CapSetExact.Planes

namespace LeapsInBounds.Proofs.CapSetExact.Internal.Four
open LeapsInBounds.CapSet Finset

/-- A coordinate change commutes with completing a line through a pair. -/
def Preserves (f : Point 3 → Point 3) : Prop := ∀ p q, f (-(p+q)) = -(f p + f q)

/-- Coordinates can be changed in either direction while retaining the same cap test. -/
theorem cap_image {s : Finset (Point 3)} (hs : IsCap s) (f : Point 3 ≃ Point 3)
    (hf : Preserves f) : IsCap (s.image f) := by
  rw [cap_iff_completion] at hs ⊢
  intro x hx y hy hn hz
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
  obtain ⟨r, hr, he⟩ := mem_image.mp hz
  exact hs p hp q hq (fun e => hn (congrArg _ e)) (f.injective (he.trans (hf p q).symm) ▸ hr)

/-- The inverse of a coordinate change also commutes with completion. -/
theorem preserves_symm {f : Point 3 ≃ Point 3} (h : Preserves f) : Preserves f.symm := by
  intro p q
  apply f.injective
  rw [Equiv.apply_symm_apply, h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Matrix maps commute with additive completion. -/
theorem preserves_linear (c : Columns) : Preserves (linear c) := by
  intro p q; ext i
  simp only [linear, Pi.add_apply, Pi.neg_apply]
  ring

/-- In characteristic three, translation preserves the third-point operation. -/
theorem preserves_shift (v : Point 3) : Preserves (fun p => p+v) := by
  have h : ∀ x y z : ZMod 3, -(x+y)+z = -((x+z)+(y+z)) := by decide
  intro p q; exact funext fun i => h _ _ _

/-- A nine-cap cannot lie in the plane z = 0, since the plane bound is four. -/
private theorem outside {s : Finset (Point 3)} (hs : IsCap s) (h9 : s.card = 9) :
    ∃ p ∈ s, p 2 ≠ 0 := by
  by_contra! h
  have eq : LeapsInBounds.Proofs.CapSetExact.Internal.slice s 12 0 = s := by
    ext p
    simp [LeapsInBounds.Proofs.CapSetExact.Internal.slice, show ∀ p, LeapsInBounds.Proofs.CapSetExact.Internal.level 12 p = p 2 by intro; rfl,
      and_iff_left_of_imp (h p)]
  have := slice_le_four hs 12 0
  rw [eq, h9] at this
  omega

/-- For each new pivot put the selected point there and fill the other columns with unit vectors. -/
private def basisStep (k : Fin 3) (p : Fin 27) : Columns :=
  if k = 0 then (p,1,3) else if k = 1 then (1,p,3) else (1,3,p)

/-- A nonzero last trit makes every proposed basis invertible and preserves the earlier pivots. -/
private theorem basis_check : ∀ k : Fin 3, ∀ p : Fin 27, (index (n := 3)).symm p 2 ≠ 0 →
    (∀ i : Fin 27, linear (basisStep k p) (index.symm i) = 0 → i = 0) ∧
    linear (basisStep k p) (index.symm 0) = index.symm 0 ∧
    (∀ j : Fin 3, j < k → linear (basisStep k p) (index.symm (3^j.val)) =
      index.symm (3^j.val)) ∧
    linear (basisStep k p) (index.symm (3^k.val)) = index.symm p := by decide

/-- Choose affine coordinates in which the nine-cap contains the standard frame. -/
private theorem put_frame {s : Finset (Point 3)} (hs : IsCap s) (h9 : s.card = 9) :
    ∃ f : Point 3 ≃ Point 3, Preserves f ∧ points 3 frameMask ⊆ s.image f := by
  have build (n : ℕ) (hn : n ≤ 3) : ∃ f : Point 3 ≃ Point 3, Preserves f ∧
      index.symm 0 ∈ s.image f ∧ ∀ j : Fin 3, j.val < n → index.symm (3^j.val) ∈ s.image f := by
    induction n with
    | zero =>
      obtain ⟨p,hp⟩ := card_pos.mp (show 0 < s.card by omega)
      let f := Equiv.addRight (-p)
      refine ⟨f, preserves_shift _, mem_image.mpr ⟨p,hp,?_⟩, by simp⟩
      change p + -p = _
      rw [add_neg_cancel]
      decide
    | succ k ih =>
      obtain ⟨f,hf,h0,hj⟩ := ih (by omega)
      have hcard : (s.image f).card = 9 := by rwa [card_image_of_injective _ f.injective]
      obtain ⟨p,hp,hz⟩ := outside (cap_image hs f hf) hcard
      let t : Fin 3 := ⟨k, by omega⟩
      let c := basisStep t (index p)
      obtain ⟨ker,zero,fixes,pivot⟩ := basis_check t (index p) (by simpa using hz)
      let g := Equiv.ofBijective (linear c) (bijective_of_kernel c ker)
      refine ⟨f.trans g.symm, fun x y => (congrArg g.symm (hf x y)).trans
        (preserves_symm (f := g) (preserves_linear c) _ _), ?_, ?_⟩
      · rw [show s.image (f.trans g.symm) = (s.image f).image g.symm by simp [image_image]]
        exact mem_image.mpr ⟨_, h0, g.symm_apply_eq.mpr zero.symm⟩
      · intro j hj'
        rw [show s.image (f.trans g.symm) = (s.image f).image g.symm by simp [image_image]]
        by_cases eq : j = t
        · subst j
          exact mem_image.mpr ⟨_, hp, g.symm_apply_eq.mpr (by simpa only [g, c, Equiv.ofBijective_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply] using pivot.symm)⟩
        · have lt : j < t := lt_of_le_of_ne (show j ≤ t from Nat.le_of_lt_succ hj') eq
          exact mem_image.mpr ⟨_, hj j lt, g.symm_apply_eq.mpr (fixes j lt).symm⟩
  obtain ⟨f,hf,h0,hj⟩ := build 3 le_rfl
  refine ⟨f,hf,?_⟩
  intro p hp
  have tab : ∀ i : Fin 27, LeapsInBounds.Proofs.CapSetExact.CapMask.mem frameMask i → i = 0 ∨ ∃ j : Fin 3, i = 3^j.val := by decide
  rcases tab (index p) ((mem_points _).mp hp) with he | ⟨j,he⟩
  · simpa [← he] using h0
  · simpa [← he] using hj j j.isLt

/-- Every nine-cap is a completion-preserving affine image of the chosen paraboloid. -/
theorem nine_orbit {s : Finset (Point 3)} (hs : IsCap s) (h9 : s.card = 9) :
    ∃ f : Point 3 ≃ Point 3, Preserves f ∧ s.image f = points 3 paraboloid := by
  obtain ⟨f,hf,frame⟩ := put_frame hs h9
  obtain ⟨c,bij,hc⟩ := frame_classification _ (cap_image hs f hf) (by rwa [card_image_of_injective _ f.injective]) frame
  let g := Equiv.ofBijective (linear c) bij
  refine ⟨f.trans g.symm, fun p q => (congrArg g.symm (hf p q)).trans
    (preserves_symm (f := g) (preserves_linear c) _ _), ?_⟩
  rw [show s.image (f.trans g.symm) = (s.image f).image g.symm by simp [image_image], ← hc]
  change ((points 3 paraboloid).image g).image g.symm = _
  simp [image_image]

end LeapsInBounds.Proofs.CapSetExact.Internal.Four
