module
public import LeapsInBounds.Proofs.BandOverlapSeams

/-! A cyclic cut at the first rank of a band packet commutes with the
coarse cyclic cut. Useful for two disjoint adjacent end packets, where
no cell is outside both packets. -/
@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand.TwoEnds
open LeapsInBounds.Folding
open LeapsInBounds.Proofs.BoundaryBand
set_option maxHeartbeats 4000000

theorem cut_compare_match {W V p q x y a b : ℕ}
    (hp : p<W) (hq : q<V) (hx : x<W) (hy : y<W) (ha : a<V) (hb : b<V)
    (hxa : p≤x ↔ q≤a) (hyb : p≤y ↔ q≤b) (hxy : x<y ↔ a<b) :
    cut W p x<cut W p y ↔ cut V q a<cut V q b := by
  unfold cut
  split <;> split <;> split <;> split <;> omega

noncomputable def bandFold {m n p : ℕ} (l : Fold m (n+1)) (u : Pattern p) :
    Fold m (n+p+1) :=
  ⟨fineBand l.val u,fineBand_folding l.property u⟩

theorem minband_threshold {m n p : ℕ} (l : Fold m (n+1)) (u : Pattern p)
    (b x : Fin m × Fin (n+p+1))
    (hmin : ∀ c : Fin m × Fin (n+p+1), bandParent c=bandParent b →
      (fineBand l.val u b).val≤(fineBand l.val u c).val) :
    (fineBand l.val u b).val≤(fineBand l.val u x).val ↔
      (l.val (bandParent b)).val≤(l.val (bandParent x)).val := by
  by_cases h : bandParent x=bandParent b
  · rw [h]
    exact ⟨fun _ => le_rfl,fun _ => hmin x h⟩
  · have hh := band_crossBlock_order l.val u h
    omega

theorem fineBand_cut_parent {m n p : ℕ} (l : Fold m (n+1)) (u : Pattern p)
    (b : Fin m × Fin (n+p+1))
    (hmin : ∀ c : Fin m × Fin (n+p+1), bandParent c=bandParent b →
      (fineBand l.val u b).val≤(fineBand l.val u c).val) :
    (normalize b (bandFold l u)).val.val =
      fineBand (normalize (bandParent b) l).val.val u := by
  let f := bandFold l u
  let k := normalize (bandParent b) l
  apply all_orders_eq
  intro x y
  have hb := minband_threshold l u b x hmin
  have hc := minband_threshold l u b y hmin
  by_cases he : bandParent x=bandParent y
  · have hs : (f.val x).val < (f.val b).val ↔ (f.val y).val < (f.val b).val := by
      change (fineBand l.val u x).val < (fineBand l.val u b).val ↔
        (fineBand l.val u y).val < (fineBand l.val u b).val
      rw [he] at hb
      omega
    exact (normalized_side_order f b x y hs).trans
      ((band_sameBlock_order l.val u he).trans (band_sameBlock_order k.val.val u he).symm)
  · have hx := band_crossBlock_order l.val u he
    have hy := band_crossBlock_order k.val.val u he
    rw [hy]
    change cut _ (f.val b).val (f.val x).val <
      cut _ (f.val b).val (f.val y).val ↔
      cut _ (l.val (bandParent b)).val (l.val (bandParent x)).val <
      cut _ (l.val (bandParent b)).val (l.val (bandParent y)).val
    exact cut_compare_match (f.val b).isLt (l.val (bandParent b)).isLt
      (f.val x).isLt (f.val y).isLt (l.val (bandParent x)).isLt
      (l.val (bandParent y)).isLt hb hc hx

theorem singleton_band_min {m n p : ℕ} (l : Fold m (n+1)) (u : Pattern p)
    (b : Fin m × Fin (n+p+1)) (hb : b.2.val<n) :
    ∀ c : Fin m × Fin (n+p+1), bandParent c=bandParent b →
      (fineBand l.val u b).val≤(fineBand l.val u c).val := by
  intro c he
  have hr := congrArg Prod.fst he
  have hc := congrArg (fun a : Fin m × Fin (n+1) => a.2.val) he
  change c.1=b.1 at hr
  change min c.2.val n=min b.2.val n at hc
  rw [min_eq_left (by omega)] at hc
  have hcol : c.2.val=b.2.val := by omega
  have hcb : c=b := Prod.ext hr (Fin.ext hcol)
  rw [hcb]

theorem reflect_normalize {m n : ℕ} (l : Fold m n) (a : Fin m × Fin n) :
    (normalize a (flipFold l)).val = flipFold (normalize (flipCell m n a) l).val := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  rfl

end LeapsInBounds.Proofs.BoundaryBand.TwoEnds
