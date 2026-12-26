module
public import LeapsInBounds.Proofs.BandTwoEndSetup

@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand.TwoEnds
open LeapsInBounds.Folding
open LeapsInBounds.Proofs.BoundaryBand
set_option maxHeartbeats 2000000

def rightRep {m n p : ℕ} (x : Fin m × Fin (n+p+1)) : Fin m × Fin (n+p+1) :=
  keep (bandParent x : Fin m × Fin (n+1))

theorem rightRep_parent {m n p : ℕ} (x : Fin m × Fin (n+p+1)) :
    bandParent (rightRep x)=bandParent x := keep_parent _

theorem rightRep_row {m n p : ℕ} (x : Fin m × Fin (n+p+1)) :
    (rightRep x).1=x.1 := rfl

theorem rightRep_col {m n p : ℕ} (x : Fin m × Fin (n+p+1)) :
    (rightRep x).2.val=min x.2.val n := rfl

theorem rightRep_same {m n p : ℕ} {a b : Fin m × Fin (n+p+1)} :
    rightRep (n:=n) a=rightRep (n:=n) b ↔ bandParent a=bandParent b := by
  constructor
  · intro h
    have he := congrArg (bandParent (m:=m) (n:=n) (p:=p)) h
    simpa only [rightRep_parent] using he
  · intro h
    unfold rightRep
    rw [h]

theorem band_crossBlock_order {m n p : ℕ} (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1)))
    (u : Pattern p) {a b : Fin m × Fin (n+p+1)} (h : bandParent a≠bandParent b) :
    (fineBand l u a).val < (fineBand l u b).val ↔
      (l (bandParent a)).val < (l (bandParent b)).val := by
  rw [fineBand_lt]
  exact block_lt_iff (bandSlot_lt u a) (bandSlot_lt u b) (level_ne l h)

theorem band_sameBlock_order {m n p : ℕ} (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1)))
    (u : Pattern p) {a b : Fin m × Fin (n+p+1)} (h : bandParent a=bandParent b) :
    (fineBand l u a).val < (fineBand l u b).val ↔ bandSlot u a < bandSlot u b := by
  rw [fineBand_lt]
  unfold bandRaw
  rw [h, Nat.add_lt_add_iff_left]

theorem right_order_replace {m n p : ℕ} (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1)))
    (u : Pattern p) {a b : Fin m × Fin (n+p+1)}
    (h : rightRep (n:=n) a≠rightRep (n:=n) b) :
    (fineBand l u a).val < (fineBand l u b).val ↔
      (fineBand l u (rightRep a)).val < (fineBand l u (rightRep b)).val := by
  have hp : bandParent a≠bandParent b := fun he => h (rightRep_same.mpr he)
  have hq : bandParent (rightRep a)≠bandParent (rightRep b) := by
    simpa only [rightRep_parent] using hp
  rw [band_crossBlock_order l u hp, band_crossBlock_order l u hq,
    rightRep_parent, rightRep_parent]

theorem right_order_same {m n p : ℕ}
    (l k : Fin m × Fin (n+1) ≃ Fin (m*(n+1))) (u : Pattern p)
    {a b : Fin m × Fin (n+p+1)}
    (h : rightRep (n:=n) a=rightRep (n:=n) b) :
    (fineBand l u a).val < (fineBand l u b).val ↔
      (fineBand k u a).val < (fineBand k u b).val := by
  rw [band_sameBlock_order l u (rightRep_same.mp h), band_sameBlock_order k u (rightRep_same.mp h)]

def leftRep {m n p : ℕ} (x : Fin m × Fin (n+p+1)) : Fin m × Fin (n+p+1) :=
  flipCell m (n+p+1) (rightRep (n:=n) (flipCell m (n+p+1) x))

theorem leftRep_row {m n p : ℕ} (x : Fin m × Fin (n+p+1)) :
    (leftRep (n:=n) x).1=x.1 := rfl

theorem leftRep_col {m n p : ℕ} (x : Fin m × Fin (n+p+1)) :
    (leftRep (n:=n) x).2.val=max x.2.val p := by
  unfold leftRep
  rw [flip_col,rightRep_col,flip_col]
  have he := x.2.isLt
  omega

theorem leftRep_same {m n p : ℕ} {a b : Fin m × Fin (n+p+1)} :
    leftRep (n:=n) a=leftRep (n:=n) b ↔
      rightRep (n:=n) (flipCell m (n+p+1) a)=rightRep (n:=n) (flipCell m (n+p+1) b) := by
  unfold leftRep
  exact (flipCell m (n+p+1)).injective.eq_iff

theorem flip_leftRep {m n p : ℕ} (a : Fin m × Fin (n+p+1)) :
    flipCell m (n+p+1) (leftRep (n:=n) a)=rightRep (n:=n) (flipCell m (n+p+1) a) := by
  unfold leftRep
  rw [flip_twice]

/-- Reflect the fine band after expanding the reflected coarse picture. -/
noncomputable def leftBand {m n p : ℕ} (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1))) (u : Pattern p) :
    Fin m × Fin (n+p+1) ≃ Fin (m*(n+p+1)) :=
  (flipCell m (n+p+1)).trans (fineBand ((flipCell m (n+1)).trans l) u)

theorem left_order_replace {m n p : ℕ} (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1)))
    (u : Pattern p) {a b : Fin m × Fin (n+p+1)}
    (h : leftRep (n:=n) a≠leftRep (n:=n) b) :
    (leftBand l u a).val < (leftBand l u b).val ↔
      (leftBand l u (leftRep a)).val < (leftBand l u (leftRep b)).val := by
  change (fineBand ((flipCell m (n+1)).trans l) u (flipCell m (n+p+1) a)).val <
    (fineBand ((flipCell m (n+1)).trans l) u (flipCell m (n+p+1) b)).val ↔
    (fineBand ((flipCell m (n+1)).trans l) u (flipCell m (n+p+1) (leftRep a))).val <
    (fineBand ((flipCell m (n+1)).trans l) u (flipCell m (n+p+1) (leftRep b))).val
  rw [flip_leftRep,flip_leftRep]
  exact right_order_replace _ _ (fun he => h (leftRep_same.mpr he))

theorem left_order_same {m n p : ℕ}
    (l k : Fin m × Fin (n+1) ≃ Fin (m*(n+1))) (u : Pattern p)
    {a b : Fin m × Fin (n+p+1)} (h : leftRep (n:=n) a=leftRep (n:=n) b) :
    (leftBand l u a).val < (leftBand l u b).val ↔
      (leftBand k u a).val < (leftBand k u b).val := by
  exact right_order_same ((flipCell m (n+1)).trans l) ((flipCell m (n+1)).trans k) u
    (leftRep_same.mp h)

theorem all_orders_eq {α : Type*} {N : ℕ} (l k : α ≃ Fin N)
    (h : ∀ a b, (l a).val < (l b).val ↔ (k a).val < (k b).val) : l=k := by
  let g : Fin N → Fin N := fun i => k (l.symm i)
  have hmono : StrictMono g := by
    intro i j hij
    exact (h (l.symm i) (l.symm j)).mp (by simpa)
  have gid := hmono.eq_id
  apply Equiv.ext
  intro a
  have hv := congrFun gid (l a)
  simpa [g] using hv.symm

/-- Abstract double contraction: same per-block order on both bands, and
    same order on the composition of their representatives, determines the
    entire linear permutation. -/
theorem orders_reconstruct {α : Type*} {N : ℕ} (l k : α ≃ Fin N)
    (R L : α → α)
    (rSame : ∀ a b, R a=R b → ((l a).val<(l b).val ↔ (k a).val<(k b).val))
    (rL : ∀ a b, R a≠R b → ((l a).val<(l b).val ↔ (l (R a)).val<(l (R b)).val))
    (rK : ∀ a b, R a≠R b → ((k a).val<(k b).val ↔ (k (R a)).val<(k (R b)).val))
    (lSame : ∀ a b, L a=L b → ((l a).val<(l b).val ↔ (k a).val<(k b).val))
    (lL : ∀ a b, L a≠L b → ((l a).val<(l b).val ↔ (l (L a)).val<(l (L b)).val))
    (lK : ∀ a b, L a≠L b → ((k a).val<(k b).val ↔ (k (L a)).val<(k (L b)).val))
    (core : ∀ a b, (l (L (R a))).val<(l (L (R b))).val ↔
      (k (L (R a))).val<(k (L (R b))).val) : l=k := by
  apply all_orders_eq l k
  intro a b
  by_cases hR : R a=R b
  · exact rSame a b hR
  · rw [rL a b hR, rK a b hR]
    by_cases hL : L (R a)=L (R b)
    · exact lSame _ _ hL
    · rw [lL _ _ hL, lK _ _ hL]
      exact core a b

end LeapsInBounds.Proofs.BoundaryBand.TwoEnds
