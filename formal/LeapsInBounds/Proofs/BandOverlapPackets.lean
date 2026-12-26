module
public import LeapsInBounds.Proofs.BandOverlapCyclic

@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand.TwoEnds
open LeapsInBounds.Folding
open LeapsInBounds.Proofs.BoundaryBand
open LeapsInBounds.Proofs.MapFoldingExtension (cross_cases)
set_option maxHeartbeats 3000000

def rightPacket {m n p : ℕ} (i : Fin m) (x : Fin m × Fin (n+p+1)) : Prop :=
  x.1=i ∧ n≤x.2.val

def leftPacket {m n p : ℕ} (i : Fin m) (x : Fin m × Fin (n+p+1)) : Prop :=
  x.1=i ∧ x.2.val≤p

theorem rightPacket_parent {m n p : ℕ} (i : Fin m)
    {a b : Fin m × Fin (n+p+1)}
    (ha : rightPacket (n:=n) i a) (hb : rightPacket (n:=n) i b) :
    bandParent a=bandParent b := by
  apply Prod.ext
  · exact ha.1.trans hb.1.symm
  · apply Fin.ext
    change min a.2.val n=min b.2.val n
    rw [min_eq_right ha.2,min_eq_right hb.2]

theorem rightPacket_parent_ne {m n p : ℕ} (i : Fin m)
    {a b : Fin m × Fin (n+p+1)}
    (ha : rightPacket (n:=n) i a) (hb : ¬rightPacket (n:=n) i b) :
    bandParent a≠bandParent b := by
  intro he
  have hr := congrArg Prod.fst he
  have hc := congrArg (fun x : Fin m × Fin (n+1) => x.2.val) he
  change a.1=b.1 at hr
  change min a.2.val n=min b.2.val n at hc
  rw [min_eq_right ha.2] at hc
  apply hb
  exact ⟨hr.symm.trans ha.1, by omega⟩

theorem rightPacket_sep {m n p : ℕ}
    (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1))) (u : Pattern p)
    (i : Fin m) :
    Separated (fineBand l u) (rightPacket (n:=n) (p:=p) i) := by
  intro a b c d ha hb hc hd
  have hab := rightPacket_parent i ha hb
  have hac := rightPacket_parent_ne i ha hc
  have had := rightPacket_parent_ne i ha hd
  have hac' := level_ne l hac
  have had' := level_ne l had
  have h := cross_local_external (bandSlot_lt u a) (bandSlot_lt u b)
    (bandSlot_lt u c) (bandSlot_lt u d) hac' had'
  have hh : ¬ Cross (bandRaw l u a) (bandRaw l u b) (bandRaw l u c) (bandRaw l u d) := by
    unfold bandRaw
    rw [←hab]
    exact h
  rw [cross_cases] at hh ⊢
  simpa only [fineBand_lt] using hh

theorem leftPacket_flip {m n p : ℕ} (i : Fin m) (a : Fin m × Fin (n+p+1)) :
    leftPacket (n:=n) i a ↔ rightPacket (n:=n) i (flipCell m (n+p+1) a) := by
  unfold leftPacket rightPacket
  rw [flip_col,flip_row]
  have ha := a.2.isLt
  omega

theorem leftPacket_sep {m n p : ℕ}
    (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1))) (u : Pattern p)
    (i : Fin m) :
    Separated (leftBand l u) (leftPacket (n:=n) (p:=p) i) := by
  intro a b c d ha hb hc hd
  exact rightPacket_sep ((flipCell m (n+1)).trans l) u i
    (flipCell m (n+p+1) a) (flipCell m (n+p+1) b)
    (flipCell m (n+p+1) c) (flipCell m (n+p+1) d)
    ((leftPacket_flip i a).mp ha) ((leftPacket_flip i b).mp hb)
    (fun he => hc ((leftPacket_flip i c).mpr he))
    (fun he => hd ((leftPacket_flip i d).mpr he))

def lastAnchor (m n : ℕ) : Fin (m+1) × Fin (n+1) := (0,⟨n, by omega⟩)

noncomputable def leftCyclic {m n p : ℕ} (hn : 0<n)
    (x : Rooted (lastAnchor m n) × Pattern p) : Rooted (origin m (n+p)) :=
  normalize (origin m (n+p)) (leftAt (show 0<(lastAnchor m n).2.val by
    change 0<n; exact hn) x).val

theorem leftCyclic_inj {m n p : ℕ} (hn : 0<n) :
    Function.Injective (leftCyclic (m:=m) (n:=n) (p:=p) hn) := by
  intro x y he
  apply leftAt_injective (a:=lastAnchor m n) (p:=p) (show 0<(lastAnchor m n).2.val by
    change 0<n; exact hn)
  exact normalize_inj_root _ _ he

def BothCyclic {m n p : ℕ} (hn : 0<n) :=
  {l : Rooted (origin m (n+p)) //
    (∃ a : Rooted (origin m n) × Pattern p, rootedBand hn a=l) ∧
    (∃ b : Rooted (lastAnchor m n) × Pattern p, leftCyclic hn b=l)}

theorem both_right_sep {m n p : ℕ} (hn : 0<n)
    (l : BothCyclic (m:=m) (n:=n) (p:=p) hn) (i : Fin (m+1)) :
    Separated l.val.val.val (rightPacket (n:=n) (p:=p) i) := by
  obtain ⟨a,ha⟩ := l.property.1
  rw [←ha]
  exact rightPacket_sep a.1.val.val a.2 i

theorem both_left_sep {m n p : ℕ} (hn : 0<n)
    (l : BothCyclic (m:=m) (n:=n) (p:=p) hn) (i : Fin (m+1)) :
    Separated l.val.val.val (leftPacket (n:=n) (p:=p) i) := by
  obtain ⟨b,hb⟩ := l.property.2
  rw [←hb]
  unfold leftCyclic
  rw [separated_normalize]
  exact leftPacket_sep b.1.val.val b.2 i

theorem row_sep {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p)
    (l : BothCyclic (m:=m) (n:=n) (p:=p) hn) (i : Fin (m+1)) :
    Separated l.val.val.val (fun a => a.1=i) := by
  -- Cut temporarily at a point in a different row. Both end packets
  -- become convex in the same linear order; they intersect, and their
  -- union is the entire row. Convexity implies cyclic separation.
  let j : Fin (m+1) := if i.val=0 then ⟨1,by omega⟩ else 0
  have hj : j≠i := by
    intro hji
    have he := congrArg Fin.val hji
    unfold j at he
    split at he
    · change 1=i.val at he
      omega
    · change 0=i.val at he
      omega
  let z : Fin (m+1) × Fin (n+p+1) := (j,0)
  let f := normalize z l.val.val
  have hr := (separated_normalize z l.val.val (rightPacket (n:=n) (p:=p) i)).mpr
    (both_right_sep hn l i)
  have hl := (separated_normalize z l.val.val (leftPacket (n:=n) (p:=p) i)).mpr
    (both_left_sep hn l i)
  have hrc : RankConvex f.val.val (rightPacket (n:=n) (p:=p) i) :=
    convex_of_sep_inj f.val.val.injective hr (z:=z) (fun he => hj he.1) f.property
  have hlc : RankConvex f.val.val (leftPacket (n:=n) (p:=p) i) :=
    convex_of_sep_inj f.val.val.injective hl (z:=z) (fun he => hj he.1) f.property
  let t : Fin (m+1) × Fin (n+p+1) := (i,⟨n,by omega⟩)
  have hu := convex_union hrc hlc t ⟨rfl,le_rfl⟩ ⟨rfl,h⟩ f.val.val.injective
  have hrow : (fun a : Fin (m+1) × Fin (n+p+1) => rightPacket (n:=n) i a ∨ leftPacket (n:=n) i a) =
      (fun a => a.1=i) := by
    funext a
    apply propext
    constructor
    · rintro (ha|ha) <;> exact ha.1
    · intro ha
      by_cases hh : n≤a.2.val
      · exact Or.inl ⟨ha,hh⟩
      · exact Or.inr ⟨ha,by omega⟩
  rw [hrow] at hu
  exact (separated_normalize z l.val.val (fun a => a.1=i)).mp (sep_of_convex hu)

end LeapsInBounds.Proofs.BoundaryBand.TwoEnds
