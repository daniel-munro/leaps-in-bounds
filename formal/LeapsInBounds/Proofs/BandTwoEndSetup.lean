module
public import LeapsInBounds.Proofs.BandCount

@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand.TwoEnds
open LeapsInBounds.Folding
open LeapsInBounds.Proofs.BoundaryBand
set_option maxHeartbeats 2000000

def flipCell (m n : ℕ) : Fin m × Fin n ≃ Fin m × Fin n :=
  Equiv.prodCongr (Equiv.refl _) Fin.revPerm

theorem flip_row {m n : ℕ} (a : Fin m × Fin n) :
    (flipCell m n a).1 = a.1 := rfl

theorem flip_col {m n : ℕ} (a : Fin m × Fin n) :
    (flipCell m n a).2.val = n-(a.2.val+1) := Fin.val_rev _

theorem flip_twice {m n : ℕ} (a : Fin m × Fin n) :
    flipCell m n (flipCell m n a)=a := by
  apply Prod.ext
  · rfl
  · exact Fin.rev_rev _

theorem flip_folding {m n : ℕ} {l : Fin m × Fin n ≃ Fin (m*n)}
    (h : IsFolding l) : IsFolding ((flipCell m n).trans l) := by
  constructor
  · intro a b c d hab hb hcd hd hp
    exact h.1 (flipCell m n a) (flipCell m n b) (flipCell m n c) (flipCell m n d)
      hab (congrArg Fin.rev hb) hcd (congrArg Fin.rev hd) hp
  · intro a b c d hab hr hcd hs hp
    have ha0 := a.2.isLt
    have hb0 := b.2.isLt
    have hc0 := c.2.isLt
    have hd0 := d.2.isLt
    have hab' : (flipCell m n a).2.val=(flipCell m n b).2.val+1 := by
      rw [flip_col,flip_col]; omega
    have hcd' : (flipCell m n c).2.val=(flipCell m n d).2.val+1 := by
      rw [flip_col,flip_col]; omega
    have hp' : (flipCell m n b).2.val%2=(flipCell m n d).2.val%2 := by
      rw [flip_col,flip_col]; omega
    have hu := h.2 (flipCell m n b) (flipCell m n a) (flipCell m n d) (flipCell m n c)
      hab' hr.symm hcd' hs.symm hp'
    change ¬Cross (l (flipCell m n a)).val (l (flipCell m n b)).val
      (l (flipCell m n c)).val (l (flipCell m n d)).val
    rwa [cross_rev_l,cross_rev_r]

noncomputable def flipFold {m n : ℕ} (l : Fold m n) : Fold m n :=
  ⟨(flipCell m n).trans l.val, flip_folding l.property⟩

theorem flipFold_twice {m n : ℕ} (l : Fold m n) : flipFold (flipFold l)=l := by
  apply Subtype.ext
  apply Equiv.ext
  intro a
  change l.val (flipCell m n (flipCell m n a))=l.val a
  rw [flip_twice]

noncomputable def flipRoot {m n : ℕ} {a : Fin m × Fin n} (l : Rooted a) :
    Rooted (flipCell m n a) := by
  refine ⟨flipFold l.val, ?_⟩
  change (l.val.val (flipCell m n (flipCell m n a))).val=0
  rw [flip_twice,l.property]

theorem flipRoot_injective {m n : ℕ} (a : Fin m × Fin n) :
    Function.Injective (flipRoot (a:=a)) := by
  intro x y h
  apply Subtype.ext
  have heq : flipFold x.val=flipFold y.val := congrArg Subtype.val h
  have h' := congrArg flipFold heq
  simpa only [flipFold_twice] using h'

/-- The normalized root can be kept at any coarse cell outside the enlarged
    column, not only at the origin. -/
theorem fineBand_rootedAt {m n p : ℕ} {a : Fin m × Fin (n+1)}
    (ha : a.2.val<n) (l : Rooted a) (u : Pattern p) :
    (fineBand l.val.val u (keep a)).val=0 := by
  have hraw : bandRaw l.val.val u (keep a)=0 := by
    unfold bandRaw
    rw [keep_parent,l.property]
    simp [bandSlot,keep,ha]
  by_contra hz
  let b := (fineBand l.val.val u).symm ⟨0, (fineBand l.val.val u (keep a)).isLt |> Nat.zero_lt_of_lt⟩
  have hlt : (fineBand l.val.val u b).val < (fineBand l.val.val u (keep a)).val := by
    simp only [b,Equiv.apply_symm_apply]
    change 0 < (fineBand l.val.val u (keep a)).val
    exact Nat.pos_of_ne_zero hz
  have hbad := (fineBand_lt l.val.val u b (keep a)).mp hlt
  rw [hraw] at hbad
  omega

noncomputable def rightAt {m n p : ℕ} {a : Fin m × Fin (n+1)}
    (ha : a.2.val<n) (x : Rooted a × Pattern p) :
    Rooted (keep (p:=p) a) :=
  ⟨⟨fineBand x.1.val.val x.2, fineBand_folding x.1.val.property x.2⟩,
    fineBand_rootedAt ha x.1 x.2⟩

theorem rightAt_injective {m n p : ℕ} {a : Fin m × Fin (n+1)}
    (ha : a.2.val<n) :
    Function.Injective (rightAt (p:=p) ha) := by
  intro x y h
  have h' : fineBand x.1.val.val x.2=fineBand y.1.val.val y.2 :=
    congrArg (fun f : Rooted (keep (p:=p) a) => f.val.val) h
  exact Prod.ext (Subtype.ext (Subtype.ext (fineBand_base_recover h')))
    (fineBand_pattern_recover (Nat.zero_lt_of_lt a.1.isLt) h')

noncomputable def leftAt {m n p : ℕ} {a : Fin m × Fin (n+1)}
    (ha : 0<a.2.val) (x : Rooted a × Pattern p) :
    Rooted (flipCell m (n+p+1) (keep (flipCell m (n+1) a))) :=
  flipRoot (rightAt (p:=p) (show (flipCell m (n+1) a).2.val<n by
    rw [flip_col]; omega) (flipRoot x.1,x.2))

theorem leftAt_injective {m n p : ℕ} {a : Fin m × Fin (n+1)}
    (ha : 0<a.2.val) : Function.Injective (leftAt (p:=p) ha) := by
  intro x y h
  have h' := flipRoot_injective _ h
  have h'' := rightAt_injective _ h'
  exact Prod.ext (flipRoot_injective a (congrArg Prod.fst h'')) (congrArg (fun q : Rooted (flipCell m (n+1) a) × Pattern p => q.2) h'')

/-- Generic inclusion-exclusion: two injective images of equal-sized domains
    count twice their cardinality minus an upper bound on the intersection. -/
theorem lower_union {A B C D : Type*} [Finite A] [Finite B] [Finite C] [Finite D]
    (f : A → C) (g : B → C) (hf : Function.Injective f) (hg : Function.Injective g)
    (i : {c : C // (∃ a, f a=c) ∧ ∃ b, g b=c} → D)
    (hi : Function.Injective i) :
    Nat.card A + Nat.card B ≤ Nat.card C + Nat.card D := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  letI : Fintype B := Fintype.ofFinite B
  letI : Fintype C := Fintype.ofFinite C
  letI : Fintype D := Fintype.ofFinite D
  let S : Finset C := Finset.univ.image f
  let T : Finset C := Finset.univ.image g
  have hs : S.card=Fintype.card A := Finset.card_image_of_injective _ hf
  have ht : T.card=Fintype.card B := Finset.card_image_of_injective _ hg
  have hu : (S∪T).card≤Fintype.card C := Finset.card_le_univ _
  have hI : (S∩T).card≤Nat.card D := by
    let j : ↥(S∩T) → {c : C // (∃ a, f a=c) ∧ ∃ b, g b=c} := fun z =>
      ⟨z.val, by
        have h := Finset.mem_inter.mp z.property
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h.1
        obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h.2
        exact ⟨⟨a,ha⟩,⟨b,hb⟩⟩⟩
    have hj : Function.Injective j := by
      intro x y h; exact Subtype.ext (congrArg (fun z : {c : C // (∃ a, f a=c) ∧ ∃ b, g b=c} => z.val) h)
    have H := Nat.card_le_card_of_injective (i.comp j) (hi.comp hj)
    rwa [Nat.card_eq_fintype_card,Fintype.card_coe] at H
  have htotal := Finset.card_union_add_card_inter S T
  rw [hs,ht] at htotal
  rw [Nat.card_eq_fintype_card (α:=A),Nat.card_eq_fintype_card (α:=B),
    Nat.card_eq_fintype_card (α:=C)]
  omega

end LeapsInBounds.Proofs.BoundaryBand.TwoEnds
