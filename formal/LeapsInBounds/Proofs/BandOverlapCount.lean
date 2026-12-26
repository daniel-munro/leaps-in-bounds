module
public import LeapsInBounds.Proofs.BandOverlapRows

@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand.TwoEnds
open LeapsInBounds.Folding
open LeapsInBounds.Proofs.BoundaryBand
open LeapsInBounds.Proofs.MapFoldingBlocks
set_option maxHeartbeats 3000000

theorem restrict_lt_general {m n r s : ℕ}
    (i j : ℕ) (hi : i+r≤m) (hj : j+s≤n)
    (l : Fin m × Fin n ≃ Fin (m*n)) (a b : Fin r × Fin s) :
    (restrictEquiv i j hi hj l a).val < (restrictEquiv i j hi hj l b).val ↔
      (l (embedCell i j hi hj a)).val < (l (embedCell i j hi hj b)).val := by
  let iso := levelOrderIso i j hi hj l
  have ha : ((iso (restrictEquiv i j hi hj l a)).val).val=(l (embedCell i j hi hj a)).val :=
    congrArg Fin.val (levelOrderIso_restrictEquiv i j hi hj l a)
  have hb : ((iso (restrictEquiv i j hi hj l b)).val).val=(l (embedCell i j hi hj b)).val :=
    congrArg Fin.val (levelOrderIso_restrictEquiv i j hi hj l b)
  rw [←ha,←hb]
  change restrictEquiv i j hi hj l a < restrictEquiv i j hi hj l b ↔
    iso (restrictEquiv i j hi hj l a) < iso (restrictEquiv i j hi hj l b)
  exact iso.strictMono.lt_iff_lt.symm

noncomputable def columnFold {m n : ℕ} (l : Fold (m+1) (n+1)) :
    Fold (m+1) 1 :=
  ⟨restrictEquiv 0 0 (by omega) (by omega) l.val,
    isFolding_restrict (r:=m+1) (s:=1) 0 0 (by omega) (by omega) l.property⟩

theorem column_lt {m n : ℕ} (l : Fold (m+1) (n+1)) (a b : Fin (m+1)) :
    ((columnFold l).val (a,0)).val < ((columnFold l).val (b,0)).val ↔
      (l.val (a,0)).val < (l.val (b,0)).val := by
  unfold columnFold
  rw [restrict_lt_general]
  simp [embedCell]

noncomputable def rowFold {m n : ℕ} (l : Fold (m+1) (n+1)) : Fold 1 (n+1) :=
  ⟨restrictEquiv 0 0 (by omega) (by omega) l.val,
    isFolding_restrict (r:=1) (s:=n+1) 0 0 (by omega) (by omega) l.property⟩

theorem row_lt {m n : ℕ} (l : Fold (m+1) (n+1)) (a b : Fin (n+1)) :
    ((rowFold l).val (0,a)).val < ((rowFold l).val (0,b)).val ↔
      (l.val (0,a)).val < (l.val (0,b)).val := by
  unfold rowFold
  rw [restrict_lt_general]
  simp [embedCell]

noncomputable def canonicalColumn {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p)
    (l : BothCyclic (m:=m) (n:=n) (p:=p) hn) : Rooted (origin m 0) := by
  let f := rowCanonical hm l.val.val
  let g := columnFold f
  refine ⟨g,?_⟩
  by_contra he
  let b := g.val.symm ⟨0,(g.val (origin m 0)).isLt |> Nat.zero_lt_of_lt⟩
  have hb : (g.val b).val < (g.val (origin m 0)).val := by
    simp only [b,Equiv.apply_symm_apply]
    exact Nat.pos_of_ne_zero he
  have hb' : b=(b.1,0) := Prod.ext rfl (Subsingleton.elim _ _)
  have hb0 : b.1≠0 := by
    intro hh
    have hbb : b=origin m 0 := Prod.ext hh (Subsingleton.elim _ _)
    rw [hbb] at hb
    omega
  rw [hb'] at hb
  change (g.val (b.1,0)).val < (g.val (0,0)).val at hb
  have hc := (column_lt f b.1 0).mp hb
  have hh := rowCanonical_first hm l.val.val (row_sep hm hn h l 0) (0,0) (b.1,0) rfl hb0
  exact (Nat.lt_asymm hh hc)

/-- Cyclic overlap object encoded by the rooted row order and the linear
first-row word. -/
noncomputable def rowCode {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) :
    Rooted (origin m 0) × Fold 1 (n+p+1) :=
  (canonicalColumn hm hn h x,rowFold (rowCanonical hm x.val.val))

theorem rowCode_inj {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p) :
    Function.Injective (rowCode (m:=m) (n:=n) (p:=p) hm hn h) := by
  intro x y he
  let X := rowCanonical hm x.val.val
  let Y := rowCanonical hm y.val.val
  have hc : columnFold X=columnFold Y :=
    congrArg (fun z : Rooted (origin m 0) × Fold 1 (n+p+1) => z.1.val) he
  have hr : rowFold X=rowFold Y := congrArg Prod.snd he
  have hX := canonical_convex_rows hm hn h x
  have hY := canonical_convex_rows hm hn h y
  have hrow0 : ∀ a b : Fin (n+p+1), (X.val (0,a)).val < (X.val (0,b)).val ↔
      (Y.val (0,a)).val < (Y.val (0,b)).val := by
    intro a b
    rw [←row_lt X a b, ←row_lt Y a b,hr]
  have hrow := row_orders_eq X.val Y.val X.property Y.property hX hY hrow0
  have hfull : X.val=Y.val := by
    apply all_orders_eq
    intro a b
    by_cases hab : a.1=b.1
    · have ha : a=(a.1,a.2) := rfl
      have hb : b=(a.1,b.2) := Prod.ext hab.symm rfl
      rw [ha,hb]
      exact hrow a.1 a.2 b.2
    · rw [row_compare X.val hX a b (a.1,0) (b.1,0) rfl rfl hab,
        row_compare Y.val hY a b (a.1,0) (b.1,0) rfl rfl hab,
        ←column_lt X a.1 b.1,←column_lt Y a.1 b.1,hc]
  have hXY : X=Y := Subtype.ext hfull
  have hnxy := congrArg (normalize (origin m (n+p))) hXY
  apply Subtype.ext
  have hx : normalize (origin m (n+p)) X=x.val := by
    unfold X rowCanonical
    rw [normalize_twice,normalize_rooted]
  have hy : normalize (origin m (n+p)) Y=y.val := by
    unfold Y rowCanonical
    rw [normalize_twice,normalize_rooted]
  rwa [hx,hy] at hnxy

/-- Overlapping two-ended estimate with the full linear row word as the
overlap certificate. This is weaker than the exact three-block/seam count
but already does not contain the squared packet multiplier. -/
theorem H_overlap_row (m n p : ℕ) (hm : 0<m) (hn : 0<n) (h : n≤p) :
    2*(H m n*H 0 (p+1)) ≤ H m (n+p)+ H m 0 * count 1 (n+p+1) := by
  have hb := lower_union (rootedBand (m:=m) (n:=n) (p:=p) hn)
    (leftCyclic (m:=m) (n:=n) (p:=p) hn)
    (rootedBand_injective hn) (leftCyclic_inj hn) (rowCode hm hn h) (rowCode_inj hm hn h)
  simp only [Nat.card_prod] at hb
  rw [rooted_card_eq (lastAnchor m n) (origin m n)] at hb
  rw [Nat.two_mul]
  exact hb

theorem H_overlap_from (m n p L R U V T : ℕ) (hm : 0<m) (hn : 0<n) (h : n≤p)
    (hl : L≤H m n) (hr : R≤H 0 (p+1)) (hu : H m 0≤U)
    (hv : count 1 (n+p+1)≤V) (hnum : T+U*V≤2*(L*R)) :
    T≤H m (n+p) := by
  have hb := H_overlap_row m n p hm hn h
  have h1 := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hl hr)
  have h2 := Nat.mul_le_mul hu hv
  have h3 := hnum.trans (h1.trans (hb.trans (Nat.add_le_add_left h2 _)))
  omega

end LeapsInBounds.Proofs.BoundaryBand.TwoEnds
