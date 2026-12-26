module
public import LeapsInBounds.Proofs.BandOverlapPackets
public import Mathlib.Data.Finset.Max

/-! Canonical row cut and reconstruction of full overlapping-band maps from
the cyclic order of rows and the linear word in row zero. -/
@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand.TwoEnds
open LeapsInBounds.Folding
open LeapsInBounds.Proofs.BoundaryBand
open LeapsInBounds.Proofs.MapFoldingExtension (cross_cases)
open LeapsInBounds.Proofs.MapFoldingBlocks
set_option maxHeartbeats 3000000

def rowZeroOutside (m n : ℕ) (hm : 0<m) : Fin (m+1) × Fin (n+1) :=
  (⟨1,by omega⟩,0)

theorem rowEntry_exists {m n : ℕ} (l : Fold (m+1) (n+1)) :
    ∃ c : Fin (n+1), ∀ t : Fin (n+1), (l.val (0,c)).val≤(l.val (0,t)).val := by
  classical
  obtain ⟨c,_,hc⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (n+1)))
    (fun t => (l.val (0,t)).val) Finset.univ_nonempty
  exact ⟨c,fun t => hc t (Finset.mem_univ _)⟩

noncomputable def rowEntry {m n : ℕ} (hm : 0<m) (l : Fold (m+1) (n+1)) : Fin (n+1) :=
  Classical.choose (rowEntry_exists (normalize (rowZeroOutside m n hm) l).val)

theorem rowEntry_min {m n : ℕ} (hm : 0<m) (l : Fold (m+1) (n+1)) (t : Fin (n+1)) :
    ((normalize (rowZeroOutside m n hm) l).val.val (0,rowEntry hm l)).val ≤
      ((normalize (rowZeroOutside m n hm) l).val.val (0,t)).val :=
  Classical.choose_spec (rowEntry_exists (normalize (rowZeroOutside m n hm) l).val) t

noncomputable def rowCanonical {m n : ℕ} (hm : 0<m) (l : Fold (m+1) (n+1)) :
    Fold (m+1) (n+1) :=
  (normalize (0,rowEntry hm l) l).val

/-- Once cut at the entry of row zero, all row-zero cells precede every
outside cell. The assumption is just cyclic separation of this row. -/
theorem rowCanonical_first {m n : ℕ} (hm : 0<m) (l : Fold (m+1) (n+1))
    (hs : Separated l.val (fun a => a.1=0))
    (a b : Fin (m+1) × Fin (n+1)) (ha : a.1=0) (hb : b.1≠0) :
    ((rowCanonical hm l).val a).val < ((rowCanonical hm l).val b).val := by
  let z := rowZeroOutside m n hm
  let f := normalize z l
  let e : Fin (m+1) × Fin (n+1) := (0,rowEntry hm l)
  have hsf : Separated f.val.val (fun x => x.1=0) :=
    (separated_normalize z l _).mpr hs
  have hconv := convex_of_sep_inj f.val.val.injective hsf
    (z:=z) (by intro he; have hv := congrArg Fin.val he; change 1=0 at hv; omega) f.property
  have hmin : (f.val.val e).val ≤ (f.val.val a).val := by
    have hae : a=(0,a.2) := Prod.ext ha rfl
    rw [hae]
    exact rowEntry_min hm l a.2
  have hneq : (f.val.val a).val≠(f.val.val b).val := by
    intro he
    have hh := f.val.val.injective (Fin.ext he)
    exact hb (hh ▸ ha)
  have hep : e.1=0 := rfl
  have hcanon : rowCanonical hm l=(normalize e f.val).val := by
    unfold rowCanonical
    rw [normalize_twice]
  rw [hcanon]
  change cut _ (f.val.val e).val (f.val.val a).val <
    cut _ (f.val.val e).val (f.val.val b).val
  have hfa := (f.val.val a).isLt
  have hfb := (f.val.val b).isLt
  have hfe := (f.val.val e).isLt
  by_cases ht : (f.val.val b).val < (f.val.val e).val
  · unfold cut
    split <;> split <;> omega
  · have hab : (f.val.val a).val < (f.val.val b).val := by
      by_contra he
      have hbe : (f.val.val e).val≠(f.val.val b).val := by
        intro hh
        have he' := f.val.val.injective (Fin.ext hh)
        exact hb (he' ▸ hep)
      have heb : (f.val.val e).val < (f.val.val b).val := by omega
      have hba : (f.val.val b).val < (f.val.val a).val := by omega
      exact hb (hconv e a b hep ha heb hba)
    unfold cut
    split <;> split <;> omega

theorem canonical_convex_rows {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p)
    (l : BothCyclic (m:=m) (n:=n) (p:=p) hn) (i : Fin (m+1)) :
    RankConvex (rowCanonical hm l.val.val).val (fun a => a.1=i) := by
  by_cases hi : i=0
  · subst i
    intro a b c ha hb hac hcb
    by_contra hc
    have hh := rowCanonical_first hm l.val.val (row_sep hm hn h l 0) b c hb hc
    omega
  · let e : Fin (m+1) × Fin (n+p+1) := (0,rowEntry hm l.val.val)
    let f := normalize e l.val.val
    have hs := (separated_normalize e l.val.val (fun a => a.1=i)).mpr (row_sep hm hn h l i)
    exact convex_of_sep_inj f.val.val.injective hs (z:=e)
      (fun he => hi he.symm) f.property

theorem convex_compare {α : Type*} {N : ℕ} {l : α → Fin N}
    {P : α → Prop} (h : RankConvex l P) (a b c : α)
    (ha : P a) (hb : P b) (hc : ¬P c) (hi : Function.Injective l) :
    (l a).val < (l c).val ↔ (l b).val < (l c).val := by
  have hac : (l a).val≠(l c).val := fun h => hc (hi (Fin.ext h) ▸ ha)
  have hbc : (l b).val≠(l c).val := fun h => hc (hi (Fin.ext h) ▸ hb)
  constructor
  · intro h1
    by_contra h2
    exact hc (h a b c ha hb h1 (by omega))
  · intro h1
    by_contra h2
    exact hc (h b a c hb ha h1 (by omega))

theorem row_compare {m n : ℕ} (l : Fin m × Fin n ≃ Fin (m*n))
    (hv : ∀ i : Fin m, RankConvex l (fun a => a.1=i))
    (a b c d : Fin m × Fin n) (hac : a.1=c.1) (hbd : b.1=d.1)
    (hab : a.1≠b.1) :
    (l a).val < (l b).val ↔ (l c).val < (l d).val := by
  have h1 := convex_compare (hv a.1) a c b rfl hac.symm (Ne.symm hab) l.injective
  have h2 := convex_compare (hv b.1) b d c rfl hbd.symm
    (by simpa only [←hac] using hab) l.injective
  have hcb : (l c).val≠(l b).val := fun he =>
    hab (hac.trans (congrArg Prod.fst (l.injective (Fin.ext he))))
  have hcd : (l c).val≠(l d).val := fun he =>
    hab (hac.trans ((congrArg Prod.fst (l.injective (Fin.ext he))).trans hbd.symm))
  omega

theorem adjacent_reverse {m n : ℕ} (l : Fin m × Fin n ≃ Fin (m*n))
    (hf : IsFolding l) (hv : ∀ i : Fin m, RankConvex l (fun a => a.1=i))
    (i j : Fin m) (hij : j.val=i.val+1) (x y : Fin n) :
    (l (i,x)).val < (l (i,y)).val ↔ (l (j,y)).val < (l (j,x)).val := by
  by_cases hxy : x=y
  · subst y; simp
  have hi : i≠j := fun he => by have hh := congrArg Fin.val he; omega
  have hinj : (l (i,x)).val≠(l (i,y)).val := fun he => hxy
    (congrArg Prod.snd (l.injective (Fin.ext he)))
  have hjnj : (l (j,x)).val≠(l (j,y)).val := fun he => hxy
    (congrArg Prod.snd (l.injective (Fin.ext he)))
  have hcross := hf.1 (i,x) (j,x) (i,y) (j,y) hij rfl hij rfl rfl
  rw [cross_cases] at hcross
  have hblock1 := row_compare l hv (i,x) (j,x) (i,y) (j,x) rfl rfl hi
  have hblock2 := row_compare l hv (i,x) (j,x) (i,x) (j,y) rfl rfl hi
  have hblock3 := row_compare l hv (i,x) (j,x) (i,y) (j,y) rfl rfl hi
  have hne : (l (i,x)).val≠(l (j,x)).val := fun he => hi
    (congrArg Prod.fst (l.injective (Fin.ext he)))
  have hne1 : (l (i,y)).val≠(l (j,x)).val := fun he => hi
    (congrArg Prod.fst (l.injective (Fin.ext he)))
  have hne2 : (l (i,x)).val≠(l (j,y)).val := fun he => hi
    (congrArg Prod.fst (l.injective (Fin.ext he)))
  have hne3 : (l (i,y)).val≠(l (j,y)).val := fun he => hi
    (congrArg Prod.fst (l.injective (Fin.ext he)))
  omega

theorem row_orders_eq {m n : ℕ} (l k : Fin (m+1) × Fin n ≃ Fin ((m+1)*n))
    (hf : IsFolding l) (hg : IsFolding k)
    (hl : ∀ i : Fin (m+1), RankConvex l (fun a => a.1=i))
    (hk : ∀ i : Fin (m+1), RankConvex k (fun a => a.1=i))
    (h0 : ∀ x y : Fin n, (l (0,x)).val < (l (0,y)).val ↔
      (k (0,x)).val < (k (0,y)).val) :
    ∀ (i : Fin (m+1)) (x y : Fin n),
      (l (i,x)).val < (l (i,y)).val ↔ (k (i,x)).val < (k (i,y)).val := by
  have haux : ∀ z (hz : z<m+1) (x y : Fin n),
    (l (⟨z,hz⟩,x)).val < (l (⟨z,hz⟩,y)).val ↔
    (k (⟨z,hz⟩,x)).val < (k (⟨z,hz⟩,y)).val := by
    intro z
    induction z with
    | zero => intro hz x y; exact h0 x y
    | succ z ih =>
      intro hz x y
      have hz' : z<m+1 := by omega
      let a : Fin (m+1) := ⟨z,hz'⟩
      let b : Fin (m+1) := ⟨z+1,hz⟩
      rw [←adjacent_reverse l hf hl a b rfl y x,
        ←adjacent_reverse k hg hk a b rfl y x]
      exact ih hz' y x
  intro i x y
  exact haux i.val i.isLt x y

end LeapsInBounds.Proofs.BoundaryBand.TwoEnds
