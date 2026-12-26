module
public import LeapsInBounds.Proofs.BandOverlapSeams

/-! The central block is encoded with both neighboring auxiliary cells
at extreme ranks. This proves the sharpened correction involving the
number of linear open-meander words, rather than the unrestricted stamp
count for the central block. -/
@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand.TwoEnds
open LeapsInBounds.Folding
open LeapsInBounds.Proofs.BoundaryBand
open LeapsInBounds.Proofs.MapFoldingBlocks
set_option maxHeartbeats 4000000

def farAux (g : ℕ) : Fin (g+2) := ⟨g+1,by omega⟩
def FixedEnds (g : ℕ) :=
  {f : Fold 1 (g+2) // (f.val (0,0)).val=0 ∧ (f.val (0,farAux g)).val=g+1}

instance fixedEndsFinite (g : ℕ) : Finite (FixedEnds g) := by
  unfold FixedEnds
  infer_instance

theorem rank_min_zero {α : Type*} {N : ℕ} (f : α ≃ Fin N) (a : α)
    (h : ∀ b, a≠b → (f a).val<(f b).val) : (f a).val=0 := by
  by_contra ha
  let b := f.symm ⟨0,Nat.zero_lt_of_lt (f a).isLt⟩
  have hb : (f b).val=0 := by simp [b]
  have hne : a≠b := fun he => ha (he.symm ▸ hb)
  have hh := h b hne
  omega

theorem rank_max_last {α : Type*} {N : ℕ} (f : α ≃ Fin N) (a : α)
    (h : ∀ b, a≠b → (f b).val<(f a).val) : (f a).val=N-1 := by
  by_contra ha
  let z : Fin N := ⟨N-1,by have := (f a).isLt; omega⟩
  let b := f.symm z
  have hb : (f b).val=N-1 := by simp [b,z]
  have hne : a≠b := fun he => ha (he.symm ▸ hb)
  have hh := h b hne
  have hlt := (f a).isLt
  omega

noncomputable def middleAux {m n p : ℕ} (hn : 0<n) (h : n≤p)
    (l : Fold (m+1) (n+p+1)) : Fold 1 ((p-n+1)+2) :=
  stripFold (n-1) ((p-n+1)+2) (by omega) l

theorem auxFirst_region {n p : ℕ} (hn : 0<n) (h : n≤p) :
    region (n:=n) (shiftCol (n-1) (by omega : n-1+((p-n+1)+2)≤n+p+1)
      (0 : Fin ((p-n+1)+2)))=0 := by
  apply (region_zero _).mpr
  change n-1+0<n
  omega

theorem auxLast_region {n p : ℕ} (hn : 0<n) (h : n≤p) :
    region (n:=n) (shiftCol (n-1) (by omega : n-1+((p-n+1)+2)≤n+p+1)
      (farAux (p-n+1)))=2 := by
  apply (region_two h _).mpr
  change p<n-1+((p-n+1)+1)
  omega

theorem auxInterior_region {n p : ℕ} (hn : 0<n) (h : n≤p) (a : Fin ((p-n+1)+2))
    (ha : a≠0) (hb : a≠farAux (p-n+1)) :
    region (n:=n) (shiftCol (n-1) (by omega : n-1+((p-n+1)+2)≤n+p+1) a)=1 := by
  apply (region_one _).mpr
  change n≤n-1+a.val ∧ n-1+a.val≤p
  have ha' : a.val≠0 := fun he => ha (Fin.ext he)
  have hb' : a.val≠p-n+1+1 := fun he => hb (Fin.ext he)
  have hlt := a.isLt
  omega

theorem middleFirst_order {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) (a : Fin ((p-n+1)+2)) (ha : a≠0) :
    ((middleAux hn h (rowCanonical hm x.val.val)).val (0,0)).val <
      ((middleAux hn h (rowCanonical hm x.val.val)).val (0,a)).val ↔
    orientation (n:=n) (rowCanonical hm x.val.val)=true := by
  unfold middleAux
  rw [strip_lt]
  have hreg : region (n:=n) (shiftCol (n-1) (by omega : n-1+((p-n+1)+2)≤n+p+1)
      (0 : Fin ((p-n+1)+2))) <
      region (n:=n) (shiftCol (n-1) (by omega : n-1+((p-n+1)+2)≤n+p+1) a) := by
    rw [auxFirst_region hn h]
    by_cases he : a=farAux (p-n+1)
    · rw [he,auxLast_region hn h]; decide
    · rw [auxInterior_region hn h a ha he]; decide
  rw [rowRegion_order hm hn h x _ _ hreg]
  simp [orientation]

theorem middleLast_order {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) (a : Fin ((p-n+1)+2))
    (ha : a≠farAux (p-n+1)) :
    ((middleAux hn h (rowCanonical hm x.val.val)).val (0,a)).val <
      ((middleAux hn h (rowCanonical hm x.val.val)).val (0,farAux (p-n+1))).val ↔
    orientation (n:=n) (rowCanonical hm x.val.val)=true := by
  unfold middleAux
  rw [strip_lt]
  have hreg : region (n:=n) (shiftCol (n-1) (by omega : n-1+((p-n+1)+2)≤n+p+1) a) <
      region (n:=n) (shiftCol (n-1) (by omega : n-1+((p-n+1)+2)≤n+p+1) (farAux (p-n+1))) := by
    rw [auxLast_region hn h]
    by_cases he : a=0
    · rw [he,auxFirst_region hn h]; decide
    · rw [auxInterior_region hn h a he ha]; decide
  rw [rowRegion_order hm hn h x _ _ hreg]
  simp [orientation]

theorem middleAux_extreme {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) :
    let f := middleAux hn h (rowCanonical hm x.val.val)
    if orientation (n:=n) (rowCanonical hm x.val.val) then
      (f.val (0,0)).val=0 ∧ (f.val (0,farAux (p-n+1))).val=p-n+2
    else
      (f.val (0,0)).val=p-n+2 ∧ (f.val (0,farAux (p-n+1))).val=0 := by
  let f := middleAux hn h (rowCanonical hm x.val.val)
  change if orientation (n:=n) (rowCanonical hm x.val.val) then _ else _
  split
  · rename_i he
    constructor
    · apply rank_min_zero
      intro b hb
      have hb0 : b.2≠0 := fun h' => hb (Prod.ext (Subsingleton.elim _ _) h').symm
      have hbb : b=(0,b.2) := Prod.ext (Subsingleton.elim _ _) rfl
      rw [hbb]
      exact (middleFirst_order hm hn h x b.2 hb0).mpr he
    · have hh : (f.val (0,farAux (p-n+1))).val=1*((p-n+1)+2)-1 := by
        apply rank_max_last
        intro b hb
        have hb0 : b.2≠farAux (p-n+1) := fun h' => hb (Prod.ext (Subsingleton.elim _ _) h').symm
        have hbb : b=(0,b.2) := Prod.ext (Subsingleton.elim _ _) rfl
        rw [hbb]
        exact (middleLast_order hm hn h x b.2 hb0).mpr he
      simpa using hh
  · rename_i he
    constructor
    · have hh : (f.val (0,0)).val=1*((p-n+1)+2)-1 := by
        apply rank_max_last
        intro b hb
        have hb0 : b.2≠0 := fun h' => hb (Prod.ext (Subsingleton.elim _ _) h').symm
        have hbb : b=(0,b.2) := Prod.ext (Subsingleton.elim _ _) rfl
        rw [hbb]
        have hc := (middleFirst_order hm hn h x b.2 hb0)
        change (f.val (0,0)).val<(f.val (0,b.2)).val ↔ _ at hc
        have hne : (f.val (0,0)).val≠(f.val (0,b.2)).val := fun hp =>
          hb0 (congrArg Prod.snd (f.val.injective (Fin.ext hp))).symm
        have hnot : ¬(f.val (0,0)).val<(f.val (0,b.2)).val := fun hlt => he (hc.mp hlt)
        omega
      simpa using hh
    · apply rank_min_zero
      intro b hb
      have hb0 : b.2≠farAux (p-n+1) := fun h' => hb (Prod.ext (Subsingleton.elim _ _) h').symm
      have hbb : b=(0,b.2) := Prod.ext (Subsingleton.elim _ _) rfl
      rw [hbb]
      have hc := (middleLast_order hm hn h x b.2 hb0)
      change (f.val (0,b.2)).val<(f.val (0,farAux (p-n+1))).val ↔ _ at hc
      have hne : (f.val (0,b.2)).val≠(f.val (0,farAux (p-n+1))).val := fun hp =>
        hb0 (congrArg Prod.snd (f.val.injective (Fin.ext hp)))
      have hnot : ¬ (f.val (0,b.2)).val<(f.val (0,farAux (p-n+1))).val := fun hlt => he (hc.mp hlt)
      change (f.val (0,farAux (p-n+1))).val < (f.val (0,b.2)).val
      omega

noncomputable def middleFixed {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) : FixedEnds (p-n+1) := by
  let f := middleAux hn h (rowCanonical hm x.val.val)
  have he := middleAux_extreme hm hn h x
  by_cases ho : orientation (n:=n) (rowCanonical hm x.val.val)=true
  · rw [if_pos ho] at he
    exact ⟨f, he.1, he.2⟩
  · rw [if_neg ho] at he
    refine ⟨flipFold f, ?_, ?_⟩
    · change (f.val (flipCell 1 ((p-n+1)+2) (0,0))).val=0
      have hflip : flipCell 1 ((p-n+1)+2) (0,0)=(0,farAux (p-n+1)) := by
        apply Prod.ext
        · rfl
        · apply Fin.ext
          rw [flip_col]
          simp [farAux]
      rw [hflip]
      exact he.2
    · change (f.val (flipCell 1 ((p-n+1)+2) (0,farAux (p-n+1)))).val=p-n+1+1
      have hflip : flipCell 1 ((p-n+1)+2) (0,farAux (p-n+1))=(0,0) := by
        apply Prod.ext
        · rfl
        · apply Fin.ext
          rw [flip_col]
          simp [farAux]
      rw [hflip]
      exact he.1

theorem middleFixed_val {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) :
    (middleFixed hm hn h x).val =
      if orientation (n:=n) (rowCanonical hm x.val.val)=true then
        middleAux hn h (rowCanonical hm x.val.val) else
        flipFold (middleAux hn h (rowCanonical hm x.val.val)) := by
  by_cases ho : orientation (n:=n) (rowCanonical hm x.val.val)=true <;> simp [middleFixed,ho]

theorem middleAux_order {m n p : ℕ} (hn : 0<n) (h : n≤p) (l : Fold (m+1) (n+p+1))
    (a b : Fin (p-n+1)) :
    ((middleAux hn h l).val (0,⟨a.val+1,by have := a.isLt; omega⟩)).val <
      ((middleAux hn h l).val (0,⟨b.val+1,by have := b.isLt; omega⟩)).val ↔
      ((middleStrip l).val (0,a)).val < ((middleStrip l).val (0,b)).val := by
  unfold middleAux middleStrip
  rw [strip_lt,strip_lt]
  have ha : shiftCol (n-1) (by omega : n-1+((p-n+1)+2)≤n+p+1)
      (⟨a.val+1,by have := a.isLt; omega⟩ : Fin ((p-n+1)+2)) =
      shiftCol n (by omega : n+(p-n+1)≤n+p+1) a := Fin.ext (by
        change n-1+(a.val+1)=n+a.val; omega)
  have hb : shiftCol (n-1) (by omega : n-1+((p-n+1)+2)≤n+p+1)
      (⟨b.val+1,by have := b.isLt; omega⟩ : Fin ((p-n+1)+2)) =
      shiftCol n (by omega : n+(p-n+1)≤n+p+1) b := Fin.ext (by
        change n-1+(b.val+1)=n+b.val; omega)
  rw [ha,hb]

theorem middleFixed_recover {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p)
    (x y : BothCyclic (m:=m) (n:=n) (p:=p) hn)
    (ho : orientation (n:=n) (rowCanonical hm x.val.val)=orientation (n:=n) (rowCanonical hm y.val.val))
    (he : middleFixed hm hn h x=middleFixed hm hn h y) :
    middleStrip (n:=n) (rowCanonical hm x.val.val)=middleStrip (n:=n) (rowCanonical hm y.val.val) := by
  have he' := congrArg Subtype.val he
  rw [middleFixed_val,middleFixed_val,ho] at he'
  have haux : middleAux hn h (rowCanonical hm x.val.val)=middleAux hn h (rowCanonical hm y.val.val) := by
    split at he'
    · exact he'
    · have hh := congrArg flipFold he'
      simpa only [flipFold_twice] using hh
  apply Subtype.ext
  apply all_orders_eq
  intro a b
  have ha : a=(0,a.2) := Prod.ext (Subsingleton.elim _ _) rfl
  have hb : b=(0,b.2) := Prod.ext (Subsingleton.elim _ _) rfl
  rw [ha,hb,←middleAux_order hn h _ a.2 b.2,←middleAux_order hn h _ a.2 b.2,haux]

noncomputable def exactSeamCode {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) :
    Rooted (origin m 0) × Bool × Rooted (lastAnchor 0 n) × FixedEnds (p-n+1) × Rooted (origin 0 n) :=
  let f := rowCanonical hm x.val.val
  (canonicalColumn hm hn h x,orientation (n:=n) f,leftSeam f,middleFixed hm hn h x,rightSeam f)

theorem exactSeamCode_inj {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p) :
    Function.Injective (exactSeamCode (m:=m) (n:=n) (p:=p) hm hn h) := by
  intro x y he
  apply seamCode_inj hm hn h
  have h0 := congrArg (fun z : Rooted (origin m 0) × Bool × Rooted (lastAnchor 0 n) × FixedEnds (p-n+1) × Rooted (origin 0 n) => z.1) he
  have h1 := congrArg (fun z => z.2.1) he
  have h2 := congrArg (fun z => z.2.2.1) he
  have h3 := middleFixed_recover hm hn h x y h1 (congrArg (fun z => z.2.2.2.1) he)
  have h4 := congrArg (fun z => z.2.2.2.2) he
  exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4)))

/-- Full seam correction: the central component is a legal strip with both
auxiliary endpoints occupying the two extremes. No claim of surjectivity of
this encoding is needed for the bound. -/
theorem H_overlap_exactSeams (m n p : ℕ) (hm : 0<m) (hn : 0<n) (h : n≤p) :
    2*(H m n*H 0 (p+1)) ≤ H m (n+p)+
      2*H m 0*H 0 n*H 0 n*Nat.card (FixedEnds (p-n+1)) := by
  have hb := lower_union (rootedBand (m:=m) (n:=n) (p:=p) hn)
    (leftCyclic (m:=m) (n:=n) (p:=p) hn)
    (rootedBand_injective hn) (leftCyclic_inj hn) (exactSeamCode hm hn h) (exactSeamCode_inj hm hn h)
  simp only [Nat.card_prod] at hb
  have hbool : Nat.card Bool=2 := by rw [Nat.card_eq_fintype_card]; decide
  rw [hbool,rooted_card_eq (lastAnchor m n) (origin m n),
    rooted_card_eq (lastAnchor 0 n) (origin 0 n)] at hb
  rw [Nat.two_mul]
  change H m n*H 0 (p+1)+H m n*H 0 (p+1)≤H m (n+p)+H m 0*(2*(H 0 n*(Nat.card (FixedEnds (p-n+1))*H 0 n))) at hb
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hb

theorem H_overlap_exact_from (m n p L R U D G T : ℕ)
    (hm : 0<m) (hn : 0<n) (h : n≤p)
    (hl : L≤H m n) (hr : R≤H 0 (p+1)) (hu : H m 0≤U)
    (hd : H 0 n≤D) (hg : Nat.card (FixedEnds (p-n+1))≤G)
    (hnum : T+2*U*D*D*G≤2*(L*R)) : T≤H m (n+p) := by
  have hb := H_overlap_exactSeams m n p hm hn h
  have h1 := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hl hr)
  have h2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hu) hd) hd) hg
  have h3 := hnum.trans (h1.trans (hb.trans (Nat.add_le_add_left h2 _)))
  omega

end LeapsInBounds.Proofs.BoundaryBand.TwoEnds
