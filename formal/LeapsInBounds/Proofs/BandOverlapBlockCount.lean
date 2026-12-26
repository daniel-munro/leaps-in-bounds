module
public import LeapsInBounds.Proofs.BandOverlapBlocks

@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand.TwoEnds
open LeapsInBounds.Folding
open LeapsInBounds.Proofs.BoundaryBand
open LeapsInBounds.Proofs.MapFoldingBlocks
set_option maxHeartbeats 3000000

noncomputable def stripFold {m w : ℕ} (j s : ℕ) (hj : j+s≤w+1)
    (l : Fold (m+1) (w+1)) : Fold 1 s :=
  ⟨restrictEquiv 0 j (by omega) hj l.val,
    isFolding_restrict (r:=1) (s:=s) 0 j (by omega) hj l.property⟩

def shiftCol {w s : ℕ} (j : ℕ) (hj : j+s≤w+1) (a : Fin s) : Fin (w+1) :=
  ⟨j+a.val,by have := a.isLt; omega⟩

theorem strip_lt {m w : ℕ} (j s : ℕ) (hj : j+s≤w+1)
    (l : Fold (m+1) (w+1)) (a b : Fin s) :
    ((stripFold j s hj l).val (0,a)).val < ((stripFold j s hj l).val (0,b)).val ↔
      (l.val (0,shiftCol j hj a)).val < (l.val (0,shiftCol j hj b)).val := by
  unfold stripFold
  rw [restrict_lt_general]
  rfl

noncomputable def leftStrip {m n p : ℕ} (l : Fold (m+1) (n+p+1)) : Fold 1 n :=
  stripFold 0 n (by omega) l
noncomputable def middleStrip {m n p : ℕ} (l : Fold (m+1) (n+p+1)) : Fold 1 (p-n+1) :=
  stripFold n (p-n+1) (by omega) l
noncomputable def rightStrip {m n p : ℕ} (l : Fold (m+1) (n+p+1)) : Fold 1 n :=
  stripFold (p+1) n (by omega) l

theorem same_left_order {m n p : ℕ} (X Y : Fold (m+1) (n+p+1))
    (he : leftStrip X=leftStrip Y) (a b : Fin (n+p+1))
    (ha : a.val<n) (hb : b.val<n) :
    (X.val (0,a)).val < (X.val (0,b)).val ↔ (Y.val (0,a)).val < (Y.val (0,b)).val := by
  let aa : Fin n := ⟨a.val,ha⟩
  let bb : Fin n := ⟨b.val,hb⟩
  have ha' : shiftCol 0 (by omega : 0+n≤n+p+1) aa=a := Fin.ext (by simp [shiftCol,aa])
  have hb' : shiftCol 0 (by omega : 0+n≤n+p+1) bb=b := Fin.ext (by simp [shiftCol,bb])
  rw [←ha',←hb',←strip_lt 0 n _ X aa bb,←strip_lt 0 n _ Y aa bb]
  change ((leftStrip X).val (0,aa)).val < ((leftStrip X).val (0,bb)).val ↔
    ((leftStrip Y).val (0,aa)).val < ((leftStrip Y).val (0,bb)).val
  rw [he]

theorem same_middle_order {m n p : ℕ} (X Y : Fold (m+1) (n+p+1))
    (he : middleStrip X=middleStrip Y) (a b : Fin (n+p+1))
    (ha : n≤a.val ∧ a.val≤p) (hb : n≤b.val ∧ b.val≤p) :
    (X.val (0,a)).val < (X.val (0,b)).val ↔ (Y.val (0,a)).val < (Y.val (0,b)).val := by
  let aa : Fin (p-n+1) := ⟨a.val-n,by have := ha.1; have := ha.2; omega⟩
  let bb : Fin (p-n+1) := ⟨b.val-n,by have := hb.1; have := hb.2; omega⟩
  have ha' : shiftCol n (by omega : n+(p-n+1)≤n+p+1) aa=a :=
    Fin.ext (by change n+(a.val-n)=a.val; have := ha.1; omega)
  have hb' : shiftCol n (by omega : n+(p-n+1)≤n+p+1) bb=b :=
    Fin.ext (by change n+(b.val-n)=b.val; have := hb.1; omega)
  rw [←ha',←hb',←strip_lt n (p-n+1) _ X aa bb,←strip_lt n (p-n+1) _ Y aa bb]
  change ((middleStrip X).val (0,aa)).val < ((middleStrip X).val (0,bb)).val ↔
    ((middleStrip Y).val (0,aa)).val < ((middleStrip Y).val (0,bb)).val
  rw [he]

theorem same_right_order {m n p : ℕ} (X Y : Fold (m+1) (n+p+1))
    (he : rightStrip X=rightStrip Y) (a b : Fin (n+p+1))
    (ha : p<a.val) (hb : p<b.val) :
    (X.val (0,a)).val < (X.val (0,b)).val ↔ (Y.val (0,a)).val < (Y.val (0,b)).val := by
  let aa : Fin n := ⟨a.val-(p+1),by have := a.isLt; omega⟩
  let bb : Fin n := ⟨b.val-(p+1),by have := b.isLt; omega⟩
  have ha' : shiftCol (p+1) (by omega : p+1+n≤n+p+1) aa=a :=
    Fin.ext (by change p+1+(a.val-(p+1))=a.val; omega)
  have hb' : shiftCol (p+1) (by omega : p+1+n≤n+p+1) bb=b :=
    Fin.ext (by change p+1+(b.val-(p+1))=b.val; omega)
  rw [←ha',←hb',←strip_lt (p+1) n _ X aa bb,←strip_lt (p+1) n _ Y aa bb]
  change ((rightStrip X).val (0,aa)).val < ((rightStrip X).val (0,bb)).val ↔
    ((rightStrip Y).val (0,aa)).val < ((rightStrip Y).val (0,bb)).val
  rw [he]

noncomputable def orientation {m n p : ℕ} (l : Fold (m+1) (n+p+1)) : Bool :=
  decide ((l.val (0,0)).val < (l.val (0,farRight n p)).val)

theorem rowBlock_orders_eq {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p)
    (x y : BothCyclic (m:=m) (n:=n) (p:=p) hn)
    (heO : orientation (n:=n) (rowCanonical hm x.val.val)=orientation (n:=n) (rowCanonical hm y.val.val))
    (heL : leftStrip (n:=n) (rowCanonical hm x.val.val)=leftStrip (n:=n) (rowCanonical hm y.val.val))
    (heC : middleStrip (n:=n) (rowCanonical hm x.val.val)=middleStrip (n:=n) (rowCanonical hm y.val.val))
    (heR : rightStrip (n:=n) (rowCanonical hm x.val.val)=rightStrip (n:=n) (rowCanonical hm y.val.val)) :
    rowFold (rowCanonical hm x.val.val)=rowFold (rowCanonical hm y.val.val) := by
  let X := rowCanonical hm x.val.val
  let Y := rowCanonical hm y.val.val
  have ho : (X.val (0,0)).val<(X.val (0,farRight n p)).val ↔
      (Y.val (0,0)).val<(Y.val (0,farRight n p)).val := by
    simpa only [orientation,decide_eq_decide] using heO
  have hcmp : ∀ a b : Fin (n+p+1),
      (X.val (0,a)).val<(X.val (0,b)).val ↔
      (Y.val (0,a)).val<(Y.val (0,b)).val := by
    intro a b
    by_cases he : region (n:=n) a=region (n:=n) b
    · have ha2 := region_le (n:=n) a
      have hh : region (n:=n) a=0 ∨ region (n:=n) a=1 ∨ region (n:=n) a=2 := by omega
      rcases hh with hz|hz|hz
      · exact same_left_order X Y heL a b ((region_zero a).mp hz)
          ((region_zero b).mp (he.symm.trans hz))
      · exact same_middle_order X Y heC a b ((region_one a).mp hz)
          ((region_one b).mp (he.symm.trans hz))
      · exact same_right_order X Y heR a b ((region_two h a).mp hz)
          ((region_two h b).mp (he.symm.trans hz))
    · rcases lt_or_gt_of_ne he with hab|hba
      · exact (rowRegion_order hm hn h x a b hab).trans
          (ho.trans (rowRegion_order hm hn h y a b hab).symm)
      · have hh := (rowRegion_order hm hn h x b a hba).trans
          (ho.trans (rowRegion_order hm hn h y b a hba).symm)
        change (X.val (0,b)).val<(X.val (0,a)).val ↔ (Y.val (0,b)).val<(Y.val (0,a)).val at hh
        have hab : a≠b := fun hc => he (congrArg (region (n:=n)) hc)
        have hxne : (X.val (0,a)).val≠(X.val (0,b)).val :=
          fun hc => hab (congrArg Prod.snd (X.val.injective (Fin.ext hc)))
        have hyne : (Y.val (0,a)).val≠(Y.val (0,b)).val :=
          fun hc => hab (congrArg Prod.snd (Y.val.injective (Fin.ext hc)))
        omega
  apply Subtype.ext
  apply all_orders_eq
  intro a b
  have ha : a=(0,a.2) := Prod.ext (Subsingleton.elim _ _) rfl
  have hb : b=(0,b.2) := Prod.ext (Subsingleton.elim _ _) rfl
  rw [ha,hb,row_lt X a.2 b.2,row_lt Y a.2 b.2]
  exact hcmp a.2 b.2

noncomputable def blockCode {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) :
    Rooted (origin m 0) × Bool × Fold 1 n × Fold 1 (p-n+1) × Fold 1 n :=
  let f := rowCanonical hm x.val.val
  (canonicalColumn hm hn h x,orientation (n:=n) f,leftStrip f,middleStrip f,rightStrip f)

theorem blockCode_inj {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p) :
    Function.Injective (blockCode (m:=m) (n:=n) (p:=p) hm hn h) := by
  intro x y he
  apply rowCode_inj hm hn h
  apply Prod.ext
  · exact congrArg (fun z : Rooted (origin m 0) × Bool × Fold 1 n × Fold 1 (p-n+1) × Fold 1 n => z.1) he
  · exact rowBlock_orders_eq hm hn h x y
      (congrArg (fun z => z.2.1) he) (congrArg (fun z => z.2.2.1) he)
      (congrArg (fun z => z.2.2.2.1) he) (congrArg (fun z => z.2.2.2.2) he)

/-- The overlap correction from the three disjoint row blocks, before
using the auxiliary-seam refinements. -/
theorem H_overlap_blocks (m n p : ℕ) (hm : 0<m) (hn : 0<n) (h : n≤p) :
    2*(H m n*H 0 (p+1)) ≤ H m (n+p)+
      2*H m 0*count 1 n*count 1 n*count 1 (p-n+1) := by
  have hb := lower_union (rootedBand (m:=m) (n:=n) (p:=p) hn)
    (leftCyclic (m:=m) (n:=n) (p:=p) hn)
    (rootedBand_injective hn) (leftCyclic_inj hn) (blockCode hm hn h) (blockCode_inj hm hn h)
  simp only [Nat.card_prod] at hb
  have hbool : Nat.card Bool=2 := by rw [Nat.card_eq_fintype_card]; decide
  rw [hbool] at hb
  rw [rooted_card_eq (lastAnchor m n) (origin m n)] at hb
  rw [Nat.two_mul]
  change H m n*H 0 (p+1)+H m n*H 0 (p+1)≤H m (n+p)+H m 0*(2*(count 1 n*(count 1 (p-n+1)*count 1 n))) at hb
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hb

 theorem H_overlap_blocks_from (m n p L R U D G T : ℕ)
    (hm : 0<m) (hn : 0<n) (h : n≤p)
    (hl : L≤H m n) (hr : R≤H 0 (p+1)) (hu : H m 0≤U)
    (hd : count 1 n≤D) (hg : count 1 (p-n+1)≤G)
    (hnum : T+2*U*D*D*G≤2*(L*R)) :
    T≤H m (n+p) := by
  have hb := H_overlap_blocks m n p hm hn h
  have h1 := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hl hr)
  have h2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hu) hd) hd) hg
  have h3 := hnum.trans (h1.trans (hb.trans (Nat.add_le_add_left h2 _)))
  omega

end LeapsInBounds.Proofs.BoundaryBand.TwoEnds
