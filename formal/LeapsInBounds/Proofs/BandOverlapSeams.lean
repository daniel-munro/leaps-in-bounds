module
public import LeapsInBounds.Proofs.BandOverlapBlockCount

/-! Each side block may be encoded as a rooted strip after adjoining the
geometrically neighboring central cell, reducing the side-word factor
from S(d) to R(d+1). The central block is still bounded by S(g) here. -/
@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand.TwoEnds
open LeapsInBounds.Folding
open LeapsInBounds.Proofs.BoundaryBand
open LeapsInBounds.Proofs.MapFoldingBlocks
set_option maxHeartbeats 4000000

theorem normalized_side_order {m n : ℕ} (l : Fold m n) (e a b : Fin m × Fin n)
    (hs : (l.val a).val < (l.val e).val ↔ (l.val b).val < (l.val e).val) :
    ((normalize e l).val.val a).val < ((normalize e l).val.val b).val ↔
      (l.val a).val < (l.val b).val := by
  change cut _ (l.val e).val (l.val a).val < cut _ (l.val e).val (l.val b).val ↔ _
  have ha := (l.val a).isLt
  have hb := (l.val b).isLt
  have he := (l.val e).isLt
  unfold cut
  split <;> split <;> omega

noncomputable def leftAux {m n p : ℕ} (l : Fold (m+1) (n+p+1)) :
    Fold 1 (n+1) := stripFold 0 (n+1) (by omega) l
noncomputable def rightAux {m n p : ℕ} (l : Fold (m+1) (n+p+1)) :
    Fold 1 (n+1) := stripFold p (n+1) (by omega) l
noncomputable def leftSeam {m n p : ℕ} (l : Fold (m+1) (n+p+1)) :
    Rooted (lastAnchor 0 n) := normalize (lastAnchor 0 n) (leftAux l)
noncomputable def rightSeam {m n p : ℕ} (l : Fold (m+1) (n+p+1)) :
    Rooted (origin 0 n) := normalize (origin 0 n) (rightAux l)

def addLast {n : ℕ} (a : Fin n) : Fin (n+1) := ⟨a.val,by have := a.isLt; omega⟩
def addFirst {n : ℕ} (a : Fin n) : Fin (n+1) := ⟨a.val+1,by have := a.isLt; omega⟩
def atN (n p : ℕ) : Fin (n+p+1) := ⟨n,by omega⟩
def atP (n p : ℕ) : Fin (n+p+1) := ⟨p,by omega⟩

theorem leftAux_order {m n p : ℕ} (l : Fold (m+1) (n+p+1))
    (a b : Fin n) :
    ((leftAux l).val (0,addLast a)).val < ((leftAux l).val (0,addLast b)).val ↔
      ((leftStrip l).val (0,a)).val < ((leftStrip l).val (0,b)).val := by
  unfold leftAux leftStrip
  rw [strip_lt,strip_lt]
  rfl

theorem rightAux_order {m n p : ℕ} (l : Fold (m+1) (n+p+1))
    (a b : Fin n) :
    ((rightAux (p:=p) l).val (0,addFirst a)).val < ((rightAux (p:=p) l).val (0,addFirst b)).val ↔
      ((rightStrip (p:=p) l).val (0,a)).val < ((rightStrip (p:=p) l).val (0,b)).val := by
  unfold rightAux rightStrip
  rw [strip_lt,strip_lt]
  have ha : shiftCol p (by omega : p+(n+1)≤n+p+1) (addFirst a) =
      shiftCol (p+1) (by omega : p+1+n≤n+p+1) a := Fin.ext (by
        change p+(a.val+1)=p+1+a.val; omega)
  have hb : shiftCol p (by omega : p+(n+1)≤n+p+1) (addFirst b) =
      shiftCol (p+1) (by omega : p+1+n≤n+p+1) b := Fin.ext (by
        change p+(b.val+1)=p+1+b.val; omega)
  rw [ha,hb]

theorem leftAux_side {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) (a : Fin n) :
    ((leftAux (p:=p) (rowCanonical hm x.val.val)).val (0,addLast a)).val <
      ((leftAux (p:=p) (rowCanonical hm x.val.val)).val (lastAnchor 0 n)).val ↔
    ((rowCanonical hm x.val.val).val (0,0)).val <
      ((rowCanonical hm x.val.val).val (0,farRight n p)).val := by
  let l := rowCanonical hm x.val.val
  let aa : Fin (n+p+1) := ⟨a.val,by have := a.isLt; omega⟩
  have ha : region (n:=n) aa=0 := (region_zero aa).mpr a.isLt
  have hb : region (n:=n) (atN n p)=1 := (region_one (atN n p)).mpr ⟨le_rfl,h⟩
  change ((leftAux l).val (0,addLast a)).val <
    ((leftAux l).val (0,⟨n,by omega⟩)).val ↔ _
  unfold leftAux
  rw [strip_lt]
  have hA : shiftCol 0 (by omega : 0+(n+1)≤n+p+1) (addLast a)=aa := Fin.ext (by simp [shiftCol,addLast,aa])
  have hB : shiftCol 0 (by omega : 0+(n+1)≤n+p+1) (⟨n,by omega⟩ : Fin (n+1))=atN n p := Fin.ext (by simp [shiftCol,atN])
  rw [hA,hB]
  exact rowRegion_order hm hn h x aa (atN n p) (by omega)

theorem rightAux_side {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) (a : Fin n) :
    ((rightAux (p:=p) (rowCanonical hm x.val.val)).val (origin 0 n)).val <
      ((rightAux (p:=p) (rowCanonical hm x.val.val)).val (0,addFirst a)).val ↔
    ((rowCanonical hm x.val.val).val (0,0)).val <
      ((rowCanonical hm x.val.val).val (0,farRight n p)).val := by
  let l := rowCanonical hm x.val.val
  let aa : Fin (n+p+1) := ⟨p+1+a.val,by have := a.isLt; omega⟩
  have ha : region (n:=n) (atP n p)=1 := (region_one (atP n p)).mpr ⟨h,le_rfl⟩
  have hb : region (n:=n) aa=2 := (region_two h aa).mpr (by change p<p+1+a.val; omega)
  change ((rightAux l).val (0,0)).val <
    ((rightAux l).val (0,addFirst a)).val ↔ _
  unfold rightAux
  rw [strip_lt]
  have hA : shiftCol p (by omega : p+(n+1)≤n+p+1) (0 : Fin (n+1))=atP n p := Fin.ext (by simp [shiftCol,atP])
  have hB : shiftCol p (by omega : p+(n+1)≤n+p+1) (addFirst a)=aa :=
    Fin.ext (by change p+(a.val+1)=p+1+a.val; omega)
  rw [hA,hB]
  exact rowRegion_order hm hn h x (atP n p) aa (by omega)

theorem leftSeam_lt {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) (a b : Fin n) :
    ((leftSeam (p:=p) (rowCanonical hm x.val.val)).val.val (0,addLast a)).val <
      ((leftSeam (p:=p) (rowCanonical hm x.val.val)).val.val (0,addLast b)).val ↔
      ((leftStrip (p:=p) (rowCanonical hm x.val.val)).val (0,a)).val <
      ((leftStrip (p:=p) (rowCanonical hm x.val.val)).val (0,b)).val := by
  let l := rowCanonical hm x.val.val
  have hs := (leftAux_side hm hn h x a).trans (leftAux_side hm hn h x b).symm
  exact (normalized_side_order (leftAux l) (lastAnchor 0 n) (0,addLast a) (0,addLast b) hs).trans
    (leftAux_order l a b)

theorem rightSeam_lt {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) (a b : Fin n) :
    ((rightSeam (p:=p) (rowCanonical hm x.val.val)).val.val (0,addFirst a)).val <
      ((rightSeam (p:=p) (rowCanonical hm x.val.val)).val.val (0,addFirst b)).val ↔
      ((rightStrip (p:=p) (rowCanonical hm x.val.val)).val (0,a)).val <
      ((rightStrip (p:=p) (rowCanonical hm x.val.val)).val (0,b)).val := by
  let l := rowCanonical hm x.val.val
  let f := (rightAux (p:=p) l).val
  have hs0 := (rightAux_side hm hn h x a).trans (rightAux_side hm hn h x b).symm
  change (f (origin 0 n)).val < (f (0,addFirst a)).val ↔
    (f (origin 0 n)).val < (f (0,addFirst b)).val at hs0
  have ha : (f (origin 0 n)).val≠(f (0,addFirst a)).val := by
    intro he
    have h' := congrArg (fun z : Fin 1 × Fin (n+1) => z.2.val) (f.injective (Fin.ext he))
    change 0=a.val+1 at h'
    omega
  have hb : (f (origin 0 n)).val≠(f (0,addFirst b)).val := by
    intro he
    have h' := congrArg (fun z : Fin 1 × Fin (n+1) => z.2.val) (f.injective (Fin.ext he))
    change 0=b.val+1 at h'
    omega
  have hs : (f (0,addFirst a)).val < (f (origin 0 n)).val ↔
      (f (0,addFirst b)).val < (f (origin 0 n)).val := by omega
  exact (normalized_side_order (rightAux l) (origin 0 n) (0,addFirst a) (0,addFirst b) hs).trans
    (rightAux_order l a b)

theorem leftSeam_recover {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p)
    (x y : BothCyclic (m:=m) (n:=n) (p:=p) hn)
    (he : leftSeam (p:=p) (rowCanonical hm x.val.val)=leftSeam (p:=p) (rowCanonical hm y.val.val)) :
    leftStrip (p:=p) (rowCanonical hm x.val.val)=leftStrip (p:=p) (rowCanonical hm y.val.val) := by
  apply Subtype.ext
  apply all_orders_eq
  intro a b
  have ha : a=(0,a.2) := Prod.ext (Subsingleton.elim _ _) rfl
  have hb : b=(0,b.2) := Prod.ext (Subsingleton.elim _ _) rfl
  rw [ha,hb,←leftSeam_lt hm hn h x a.2 b.2,←leftSeam_lt hm hn h y a.2 b.2,he]

theorem rightSeam_recover {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p)
    (x y : BothCyclic (m:=m) (n:=n) (p:=p) hn)
    (he : rightSeam (p:=p) (rowCanonical hm x.val.val)=rightSeam (p:=p) (rowCanonical hm y.val.val)) :
    rightStrip (p:=p) (rowCanonical hm x.val.val)=rightStrip (p:=p) (rowCanonical hm y.val.val) := by
  apply Subtype.ext
  apply all_orders_eq
  intro a b
  have ha : a=(0,a.2) := Prod.ext (Subsingleton.elim _ _) rfl
  have hb : b=(0,b.2) := Prod.ext (Subsingleton.elim _ _) rfl
  rw [ha,hb,←rightSeam_lt hm hn h x a.2 b.2,←rightSeam_lt hm hn h y a.2 b.2,he]

noncomputable def seamCode {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) :
    Rooted (origin m 0) × Bool × Rooted (lastAnchor 0 n) × Fold 1 (p-n+1) × Rooted (origin 0 n) :=
  let f := rowCanonical hm x.val.val
  (canonicalColumn hm hn h x,orientation (n:=n) f,leftSeam f,middleStrip f,rightSeam f)

theorem seamCode_inj {m n p : ℕ} (hm : 0<m) (hn : 0<n) (h : n≤p) :
    Function.Injective (seamCode (m:=m) (n:=n) (p:=p) hm hn h) := by
  intro x y he
  apply blockCode_inj hm hn h
  have h0 := congrArg (fun z : Rooted (origin m 0) × Bool × Rooted (lastAnchor 0 n) × Fold 1 (p-n+1) × Rooted (origin 0 n) => z.1) he
  have h1 := congrArg (fun z => z.2.1) he
  have h2 := leftSeam_recover hm hn h x y (congrArg (fun z => z.2.2.1) he)
  have h3 := congrArg (fun z => z.2.2.2.1) he
  have h4 := rightSeam_recover hm hn h x y (congrArg (fun z => z.2.2.2.2) he)
  exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4)))

theorem H_overlap_seams (m n p : ℕ) (hm : 0<m) (hn : 0<n) (h : n≤p) :
    2*(H m n*H 0 (p+1)) ≤ H m (n+p)+
      2*H m 0*H 0 n*H 0 n*count 1 (p-n+1) := by
  have hb := lower_union (rootedBand (m:=m) (n:=n) (p:=p) hn)
    (leftCyclic (m:=m) (n:=n) (p:=p) hn)
    (rootedBand_injective hn) (leftCyclic_inj hn) (seamCode hm hn h) (seamCode_inj hm hn h)
  simp only [Nat.card_prod] at hb
  have hbool : Nat.card Bool=2 := by rw [Nat.card_eq_fintype_card]; decide
  rw [hbool,rooted_card_eq (lastAnchor m n) (origin m n),
    rooted_card_eq (lastAnchor 0 n) (origin 0 n)] at hb
  rw [Nat.two_mul]
  change H m n*H 0 (p+1)+H m n*H 0 (p+1)≤H m (n+p)+H m 0*(2*(H 0 n*(count 1 (p-n+1)*H 0 n))) at hb
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hb

theorem H_overlap_seams_from (m n p L R U D G T : ℕ)
    (hm : 0<m) (hn : 0<n) (h : n≤p)
    (hl : L≤H m n) (hr : R≤H 0 (p+1)) (hu : H m 0≤U)
    (hd : H 0 n≤D) (hg : count 1 (p-n+1)≤G)
    (hnum : T+2*U*D*D*G≤2*(L*R)) : T≤H m (n+p) := by
  have hb := H_overlap_seams m n p hm hn h
  have h1 := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hl hr)
  have h2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hu) hd) hd) hg
  have h3 := hnum.trans (h1.trans (hb.trans (Nat.add_le_add_left h2 _)))
  omega

end LeapsInBounds.Proofs.BoundaryBand.TwoEnds
