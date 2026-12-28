import LeapsInBounds.Proofs.Geo.Bridge

/-! Fano tests for private column domains. Mark a low point i. Any two
three-element traces on its rows are Fano lines, even if their points
have high total degree or the two traces coincide. -/

namespace C1584.Scan
open Finset Packed Matrix
open LeapsInBounds.Proofs.CoveringDesignSeven (I)
set_option maxHeartbeats 2000000

variable {x y i j k : Label} {X : Design} {r : I → Block} {s : J → Block}

private lemma inTable {l : Fin 6} (tab : (field x i).val.map (column r) = ↑(cols l))
    (mem : j ∈ field x i) : column r j ∈ cols l := by
  have h : column r j ∈ (field x i).val.map (column r) :=
    Multiset.mem_map.mpr ⟨j,mem,rfl⟩
  rwa [tab,Multiset.mem_coe] at h

/-- Only the mark i is required to be low. The points j and k may coincide. -/
theorem traceCount (h : Link x X) (ix : i ≠ x) (jx : j ≠ x) (kx : k ≠ x)
    (di : degree X i = 7) (ij : mult X i j = 3) (ik : mult X i k = 3) :
    let n := (through X {i,j,k}).card
    n = 1 ∨ n = 3 := by
  obtain ⟨l,t,inj,im,tab⟩ := markedClass h ix.symm di
  have ne : l ≠ 4 := by rintro rfl; exact noFifth ⟨h,ix.symm,inj,im⟩ tab
  have line (z : Label) (zx : z ≠ x) (iz : mult X i z = 3) :
      column t z ∈ LowCode.lines := by
    have zi : z ≠ i := by
      rintro rfl
      rw [mult_self,di] at iz
      contradiction
    apply LowCode.low_traces l ne _ (inTable tab (by simp [field,zx,zi]))
    rw [colSize inj im,degree,shared]
    exact iz
  have meet := LowCode.meet_lines _ (line j jx ij) _ (line k kx ik)
  have eq : (column t j ∩ column t k).image t = through X {i,j,k} := by
    change (LowCode.support t j ∩ LowCode.support t k).image t = _
    rw [image_inter _ _ inj,LowCode.image_support im,LowCode.image_support im]
    ext b
    simp only [through,mem_inter,mem_filter,insert_subset_iff,singleton_subset_iff]
    tauto
  rw [← card_image_of_injective _ inj,eq] at meet
  exact meet

private lemma countBits {n : ℕ} {T : Fin n → Block}
    (inj : Function.Injective T) (im : univ.image T = X)
    (f : Label → ℕ) (b : ∀ u, f u < 2^n)
    (bit : ∀ u (t : Fin n), (f u).testBit t.val = true ↔ u ∈ T t)
    (pop : ∀ m ∈ List.range (2^n), wt m = (univ.filter fun t : Fin n => m.testBit t.val).card)
    (i j k : Label) :
    wt (f i &&& f j &&& f k) = (through X {i,j,k}).card := by
  rw [pop _ (List.mem_range.mpr (Nat.lt_of_le_of_lt Nat.and_le_right (b k))),
      ← card_image_of_injective _ inj,← im]
  congr 1
  ext a
  simp only [mem_image,mem_filter,mem_univ,true_and,Nat.testBit_and,Bool.and_eq_true,bit,
    through,insert_subset_iff,singleton_subset_iff]
  constructor
  · rintro ⟨t,⟨⟨hi,hj⟩,hk⟩,rfl⟩
    exact ⟨⟨t,rfl⟩,hi,hj,hk⟩
  · rintro ⟨⟨t,rfl⟩,hi,hj,hk⟩
    exact ⟨t,⟨⟨hi,hj⟩,hk⟩,rfl⟩

theorem Fill.tripleCount (h : Fill x y X r s) (i j k : Label) :
    wt (code r i &&& code r j &&& code r k) +
      wt (privateCode s i &&& privateCode s j &&& privateCode s k) =
    (through X {i,j,k}).card := by
  rw [countBits h.inj h.im (code r) (codeLt r) (codeBit r) pop7,
      countBits h.injB h.imB (privateCode s) (privLt s) (privateBit s) pop8]
  have eq : through (X \ through X {y}) {i,j,k} =
      through X {i,j,k} \ through (through X {y}) {i,j,k} := by
    ext a
    simp only [through,mem_filter,mem_sdiff]
    tauto
  have sub : through (through X {y}) {i,j,k} ⊆ through X {i,j,k} :=
    fun _ ha => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩
  rw [eq,card_sdiff_of_subset sub,Nat.add_sub_of_le (card_le_card sub)]

private lemma away (hi : i ∈ field x y) : i ≠ x :=
  fun eq => (mem_sdiff.mp hi).2 (mem_insert.mpr (.inl eq))

theorem Fill.trace (h : Fill x y X r s)
    (hi : i ∈ field x y) (hj : j ∈ field x y) (hk : k ∈ field x y)
    (di : degree X i = 7) (ij : mult X i j = 3) (ik : mult X i k = 3) :
    let n := wt (code r i &&& code r j &&& code r k) +
      wt (privateCode s i &&& privateCode s j &&& privateCode s k)
    n = 1 ∨ n = 3 := by
  rw [h.tripleCount]
  exact traceCount h.link (away hi) (away hj) (away hk) di ij ik

def pairSize (i j : Item) := wt (i.1.1 &&& j.1.1) + wt (i.2 &&& j.2)

def traceOK (i j k : Item) : Prop :=
  i.1.2 = true → pairSize i j = 3 → pairSize i k = 3 →
  let n := wt (i.1.1 &&& j.1.1 &&& k.1.1) + wt (i.2 &&& j.2 &&& k.2)
  n = 1 ∨ n = 3

theorem Fill.traceOK (h : Fill x y X r s)
    (hi : i ∈ field x y) (hj : j ∈ field x y) (hk : k ∈ field x y) :
    Scan.traceOK (entry X r s i) (entry X r s j) (entry X r s k) := by
  simp only [Scan.traceOK,pairSize,entry,tag,decide_eq_true_eq,h.partner]
  exact h.trace hi hj hk

theorem Fill.pairBound (h : Fill x y X r s) (hi : i ∈ field x y) (hj : j ∈ field x y)
    (ij : i ≠ j) (di : (entry X r s i).1.2 = true) :
    let d := pairSize (entry X r s i) (entry X r s j)
    3 ≤ d ∧ d ≤ 5 := by
  obtain ⟨l,t,inj,im,tab⟩ := markedClass h.link (away hi).symm (of_decide_eq_true di)
  have mem : j ∈ field x i := by simp [field,away hj,ij.symm]
  have b := (show ∀ m : Fin 6, ∀ u ∈ cols m, 3 ≤ u.card ∧ u.card ≤ 5 by decide +kernel)
    l _ (inTable tab mem)
  rw [colSize inj im,degree,shared] at b
  simp only [pairSize,entry,tag,h.partner]
  exact b

end C1584.Scan
