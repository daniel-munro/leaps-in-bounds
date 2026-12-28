module
public import LeapsInBounds.Proofs.C1584.RowOrder

/-! Derive the private search constraints from any actual 15-row link. -/
@[expose] public section
namespace C1584.Scan
open Finset Matrix Packed
open LeapsInBounds.Proofs.CoveringDesignSeven (I decode)
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

theorem floor7 {x i : Label} {X : Design} (l : Link x X) (xi : x ≠ i) :
    7 ≤ degree X i := by
  have b := sum_le_sum (s := field x i) (fun j hj => markedMin l xi hj)
  rw [countOn,sum_congr rfl (fun _ hb => sixInField l xi hb),sum_const,sum_const,
      smul_eq_mul,smul_eq_mul,fieldCard xi] at b
  unfold degree
  omega

theorem pop7 : ∀ b ∈ List.range 128, wt b = (decode b).card := by decide +kernel

theorem pop8 : ∀ b ∈ List.range 256, wt b =
    (univ.filter fun j : J => b.testBit j.val).card := by decide +kernel

theorem codeLt (r : I → Block) (i : Label) : code r i < 128 :=
  (show ∀ c ∈ (univ : Finset I).powerset, encode c < 128 by decide +kernel)
    (column r i) (mem_powerset.mpr (subset_univ _))

theorem privLt (s : J → Block) (i : Label) : privateCode s i < 256 :=
  (bit8 _ (mem_powerset.mpr (subset_univ _))).1

theorem codeCount (r : I → Block) (i : Label) :
    wt (code r i) = (column r i).card := by
  rw [pop7 _ (List.mem_range.mpr (codeLt r i)),Packed.code,encCol _ (mem_powerset.mpr (subset_univ _))]

theorem both {n : ℕ} {X : Design} (s : Fin n → Block)
    (inj : Function.Injective s) (im : univ.image s = X)
    (f : Label → ℕ) (b : ∀ i, f i < 2^n)
    (bit : ∀ i (t : Fin n), (f i).testBit t.val = true ↔ i ∈ s t)
    (pop : ∀ m ∈ List.range (2^n), wt m = (univ.filter fun t : Fin n => m.testBit t.val).card)
    (i j : Label) : wt (f i &&& f j) = mult X i j := by
  rw [pop _ (List.mem_range.mpr (Nat.lt_of_le_of_lt Nat.and_le_left (b i))),
    ← card_image_of_injective _ inj,mult,← im]
  congr 1
  ext a
  simp only [mem_image,mem_filter,mem_univ,true_and,Nat.testBit_and,Bool.and_eq_true,bit,
    through,insert_subset_iff,singleton_subset_iff]
  constructor
  · rintro ⟨t,⟨hi,hj⟩,rfl⟩
    exact ⟨⟨t,rfl⟩,hi,hj⟩
  · rintro ⟨⟨t,rfl⟩,hi,hj⟩
    exact ⟨t,⟨hi,hj⟩,rfl⟩

def tag (X : Design) (r : I → Block) (i : Label) : Tag := (code r i,decide (degree X i = 7))

structure Side (x y : Label) (X : Design) (r : I → Block) : Prop where
  link : Link x X
  diff : x ≠ y
  inj : Function.Injective r
  im : univ.image r = through X {y}

variable {x y : Label} {X : Design} {r : I → Block}

theorem Side.seven (h : Side x y X r) : degree X y = 7 := by
  rw [degree,← h.im,card_image_of_injective _ h.inj,card_univ,Fintype.card_fin]

theorem Side.low (h : Side x y X r) {i : Label} (hi : i ∈ field x y) (di : degree X i = 7) :
    wt (code r i) = 3 := by
  have a := (mem_sdiff.mp hi).2
  simp only [mem_insert,mem_singleton,not_or] at a
  rw [codeCount,colSize h.inj h.im,degree,shared]
  exact Packed.tight x X h.link y i h.diff.symm a.1 (Ne.symm a.2) h.seven di

theorem Side.degreeSum (h : Side x y X r) : (∑ i ∈ field x y, degree X i) = 98 := by
  have sx : degree X x = 15 := by
    have eq : through X {x} = X :=
      filter_eq_self.mpr fun b hb => singleton_subset_iff.mpr (h.link.rows b hb).2
    rw [degree,eq,h.link.count]
  have n := sum_sdiff (f := degree X) (subset_univ ({x,y} : Block))
  have sz : ∀ b ∈ X, b.card = 8 := fun b hb => (h.link.rows b hb).1
  have all : (∑ i : Label, degree X i) = 120 := by
    rw [countOn]
    simp only [inter_univ]
    rw [sum_congr rfl sz,sum_const,smul_eq_mul,h.link.count]
  rw [sum_pair h.diff,all,sx,h.seven] at n
  unfold field
  omega

theorem Side.budgetOK (h : Side x y X r) :
    ((field x y).filter fun i => degree X i ≠ 7).card ≤ 7 := by
  have bound : ∀ i ∈ field x y, 7 + (if degree X i ≠ 7 then 1 else 0) ≤ degree X i := by
    intro i hi
    have xi : x ≠ i := fun e => (mem_sdiff.mp hi).2 (mem_insert.mpr (.inl e.symm))
    have := floor7 h.link xi
    split <;> omega
  have le := sum_le_sum bound
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      fieldCard h.diff,h.degreeSum] at le
  omega

structure Fill (x y : Label) (X : Design) (r : I → Block) (s : J → Block)
    : Prop extends Side x y X r where
  injB : Function.Injective s
  imB : univ.image s = X \ through X {y}

variable {s : J → Block}

theorem Fill.partner (h : Fill x y X r s) (i j : Label) :
    wt (code r i &&& code r j) + wt (privateCode s i &&& privateCode s j) = mult X i j := by
  have a := both r h.inj h.im (code r) (codeLt r) (codeBit r) pop7 i j
  have b := both s h.injB h.imB (privateCode s) (privLt s) (privateBit s) pop8 i j
  rw [a,b]
  have eq : through (X \ through X {y}) {i,j} =
      through X {i,j} \ through (through X {y}) {i,j} := by
    ext u
    simp only [through,mem_filter,mem_sdiff]
    tauto
  have sub : through (through X {y}) {i,j} ⊆ through X {i,j} := by
    intro u hu
    obtain ⟨a,c⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨(mem_filter.mp a).1,c⟩
  unfold mult
  rw [eq,card_sdiff_of_subset sub,Nat.add_sub_of_le (card_le_card sub)]

theorem Fill.point (h : Fill x y X r s) (i : Label) :
    wt (code r i) + wt (privateCode s i) = degree X i := by
  simpa only [Nat.and_self,mult_self] using h.partner i i

def entry (X : Design) (r : I → Block) (s : J → Block) (i : Label) : Item :=
  (tag X r i,privateCode s i)

theorem Fill.good (h : Fill x y X r s) {i : Label} (hi : i ∈ field x y) :
    sizeOK (entry X r s i) := by
  refine ⟨privLt s i,?_,?_⟩
  · change wt (code r i) < 16
    have le := card_le_univ (column r i)
    rw [codeCount]
    rw [Fintype.card_fin] at le
    omega
  · simp only [entry,tag,decide_eq_true_eq,h.point]
    have xi : x ≠ i := fun e => (mem_sdiff.mp hi).2 (mem_insert.mpr (.inl e.symm))
    have := floor7 h.link xi
    split <;> omega

theorem Fill.pair (h : Fill x y X r s) {i j : Label}
    (hi : i ∈ field x y) (hj : j ∈ field x y) (ij : i ≠ j) :
    couple (entry X r s i) (entry X r s j) := by
  have ix : i ≠ x := fun e => (mem_sdiff.mp hi).2 (mem_insert.mpr (.inl e))
  have jx : j ≠ x := fun e => (mem_sdiff.mp hj).2 (mem_insert.mpr (.inl e))
  simp only [couple,entry,tag,decide_eq_true_eq,h.partner]
  exact Packed.tight x X h.link i j ix jx ij

theorem Fill.cover (h : Fill x y X r s) {i j k : Label}
    (hi : i ∈ field x y) (hj : j ∈ field x y) (hk : k ∈ field x y) :
    triple (entry X r s i) (entry X r s j) (entry X r s k) := by
  obtain ⟨m,hm,mi,mj,mk⟩ := covers3 h.link h.diff hi hj hk
  intro bad
  by_cases mem : m ∈ through X {y}
  · rw [← h.im] at mem
    obtain ⟨t,_,rfl⟩ := mem_image.mp mem
    have ne := bne_iff_ne.mp (nonzero3 ((codeBit r i t).mpr mi)
      ((codeBit r j t).mpr mj) ((codeBit r k t).mpr mk))
    rw [Nat.and_assoc] at ne
    exact False.elim (ne bad)
  · have sub : m ∈ X \ through X {y} := mem_sdiff.mpr ⟨hm,mem⟩
    rw [← h.imB] at sub
    obtain ⟨t,_,rfl⟩ := mem_image.mp sub
    exact bne_iff_ne.mp (nonzero3 ((privateBit s i t).mpr mi)
      ((privateBit s j t).mpr mj) ((privateBit s k t).mpr mk))

end C1584.Scan
