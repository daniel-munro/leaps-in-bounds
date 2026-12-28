module
public import LeapsInBounds.Proofs.C1584.FinalCase

/-! A data-only formulation of the remaining check. Each of the thirteen
points carries a seven-bit common column and two eight-bit private columns.
Keeping both private columns on the same list entry retains the alignment. -/
@[expose] public section
namespace C1584.Matrix
open Finset Packed LeapsInBounds.CoveringDesign
open LeapsInBounds.Proofs.CoveringDesignSeven (I)
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

abbrev Entry := ℕ × ℕ × ℕ
abbrev Pool := List Entry
def sharedCol (a : Entry) := a.1
def leftCol (a : Entry) := a.2.1
def rightCol (a : Entry) := a.2.2

def hit3 (p : Entry → ℕ) (i j k : Entry) : Bool := p i &&& p j &&& p k != 0

def validSide (t : Pool) (p : Entry → ℕ) : Prop :=
  (∀ a ∈ t, p a < 256) ∧
  (∀ n ∈ List.range 8, (t.filter fun a => (p a).testBit n).length = 7) ∧
  (∀ i ∈ t, ∀ j ∈ t, ∀ k ∈ t, (hit3 sharedCol i j k || hit3 p i j k) = true)

def valid (k : Fin 6) (t : Pool) : Prop :=
  (t.map sharedCol).Perm (representatives k) ∧ validSide t leftCol ∧ validSide t rightCol

def zero4 (p : Entry → ℕ) (i j k l : Entry) : Bool := p i &&& p j &&& p k &&& p l == 0
def miss4 (i j k l : Entry) : Bool :=
  zero4 sharedCol i j k l && zero4 leftCol i j k l && zero4 rightCol i j k l
def pairsNeeded (t : Pool) (i j : Entry) : ℕ :=
  ((t.filter fun k => t.any (miss4 i j k)).length + 5) / 6
def needed (t : Pool) (i : Entry) := ((t.map (pairsNeeded t i)).sum + 6) / 7
def score (t : Pool) := (t.map (needed t)).sum

/-- Open finite assertion. A proof for one k handles all label orders. -/
def check (k : Fin 6) : Prop := ∀ t : Pool, valid k t → 49 ≤ score t

instance (t : Pool) (p : Entry → ℕ) : Decidable (validSide t p) := by
  unfold validSide
  infer_instance
instance (k : Fin 6) (t : Pool) : Decidable (valid k t) := by unfold valid; infer_instance

theorem sumList (V : Block) (f : Label → Entry) (p : Entry → ℕ) :
    ((V.toList.map f).map p).sum = ∑ i ∈ V, p (f i) := by
  rw [← Multiset.sum_coe,← Multiset.map_coe,← Multiset.map_coe,coe_toList,Multiset.map_map]
  rfl

theorem countList (V : Block) (f : Label → Entry) (p : Entry → Bool) :
    ((V.toList.map f).filter p).length = (V.filter fun i => p (f i)).card := by
  rw [List.filter_map,List.length_map,← List.toFinset_card_of_nodup
    (List.Nodup.filter _ (nodup_toList V)),List.toFinset_filter,toList_toFinset]
  rfl

abbrev J := Fin 8
def privateCode (s : J → Block) (i : Label) : ℕ :=
  ∑ j ∈ univ.filter (fun j => i ∈ s j), 2^j.val

theorem bit8 : ∀ c ∈ (univ : Finset J).powerset, (∑ j ∈ c, 2^j.val : ℕ) < 256 ∧
    ∀ j : J, (∑ a ∈ c, 2^a.val : ℕ).testBit j.val = true ↔ j ∈ c := by decide +kernel

theorem privateBit (s : J → Block) (i : Label) (j : J) :
    (privateCode s i).testBit j.val = true ↔ i ∈ s j := by
  unfold privateCode
  rw [(bit8 _ (mem_powerset.mpr (subset_univ _))).2]
  simp

theorem chooseRows {x y : Label} {X : Design} (h : Link x X) (d : degree X y = 7) :
    ∃ s : J → Block, univ.image s = X \ through X {y} := by
  let U := X \ through X {y}
  have count : U.card = 8 := by
    unfold U
    rw [card_sdiff_of_subset (show through X {y} ⊆ X from filter_subset _ _),h.count,show (through X {y}).card = 7 from d]
  let e := (equivFinOfCardEq count).symm
  refine ⟨fun i => (e i).val,?_⟩
  ext a
  constructor
  · intro ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact (e i).property
  · intro ha
    obtain ⟨i,hi⟩ := e.surjective ⟨a,ha⟩
    exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩

theorem covers3 {x y : Label} {X : Design} (h : Link x X) (xy : x ≠ y)
    {i j k : Label} (hi : i ∈ field x y) (hj : j ∈ field x y) (hk : k ∈ field x y) :
    ∃ b ∈ X, i ∈ b ∧ j ∈ b ∧ k ∈ b := by
  by_cases ij : i = j
  · subst j
    obtain ⟨b,hb,bi,bk⟩ := anyPair h xy hi hk
    exact ⟨b,(mem_filter.mp hb).1,bi,bi,bk⟩
  by_cases ik : i = k
  · subst k
    obtain ⟨b,hb,bi,bj⟩ := anyPair h xy hi hj
    exact ⟨b,(mem_filter.mp hb).1,bi,bj,bi⟩
  by_cases jk : j = k
  · subst k
    obtain ⟨b,hb,bi,bj⟩ := anyPair h xy hi hj
    exact ⟨b,(mem_filter.mp hb).1,bi,bj,bj⟩
  have diff {a : Label} (ha : a ∈ field x y) : a ≠ x := fun e =>
    (mem_sdiff.mp ha).2 (mem_insert.mpr (.inl e))
  have sz : ({i,j,k,x} : Block).card = 4 := by
    rw [card_insert_of_notMem (by simp [ij,ik,diff hi]),
      card_insert_of_notMem (by simp [jk,diff hj]),card_pair (diff hk)]
  obtain ⟨b,hb,sub⟩ := h.cover _ sz (by simp)
  exact ⟨b,hb,sub (by simp),sub (by simp),sub (by simp)⟩

theorem nonzero3 {a b c n : ℕ} (u : a.testBit n = true) (v : b.testBit n = true)
    (w : c.testBit n = true) : (a &&& b &&& c != 0) = true := by
  rw [bne_iff_ne]
  intro eq
  have bad := congrArg (fun m : ℕ => m.testBit n) eq
  simp [Nat.testBit_and,u,v,w] at bad

theorem privateValid {x y : Label} {X : Design} {r : I → Block} {s : J → Block}
    (h : Link x X) (xy : x ≠ y) (im : univ.image r = through X {y})
    (is : univ.image s = X \ through X {y}) (f : Label → Entry) (p : Entry → ℕ)
    (a : ∀ i, sharedCol (f i) = code r i) (b : ∀ i, p (f i) = privateCode s i) :
    validSide ((field x y).toList.map f) p := by
  refine ⟨?_,?_,?_⟩
  · intro c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    rw [b]
    exact (bit8 _ (mem_powerset.mpr (subset_univ _))).1
  · intro n hn
    let j : J := ⟨n,List.mem_range.mp hn⟩
    have hb : s j ∈ X \ through X {y} := by rw [← is]; exact mem_image_of_mem s (mem_univ j)
    obtain ⟨mx,my⟩ := mem_sdiff.mp hb
    obtain ⟨sz,bx⟩ := h.rows _ mx
    have ny : y ∉ s j := fun m => my (mem_filter.mpr ⟨mx,singleton_subset_iff.mpr m⟩)
    rw [countList]
    have eq : ((field x y).filter fun i => (p (f i)).testBit n) = (s j).erase x := by
      ext i
      rw [mem_filter,b,show (privateCode s i).testBit n = true ↔ _ from privateBit s i j]
      simp [field]
      grind
    rw [eq,card_erase_of_mem bx,sz]
  · intro u hu v hv w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hw
    obtain ⟨c,hc,ci,cj,ck⟩ := covers3 h xy (mem_toList.mp hi) (mem_toList.mp hj) (mem_toList.mp hk)
    apply Bool.or_eq_true_iff.mpr
    by_cases m : c ∈ through X {y}
    · rw [← im] at m
      obtain ⟨t,_,rfl⟩ := mem_image.mp m
      left
      simp only [hit3,a]
      exact nonzero3 ((codeBit r i t).mpr ci) ((codeBit r j t).mpr cj) ((codeBit r k t).mpr ck)
    · have mn : c ∈ X \ through X {y} := mem_sdiff.mpr ⟨hc,m⟩
      rw [← is] at mn
      obtain ⟨t,_,rfl⟩ := mem_image.mp mn
      right
      simp only [hit3,b]
      exact nonzero3 ((privateBit s i t).mpr ci) ((privateBit s j t).mpr cj) ((privateBit s k t).mpr ck)

end C1584.Matrix
