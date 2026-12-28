module
public import LeapsInBounds.Proofs.C1584.Marked

/-! Section 2. Start from one 15-row link, mark a degree-seven point
and restrict the weights of the thirteen other columns. -/
@[expose] public section
namespace C1584
open Finset LeapsInBounds.CoveringDesign

def field (x y : Label) : Block := univ \ {x,y}

theorem fieldCard {x y : Label} (xy : x ≠ y) : (field x y).card = 13 := by
  rw [field,card_sdiff_of_subset (subset_univ _),card_pair xy,card_univ,Fintype.card_fin]

theorem markedPair {x y i j : Label} {X : Design} (l : Link x X) (xy : x ≠ y)
    (hi : i ∈ field x y) (hj : j ∈ field x y) (ij : i ≠ j) :
    ∃ b ∈ through X {y}, i ∈ b ∧ j ∈ b := by
  have ni := (mem_sdiff.mp hi).2
  have nj := (mem_sdiff.mp hj).2
  have card : (insert i (insert j ({x,y} : Block))).card = 4 := by
    rw [card_insert_of_notMem (fun h => (mem_insert.mp h).elim ij ni),
        card_insert_of_notMem nj,card_pair xy]
  obtain ⟨b,hb,sub⟩ := l.cover _ card (by simp)
  exact ⟨b,mem_filter.mpr ⟨hb,singleton_subset_iff.mpr (sub (by simp))⟩,
    sub (by simp), sub (by simp)⟩

theorem sixInField {x y : Label} {X : Design} (l : Link x X) (xy : x ≠ y)
    {b : Block} (hb : b ∈ through X {y}) : (b ∩ field x y).card = 6 := by
  obtain ⟨mem,hby⟩ := mem_filter.mp hb
  obtain ⟨sz,xin⟩ := l.rows b mem
  have sub : ({x,y} : Block) ⊆ b := insert_subset_iff.mpr ⟨xin,hby⟩
  have eq : b ∩ field x y = b \ {x,y} := by ext i; simp [field]
  rw [eq,card_sdiff_of_subset sub,sz,card_pair xy]

theorem markedMin {x y : Label} {X : Design} (l : Link x X) (xy : x ≠ y)
    {i : Label} (hi : i ∈ field x y) : 3 ≤ degree (through X {y}) i := by
  let A := through X {y}
  let V := (field x y).erase i
  have sz : V.card = 12 := by unfold V; rw [card_erase_of_mem hi,fieldCard xy]
  have pos : ∀ j ∈ V, 1 ≤ (through A (insert j {i})).card := by
    intro j hj
    obtain ⟨ji,hj'⟩ := mem_erase.mp hj
    obtain ⟨b,hb,bi,bj⟩ := markedPair l xy hi hj' ji.symm
    exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hb,insert_subset_iff.mpr ⟨bj,singleton_subset_iff.mpr bi⟩⟩⟩
  have row : ∀ b ∈ through A {i}, (b ∩ V).card = 5 := by
    intro b hb
    obtain ⟨mem,sub⟩ := mem_filter.mp hb
    have eq : b ∩ V = (b ∩ field x y).erase i := by
      ext j
      simp [V,and_left_comm]
    rw [eq,card_erase_of_mem (mem_inter.mpr ⟨singleton_subset_iff.mp sub,hi⟩),sixInField l xy mem]
  have s := sum_le_sum pos
  rw [countExtension,sum_congr rfl row,sum_const,sum_const,smul_eq_mul,smul_eq_mul,sz] at s
  change 3 ≤ (through A {i}).card
  omega

def wide (V : Block) (A : Design) (k : ℕ) : Block := V.filter (fun i => k ≤ degree A i)

/-- We count columns of weight at least four, five and six cumulatively.
The possibilities encode the extra weights (6), (5,4) and (4,4,4). -/
def Profiles (V : Block) (A : Design) : Prop :=
  (∀ i ∈ V, 3 ≤ degree A i ∧ degree A i ≤ 6) ∧
  ((wide V A 4).card = 1 ∧ (wide V A 5).card = 1 ∧ (wide V A 6).card = 1 ∨
   (wide V A 4).card = 2 ∧ (wide V A 5).card = 1 ∧ (wide V A 6).card = 0 ∨
   (wide V A 4).card = 3 ∧ (wide V A 5).card = 0 ∧ (wide V A 6).card = 0)

theorem profiles {x y : Label} {X : Design} (l : Link x X) (xy : x ≠ y)
    (dy : degree X y = 7) : Profiles (field x y) (through X {y}) := by
  let V := field x y
  let A := through X {y}
  have nv : V.card = 13 := fieldCard xy
  have na : A.card = 7 := dy
  have row : ∀ b ∈ A, (b ∩ V).card = 6 := fun _ hb => sixInField l xy hb
  have total : (∑ i ∈ V, degree A i) = 42 := by
    rw [countOn,sum_congr rfl row,sum_const,smul_eq_mul,na]
  have limits : ∀ i ∈ V, 3 ≤ degree A i ∧ degree A i ≤ 6 := by
    intro i hi
    have low : ∀ j ∈ V.erase i, 3 ≤ degree A j :=
      fun _ hj => markedMin l xy (mem_erase.mp hj).2
    have le := sum_le_sum low
    rw [sum_const, smul_eq_mul,card_erase_of_mem hi,nv] at le
    have eq := sum_erase_add V (degree A) hi
    exact ⟨markedMin l xy hi, by omega⟩
  have decomp : ∀ i ∈ V, degree A i = 3 + (if 4 ≤ degree A i then 1 else 0) +
      (if 5 ≤ degree A i then 1 else 0) + (if 6 ≤ degree A i then 1 else 0) := by
    intro i hi
    obtain ⟨a,b⟩ := limits i hi
    split_ifs <;> omega
  have mono (j k : ℕ) (jk : j ≤ k) : (wide V A k).card ≤ (wide V A j).card := by
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, jk.trans (mem_filter.mp hi).2⟩
  have a := mono 4 5 (by decide)
  have b := mono 5 6 (by decide)
  rw [sum_congr rfl decomp,sum_add_distrib,sum_add_distrib,sum_add_distrib,
      ← sum_filter,← sum_filter,← sum_filter] at total
  simp only [sum_const,smul_eq_mul,Nat.mul_one,nv] at total
  change Profiles V A
  refine ⟨limits, ?_⟩
  unfold wide at *
  omega

end C1584
