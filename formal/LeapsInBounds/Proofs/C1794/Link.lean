module

public import LeapsInBounds.Proofs.C1794.Minima
public import Mathlib.Data.Fintype.EquivFin

/-! The finite problem on fourteen row positions. Equal supports are
allowed. The uniqueness condition compares a point with *every* other
point in the link, not only with the other points marked unique. -/
@[expose] public section
open Finset LeapsInBounds.CoveringDesign
namespace C1794

abbrev Point := Fin 16
abbrev Row := Fin 14
abbrev Col := Finset Row
abbrev Matrix := Point → Col

def row (S : Matrix) (r : Row) := univ.filter fun i => r ∈ S i

def singles (S : Matrix) : Finset Point :=
  univ.filter fun i => ∀ j, S i = S j → i = j

theorem single_iff {S : Matrix} {i : Point} :
    i ∈ singles S ↔ ∀ j, S i = S j → i = j := by simp [singles]

structure Link (S : Matrix) : Prop where
  weight : ∀ i, (S i).card = 7
  balance : ∀ r, (row S r).card = 8
  pair : ∀ i j, i ≠ j → 3 ≤ (S i ∩ S j).card
  triple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∃ r, r ∈ S i ∧ r ∈ S j ∧ r ∈ S k

theorem indexSet {α : Type} (s : Finset α) {n : ℕ} (h : s.card = n) :
    ∃ e : Fin n ↪ α, univ.map e = s := by
  let t : Fin n ≃ ↥s := (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans h)).symm
  let e : Fin n ↪ α := t.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨e,?_⟩
  ext b
  constructor
  · intro hb
    obtain ⟨r,_,rfl⟩ := mem_map.mp hb
    exact (t r).property
  · intro hb
    refine mem_map.mpr ⟨t.symm ⟨b,hb⟩,mem_univ _,?_⟩
    exact congrArg Subtype.val (t.apply_symm_apply ⟨b,hb⟩)

def matrixOf (e : Point ↪ Label) (f : Row ↪ Block) : Matrix :=
  fun i => univ.filter fun r => e i ∈ f r

theorem support_image {B : Design} {x : Label}
    (e : Point ↪ Label) {f : Row ↪ Block} (hf : univ.map f = through B {x}) (i : Point) :
    (matrixOf e f i).map f = through B {x,e i} := by
  change (univ.filter ((fun b : Block => e i ∈ b) ∘ f)).map f = _
  rw [← filter_map, hf]
  ext b
  simp only [mem_filter, through, insert_subset_iff, singleton_subset_iff]
  tauto

theorem to_link {B : Design} (h : IsCovering 17 9 4 B) {x : Label} (hx : x ∈ minima B)
    {e : Point ↪ Label} (he : univ.map e = univ.erase x)
    {f : Row ↪ Block} (hf : univ.map f = through B {x}) : Link (matrixOf e f) := by
  have avoid (i : Point) : x ≠ e i := by
    have a := (mem_map' e).mpr (mem_univ i)
    rw [he] at a
    exact (mem_erase.mp a).1.symm
  constructor
  · intro i
    rw [← card_map (f:=f),support_image e hf]
    exact exact_mult h hx (avoid i)
  · intro r
    have a := (mem_map' f).mpr (mem_univ r)
    rw [hf] at a
    obtain ⟨hb,sub⟩ := mem_filter.mp a
    have eq : (row (matrixOf e f) r).map e = (f r).erase x := by
      unfold row
      simp only [matrixOf,mem_filter,mem_univ,true_and]
      change (univ.filter ((fun i => i ∈ f r) ∘ e)).map e = _
      rw [← filter_map,he]
      ext i
      simp [and_comm]
    rw [← card_map (f:=e),eq,card_erase_of_mem (singleton_subset_iff.mp sub),h.1 _ hb]
  · intro i j ij
    rw [← card_map (f:=f),map_inter,support_image e hf,support_image e hf]
    have eq : through B {x,e i} ∩ through B {x,e j} = through B {x,e i,e j} := by
      ext b
      simp only [mem_inter,through,mem_filter,insert_subset_iff,singleton_subset_iff]
      tauto
    rw [eq]
    exact triples h _ (card_eq_three.mpr
      ⟨x,e i,e j,avoid i,avoid j,e.injective.ne ij,rfl⟩)
  · intro i j k ij ik jk
    have size : ({x,e i,e j,e k} : Block).card = 4 := card_eq_four.mpr
      ⟨x,e i,e j,e k,avoid i,avoid j,avoid k,e.injective.ne ij,
        e.injective.ne ik,e.injective.ne jk,rfl⟩
    obtain ⟨b,hb,sub⟩ := h.2 _ size
    simp only [insert_subset_iff,singleton_subset_iff] at sub
    have mem : b ∈ univ.map f := hf.symm ▸
      (show b ∈ through B {x} from mem_filter.mpr ⟨hb,singleton_subset_iff.mpr sub.1⟩)
    obtain ⟨r,_,rfl⟩ := mem_map.mp mem
    exact ⟨r, by simpa only [matrixOf,mem_filter,mem_univ,true_and] using sub.2⟩

theorem eleven {B : Design} (h : IsCovering 17 9 4 B) (n : B.card ≤ 27) :
    ∃ S : Matrix, Link S ∧ 11 ≤ (singles S).card := by
  have many := many_min h n
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (minima B).card by omega)
  obtain ⟨e,he⟩ := indexSet (univ.erase x) (show (univ.erase x).card = 16 by simp)
  obtain ⟨f,hf⟩ := indexSet (through B {x}) (min_iff.mp hx)
  refine ⟨matrixOf e f,to_link h hx he hf,?_⟩
  have sub : (minima B).erase x ⊆ (singles (matrixOf e f)).map e := by
    intro y hy
    have hy' := mem_erase.mp hy
    have mem : y ∈ univ.map e := by rw [he]; exact mem_erase.mpr ⟨hy'.1,mem_univ _⟩
    obtain ⟨i,_,rfl⟩ := mem_map.mp mem
    refine mem_map.mpr ⟨i,single_iff.mpr ?_,rfl⟩
    intro j eq
    have zj := (mem_map' e).mpr (mem_univ j)
    rw [he] at zj
    apply e.injective
    apply unique_in_link h n hx hy'.2 hy'.1.symm (mem_erase.mp zj).1.symm
    rw [← support_image e hf, ← support_image e hf,eq]
  have le := card_le_card sub
  rw [card_map,card_erase_of_mem hx] at le
  omega

def Exclusion : Prop := ∀ S : Matrix, Link S → (singles S).card ≤ 10

theorem lower_of_exclusion (noLink : Exclusion) : LowerBound 17 9 4 28 := by
  intro B h
  by_contra bad
  obtain ⟨S,hs,m⟩ := eleven h (show B.card ≤ 27 by omega)
  have := noLink S hs
  omega

end C1794
