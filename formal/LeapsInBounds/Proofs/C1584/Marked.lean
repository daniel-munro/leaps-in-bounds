module

public import LeapsInBounds.Proofs.C1584.Structure
public import LeapsInBounds.Proofs.C1584.ResidualDemand
public import Mathlib.Data.Finset.Powerset

/-! Work with the original labels throughout. Keeping the marked point in
each row avoids having to choose two compatible relabellings. -/
@[expose] public section
namespace C1584
open Finset LeapsInBounds.CoveringDesign

structure Link (x : Label) (X : Design) : Prop where
  count : X.card = 15
  rows : ∀ b ∈ X, b.card = 8 ∧ x ∈ b
  cover : ∀ q : Block, q.card = 4 → x ∈ q → ∃ b ∈ X, q ⊆ b

theorem linkOf {B : Design} (h : IsCovering 15 8 4 B) {x : Label}
    (d : degree B x = 15) : Link x (through B {x}) := by
  refine ⟨d, ?_, ?_⟩
  · intro b hb
    obtain ⟨mem,sub⟩ := mem_filter.mp hb
    exact ⟨h.1 b mem,singleton_subset_iff.mp sub⟩
  · intro q hq xq
    obtain ⟨b,hb,sub⟩ := h.2 q hq
    exact ⟨b,mem_filter.mpr ⟨hb,singleton_subset_iff.mpr (sub xq)⟩,sub⟩

theorem shared (B : Design) (x y : Label) :
    through (through B {x}) {y} = through B {x,y} := by
  ext b
  simp [through, insert_subset_iff, and_assoc]

theorem common (B : Design) (x y : Label) :
    through B {x} ∩ through B {y} = through B {x,y} := by
  ext b
  simp only [through, mem_inter, mem_filter, insert_subset_iff, singleton_subset_iff]
  tauto

def missed (P : Design) : Design :=
  ((univ : Block).powersetCard 4).filter fun q => ¬ ∃ b ∈ P, q ⊆ b

/-- The remaining finite assertion for Section 3. Each side contains
the same seven shared rows. It suffices to beat 48 by a single unit. -/
def DemandGap : Prop :=
  ∀ (x y : Label) (X Y : Design), x ≠ y → Link x X → Link y Y →
    through X {y} = X ∩ Y → through Y {x} = X ∩ Y → (X ∩ Y).card = 7 →
    49 ≤ ∑ i : Label, demand (missed (X ∪ Y)) i

/-- The remaining finite assertion for Section 4. Two points of
degree seven within a minimum link must occur together three times. -/
def LinkTight : Prop :=
  ∀ (x : Label) (X : Design), Link x X →
    ∀ y z : Label, y ≠ x → z ≠ x → y ≠ z →
      degree X y = 7 → degree X z = 7 → mult X y z = 3

/-- The residual requirements above degree 15 can consume at most seven
incidences. This form also permits bounding many right links at once. -/
def excess (P : Design) (i : Label) : ℕ := degree P i + demand (missed P) i - 15

def ExcessGap : Prop :=
  ∀ (x y : Label) (X Y : Design), x ≠ y → Link x X → Link y Y →
    through X {y} = X ∩ Y → through Y {x} = X ∩ Y → (X ∩ Y).card = 7 →
    8 ≤ ∑ i : Label, excess (X ∪ Y) i

theorem toExcess (gap : DemandGap) : ExcessGap := by
  intro x y X Y xy lx ly a b c
  have lower := gap x y X Y xy lx ly a b c
  have card : (X ∪ Y).card = 23 := by
    have v := card_union_add_card_inter X Y
    rw [c,lx.count,ly.count] at v
    omega
  have sz : ∀ r ∈ X ∪ Y, r.card = 8 := by
    intro r hr
    rcases mem_union.mp hr with u|u
    · exact (lx.rows r u).1
    · exact (ly.rows r u).1
  have total : ∑ i, degree (X ∪ Y) i = 184 := by
    rw [countOn]
    simp only [inter_univ]
    rw [sum_congr rfl sz,sum_const,smul_eq_mul,card]
  have le : ∀ i ∈ (univ : Block), degree (X ∪ Y) i + demand (missed (X ∪ Y)) i ≤
      excess (X ∪ Y) i + 15 := by
    intro i _
    unfold excess
    omega
  have s := sum_le_sum le
  rw [sum_add_distrib,sum_add_distrib,total,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at s
  omega

theorem sixCompletion {B P : Design} (h : IsCovering 15 8 4 B)
    (size : B.card = 29) (sub : P ⊆ B) (count : P.card = 23) :
    (∑ i : Label, demand (missed P) i) ≤ 48 ∧ (∑ i : Label, excess P i) ≤ 7 := by
  have six : (B \ P).card = 6 := by rw [card_sdiff_of_subset sub, size, count]
  let e := (equivFinOfCardEq six).symm
  let R : Rows := fun i => (e i).val
  have sz : ∀ u, (R u).card = 8 := fun u => h.1 _ (mem_sdiff.mp (e u).property).1
  have cov : covers R (missed P) := by
    intro q hq
    obtain ⟨in4,miss⟩ := mem_filter.mp hq
    obtain ⟨b,hb,s⟩ := h.2 q (mem_powersetCard.mp in4).2
    have remain : b ∈ B \ P := mem_sdiff.mpr ⟨hb,fun hp => miss ⟨b,hp,s⟩⟩
    obtain ⟨u,hu⟩ := e.surjective ⟨b,remain⟩
    exact ⟨u,by unfold R; rw [hu]; exact s⟩

  refine ⟨residualBound sz cov, ?_⟩
  have step : ∀ i ∈ (univ : Block), excess P i ≤ degree B i - 15 := by
    intro i _
    have inj : Function.Injective R := fun _ _ eq => e.injective (Subtype.ext eq)
    have le : (atPoint R i).card ≤ (through B {i} \ through P {i}).card := by
      refine card_le_card_of_injOn R ?_ inj.injOn
      intro u hu
      have hi : i ∈ R u := (mem_filter.mp hu).2
      have mem : R u ∈ B \ P := (e u).property
      obtain ⟨hb,hp⟩ := mem_sdiff.mp mem
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hb,singleton_subset_iff.mpr hi⟩,
        fun bad => hp (mem_filter.mp bad).1⟩
    have sub' : through P {i} ⊆ through B {i} := by
      intro r hr
      exact mem_filter.mpr ⟨sub (mem_filter.mp hr).1,(mem_filter.mp hr).2⟩
    rw [card_sdiff_of_subset sub'] at le
    have sm : degree P i ≤ degree B i := card_le_card sub'
    have demandLe := pointBound sz cov i
    change (atPoint R i).card ≤ degree B i - degree P i at le
    unfold excess
    omega
  have s := sum_le_sum step
  have low : ∀ i ∈ (univ : Block), 15 ≤ degree B i := fun i _ => atLeast15 h i
  rw [sum_tsub_distrib univ low,totalDegree h,size,sum_const,smul_eq_mul,
      card_univ,Fintype.card_fin] at s
  exact s

theorem noPivotExcess (gap : ExcessGap) {B : Design} (h : IsCovering 15 8 4 B)
    (size : B.card = 29) : ¬ Pivot B := by
  rintro ⟨x,y,xy,dx,dy,m⟩
  let X := through B {x}
  let Y := through B {y}
  have a : through X {y} = X ∩ Y := (shared B x y).trans (common B x y).symm
  have b : through Y {x} = X ∩ Y := by
    rw [inter_comm]
    exact (shared B y x).trans (common B y x).symm
  have c : (X ∩ Y).card = 7 := by rw [common]; exact m
  have bound := gap x y X Y xy (linkOf h dx) (linkOf h dy) a b c
  have count : (X ∪ Y).card = 23 := by
    have v := card_union_add_card_inter X Y
    change X.card = 15 at dx
    change Y.card = 15 at dy
    omega
  have sub : X ∪ Y ⊆ B := union_subset (filter_subset _ _) (filter_subset _ _)
  have cap := (sixCompletion h size sub count).2
  omega

theorem noPivot (gap : DemandGap) {B : Design} (h : IsCovering 15 8 4 B)
    (size : B.card = 29) : ¬ Pivot B := noPivotExcess (toExcess gap) h size

end C1584
