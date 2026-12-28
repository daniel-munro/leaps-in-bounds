import LeapsInBounds.Proofs.Geo.Bridge
import LeapsInBounds.Proofs.Geo.ClassThree
import Mathlib.Data.Fintype.Powerset
namespace C1584.Geo
open Finset LeapsInBounds.CoveringDesign
open StarTable.ClassThree
open LeapsInBounds.Proofs.CoveringDesignSeven (I)
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
abbrev V := Fin 12
abbrev Ctr := Fin 13

def slice (A : Family) (z : Label) (f : V → Label) : Finset (Finset V) :=
  univ.filter fun t => t.card = 3 ∧ insert z (t.image f) ∈ A

theorem compareVertex (A : Family) (z : Label) (f : V → Label)
    (inj : Function.Injective f) (away : ∀ i, f i ≠ z) (i : V) :
    LocalDemand.cost (slice A z f) i ≤ ((third A z (f i)).card + 5) / 6 := by
  let U := slice A z f
  let N := LocalDemand.hood U i
  have sub : N.image f ⊆ insert (f i) (third A z (f i)) := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    by_cases h : k = i
    · simp [h]
    apply mem_insert_of_mem
    obtain ⟨t,ht,hkt⟩ := mem_biUnion.mp hk
    obtain ⟨hU,hit⟩ := mem_filter.mp ht
    rw [third, ite_eq_right (away i).symm]
    exact mem_filter.mpr ⟨mem_univ _,away k,inj.ne h,_,(mem_filter.mp hU).2.2,
      mem_insert_self _ _,mem_insert_of_mem (mem_image_of_mem f hit),
      mem_insert_of_mem (mem_image_of_mem f hkt)⟩
  have size : N.card ≤ (third A z (f i)).card + 1 := by
    rw [← card_image_of_injective N inj]
    exact (card_le_card sub).trans (card_insert_le _ _)
  change (if N.card = 0 then 0 else if N.card ≤ 7 then 1 else 2) ≤ _
  split
  · exact Nat.zero_le _
  next h =>
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨t,ht,_⟩ := mem_biUnion.mp hv
    have cnt : t.card = 3 := (mem_filter.mp (mem_filter.mp ht).1).2.1
    have sub' : t ⊆ N := fun _ hm => mem_biUnion.mpr ⟨_,ht,hm⟩
    have := card_le_card sub'
    split <;> omega

theorem injectSum {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    {f : α → β} (inj : Function.Injective f) (u : α → Nat) (v : β → Nat)
    (h : ∀ i, u i ≤ v (f i)) : ∑ i, u i ≤ ∑ j, v j := by
  calc
    _ ≤ ∑ i, v (f i) := sum_le_sum fun i _ => h i
    _ = ∑ j ∈ univ.image f, v j := (sum_image inj.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

theorem pullback (A : Family) (z : Label) (f : V → Label)
    (inj : Function.Injective f) (away : ∀ i, f i ≠ z) :
    LocalDemand.demand (slice A z f) ≤ ∑ j, ((third A z j).card + 5) / 6 :=
  injectSum inj _ (fun j => ((third A z j).card + 5) / 6) (compareVertex A z f inj away)

/-- The outstanding representation goal. Each center may use a different
    injection of its twelve other labels. Only inclusion of missed triples
    is required, which permits enlarging either star. -/
def Fits (A : Family) : Prop :=
  ∃ c : Ctr → Label, Function.Injective c ∧
    ∀ z, ∃ f : V → Label, Function.Injective f ∧ (∀ j, f j ≠ c z) ∧
    ∃ p < width z, ∃ q < width z,
      StarTable.completeFor (data z) p q (slice A (c z) f)

theorem demand49 {A : Family} (fit : Fits A) : 49 ≤ ∑ j, demand A j := by
  obtain ⟨c,hc,cover⟩ := fit
  rw [← target]
  refine injectSum hc _ _ ?_
  intro z
  obtain ⟨f,inj,away,p,hp,q,hq,H⟩ := cover z
  have h := (StarTable.sound (checked z) hp hq H).trans_le (pullback A (c z) f inj away)
  unfold demand
  omega

def FitsThree : Prop := ∀ x y X Y (r : I → Block), PairCase 2 x y X Y r →
    Fits (missed (X ∪ Y))

def Other (k : Fin 6) : Prop := ∀ x y X Y (r : I → Block), PairCase k x y X Y r →
    49 ≤ ∑ j, demand (missed (X ∪ Y)) j

end C1584.Geo
