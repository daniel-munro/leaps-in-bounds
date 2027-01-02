module
public import LeapsInBounds.Proofs.TripleSix.Pins
public import LeapsInBounds.Proofs.TripleSix.Pigeon
public import LeapsInBounds.Proofs.TripleSix.Budget
public import LeapsInBounds.Proofs.TripleSix.MapsVerified
public import LeapsInBounds.Proofs.TripleSix.TagsVerified
public import LeapsInBounds.Proofs.TripleSix.TallyVerified
public import LeapsInBounds.Proofs.TripleSix.Exhaust


@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000


open LeapsInBounds.CoveringDesign

theorem pin_contradiction (absent : ∀ i < 107, RuledOut i)
    {B : Family} (h : IsCovering 13 6 3 B) (card : B.card = 20) : False := by
  have few := high_card h card
  obtain ⟨x,hx⟩ := exists_nine few
  obtain ⟨i,hi,⟨A⟩⟩ := listed Catalogue.all h hx
  obtain ⟨g,⟨tr,proof⟩,pins⟩ :=
    absent i hi (lowMask A) (record_small _ 12) (many_low A few)
  have ok : Compatible i g (extra A) (beginAt i) := by
    intro j hj
    obtain ⟨act,low⟩ := pins j hj
    rw [enabled,Bool.and_eq_true,decide_eq_true_eq] at hj
    have bound : j < 12 := hj.1
    let u : Fin 12 := ⟨j,bound⟩
    obtain ⟨r,hv⟩ := get_option Catalogue.all validTags validMaps validTallies h hi
      A u act ((is_low A u).mp low)
    exact ⟨r,hv,hv.1⟩
  rw [eval_eq] at proof
  exact replay_sound ok (extra_card A card hx) (needed h A) tr proof

theorem lower_by_cases (absent : ∀ i < 107, RuledOut i) : LowerBound 13 6 3 21 := by
  intro B h
  have prev := CoveringDesignMoments.lower_13_6_3 B h
  have no : B.card ≠ 20 := fun e => pin_contradiction absent h e
  omega
