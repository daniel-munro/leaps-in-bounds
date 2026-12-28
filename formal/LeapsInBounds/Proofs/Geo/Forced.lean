import LeapsInBounds.Proofs.Geo.Application

/-! Keep the six actual residual rows when the first class needs
    a forced seven-set. A scalar demand bound alone can lose this case. -/
namespace C1584.Geo
open Finset LeapsInBounds.CoveringDesign Packed
open LeapsInBounds.Proofs.CoveringDesignSeven (I)
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

/-- The pulled-back trace can be padded to seven vertices. Hence even
    rejection of a subfamily of the missed triples suffices. -/
theorem localBound {A : Family} {R : Rows} (sz : ∀ i, (R i).card = 8)
    (cov : covers R A) {z : Label} {f : V → Label}
    (inj : Function.Injective f) (away : ∀ j, f j ≠ z)
    {U : Finset (Finset V)} (sub : U ⊆ slice A z f)
    {h : ℕ} (bad : LocalDemand.rejects U h) : h < (atPoint R z).card := by
  let T := fun i => univ.filter fun v => f v ∈ (R i).erase z
  have pad (i : Fin 6) : ∃ S : Finset V, S.card = 7 ∧ (i ∈ atPoint R z → T i ⊆ S) := by
    have hi : 7 ≤ (univ : Finset V).card := by decide
    by_cases hi' : i ∈ atPoint R z
    · have a : (T i).image f ⊆ (R i).erase z := by
        intro u hu
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
        exact (mem_filter.mp hv).2
      have b := card_le_card a
      rw [card_image_of_injective _ inj,card_erase_of_mem (mem_filter.mp hi').2,sz] at b
      obtain ⟨S,hS,_,e⟩ := exists_subsuperset_card_eq (subset_univ (T i)) b hi
      exact ⟨S,e,fun _ => hS⟩
    obtain ⟨S,_,e⟩ := exists_subset_card_eq hi
    exact ⟨S,e,fun h' => False.elim (hi' h')⟩
  choose S hS hT using pad
  refine LocalDemand.exceeds (R := S) ?_ (fun i _ => hS i) bad
  intro t ht
  obtain ⟨i,hi⟩ := cov _ (mem_filter.mp (sub ht)).2.2
  have m : i ∈ atPoint R z := mem_filter.mpr ⟨mem_univ _,hi (mem_insert_self _ _)⟩
  refine ⟨i,m,fun v hv => hT i m (mem_filter.mpr ⟨mem_univ _,mem_erase.mpr ⟨away v,?_⟩⟩)⟩
  exact hi (mem_insert_of_mem (mem_image_of_mem f hv))

def FitsForced (A : Family) : Prop :=
  ∃ (c : Ctr → Label) (lim : Ctr → ℕ), Function.Injective c ∧
    (∑ z, (lim z + 1)) = 49 ∧
    ∀ z, ∃ f : V → Label, Function.Injective f ∧ (∀ j, f j ≠ c z) ∧
    ∃ U ⊆ slice A (c z) f, LocalDemand.rejects U (lim z)

theorem forcedImpossible {A : Family} {R : Rows} (sz : ∀ i, (R i).card = 8)
    (cov : covers R A) (fit : FitsForced A) : False := by
  obtain ⟨c,l,hc,sum,fit⟩ := fit
  have bad : 49 ≤ ∑ j, (atPoint R j).card := by
    rw [← sum]
    refine injectSum hc _ _ ?_
    intro z
    obtain ⟨f,hf,away,U,sub,rej⟩ := fit z
    exact localBound sz cov hf away sub rej
  have eq : (∑ j, (atPoint R j).card) = 48 := by
    change (∑ j, (LocalDemand.through univ R j).card) = _
    rw [LocalDemand.total _ R 8 (fun i _ => sz i)]
    decide
  omega

def First : Prop := ∀ x y X Y (r : I → Block), PairCase 0 x y X Y r →
    FitsForced (missed (X ∪ Y))

/-- A variant of lower30_if whose first case permits both strict
    demand and the equality test. The five premises remain open. -/
theorem lower30_forced_if (one : First) (two : Other 1) (three : FitsThree)
    (four : Other 3) (six : Other 5) : LowerBound 15 8 4 30 := by
  intro B h
  by_contra! small
  have size : B.card = 29 := by have := lower29 B h; omega
  obtain ⟨x,y,xy,dx,dy,m⟩ := mustPivot h size
  let X := through B {x}
  let Y := through B {y}
  have a : through X {y} = X ∩ Y := (shared B x y).trans (common B x y).symm
  have b : through Y {x} = X ∩ Y := by
    rw [inter_comm]
    exact (shared B y x).trans (common B y x).symm
  have c : (X ∩ Y).card = 7 := by rw [common]; exact m
  obtain ⟨k,r,inj,im,table⟩ := markedClass (linkOf h dx) xy (by rw [degree,a,c])
  have count : (X ∪ Y).card = 23 := by
    have v := card_union_add_card_inter X Y
    change X.card = 15 at dx
    change Y.card = 15 at dy
    omega
  have p : PairCase k x y X Y r := ⟨xy,linkOf h dx,linkOf h dy,a,b,inj,im.trans a,table⟩
  let P := X ∪ Y
  have sub : P ⊆ B := union_subset (filter_subset _ _) (filter_subset _ _)
  have cardSix : (B \ P).card = 6 := by rw [card_sdiff_of_subset sub, size, count]
  let e := (equivFinOfCardEq cardSix).symm
  let R : Rows := fun i => (e i).val
  have sz : ∀ u, (R u).card = 8 := fun u => h.1 _ (mem_sdiff.mp (e u).property).1
  have cov : covers R (missed P) := by
    intro q hq
    obtain ⟨in4,miss⟩ := mem_filter.mp hq
    obtain ⟨b,hb,s⟩ := h.2 q (mem_powersetCard.mp in4).2
    have remain : b ∈ B \ P := mem_sdiff.mpr ⟨hb,fun hp => miss ⟨b,hp,s⟩⟩
    obtain ⟨u,hu⟩ := e.surjective ⟨b,remain⟩
    exact ⟨u,by unfold R; rw [hu]; exact s⟩

  by_cases hk : k = 0
  · subst k
    exact forcedImpossible sz cov (one _ _ _ _ _ p)
  apply obstruction (missed P) _ R sz cov
  have split : ∀ n : Fin 6, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by decide
  rcases split k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (hk rfl)
  · exact two _ _ _ _ _ p
  · exact demand49 (three _ _ _ _ _ p)
  · exact four _ _ _ _ _ p
  · exact False.elim (Scan.impossible p)
  · exact six _ _ _ _ _ p

end C1584.Geo
