module
public import LeapsInBounds.Proofs.C1584.Weights
public import LeapsInBounds.Proofs.C1584.Moves

/-! Completeness of the list of orders. Each row action is a permutation
and each route preserves the whole multiset, including repeated columns. -/
@[expose] public section
namespace C1584.Scan
open Finset Matrix Packed
open LeapsInBounds.Proofs.CoveringDesignSeven (I decode)
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

theorem select {C : List (List Tag)} {R : List (ℕ × ℕ)} (pass : routeCheck C R = true)
    {t} (ht : t ∈ C) : ∃ p ∈ plans, ∃ e : I ≃ I, (t.map (act e)).Perm p := by
  induction C generalizing R with
  | nil => simp at ht
  | cons c cs ih =>
    cases R with
    | nil => simp [routeCheck] at pass
    | cons mn rs =>
      obtain ⟨m,n⟩ := mn
      rw [routeCheck] at pass
      cases hp : plans[m]? with
      | none => simp only [hp] at pass; contradiction
      | some p =>
        cases he : actions[n]? with
        | none => simp only [hp,he] at pass; contradiction
        | some f =>
          simp only [hp,he,Bool.and_eq_true,decide_eq_true_eq] at pass
          rcases List.mem_cons.mp ht with rfl|mem
          · have onto : Function.Surjective f := by
              intro i
              obtain ⟨s,_,hs⟩ := mem_image.mp
                (show i ∈ univ.image f by rw [pass.1.1]; exact mem_univ _)
              exact ⟨s,hs⟩
            let e := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨onto,rfl⟩)
            exact ⟨p,List.mem_of_getElem? hp,e,pass.1.2⟩
          · exact ih pass.2 mem

theorem toSplits {A : List ℕ} {V : Block} (g : Label → Tag)
    (eq : V.val.map (fun i => (g i).1) = ↑A)
    (elig : ∀ i ∈ V, (g i).2 = true → wt (g i).1 = 3) :
    ∃ t ∈ splits A, V.val.map g = ↑t := by
  induction A generalizing V with
  | nil =>
    have len := congrArg Multiset.card eq
    simp at len
    subst V
    exact ⟨[],by simp [splits],by simp⟩
  | cons z A ih =>
    have hz : z ∈ V.val.map (fun i => (g i).1) := by rw [eq]; simp
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hz
    have ca : (V.erase i).val.map (fun j => (g j).1) = ↑A := by
      rw [erase_val,Multiset.map_erase_of_mem _ _ hi,eq,Multiset.coe_erase,List.erase_cons_head]
    obtain ⟨t,ht,hg⟩ := ih ca (fun j hj => elig j (mem_of_mem_erase hj))
    refine ⟨g i::t,?_,?_⟩
    · rw [splits]
      cases b : (g i).2 with
      | false =>
        have mem : g i::t ∈ (splits A).map (((g i).1,false) :: ·) :=
          List.mem_map.mpr ⟨t,ht,by simp [← b]⟩
        split
        · exact List.mem_append_left _ mem
        · exact mem
      | true =>
        simp only [elig i hi b,beq_self_eq_true,ite_true]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨t,ht,by simp [← b]⟩)
    · have e : V.val = i ::ₘ (V.erase i).val := by rw [erase_val,Multiset.cons_erase hi]
      rw [e,Multiset.map_cons,hg,Multiset.cons_coe]

theorem normalized {x y X r} (h : Side x y X r)
    (tab : (field x y).val.map (column r) = ↑(cols 4)) :
    ∃ r' p, Side x y X r' ∧ p ∈ plans ∧ (field x y).val.map (tag X r') = ↑p := by
  have eq := congrArg (Multiset.map encode) tab
  rw [Multiset.map_map,Multiset.map_coe,Matrix.commonCode] at eq
  obtain ⟨t,ht,et⟩ := toSplits (tag X r) (V := field x y) eq
    (fun _ hi b => h.low hi (of_decide_eq_true b))
  have mem : t ∈ candidates := by
    refine List.mem_filter.mpr ⟨ht,decide_eq_true ?_⟩
    have perm : ((field x y).toList.map (tag X r)).Perm t := Multiset.coe_eq_coe.mp
      (by rw [← Multiset.map_coe,coe_toList,et])
    rw [← (perm.filter _).length_eq,List.filter_map,List.length_map,
      ← List.toFinset_card_of_nodup (List.Nodup.filter _ (nodup_toList _)),
      List.toFinset_filter,toList_toFinset]
    simpa [Function.comp_def,tag] using h.budgetOK
  obtain ⟨p,hp,e,perm⟩ := select movesChecked mem
  refine ⟨r ∘ e.symm,p,⟨h.link,h.diff,h.inj.comp e.symm.injective,?_⟩,hp,?_⟩
  · rw [← image_image,image_univ_of_surjective e.symm.surjective,h.im]
  · have tr : act e ∘ tag X r = tag X (r ∘ e.symm) := by
      funext i
      simp only [Function.comp_apply,act,tag,Packed.code,
        encCol _ (mem_powerset.mpr (subset_univ _)),← mapColumn,map_eq_image]
      rfl
    have eq' := congrArg (Multiset.map (act e)) et
    rw [Multiset.map_map,tr,Multiset.map_coe,Multiset.coe_eq_coe.mpr perm] at eq'
    exact eq'

end C1584.Scan
