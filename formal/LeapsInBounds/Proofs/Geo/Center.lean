import LeapsInBounds.Proofs.Geo.Transfer
import LeapsInBounds.Proofs.Geo.Forced

/-! Reuse one local inequality at every center in its orbit. A row
permutation and a label permutation must preserve every incidence. -/
namespace C1584.Geo
open Finset Matrix
open LeapsInBounds.Proofs.CoveringDesignSeven (I)
set_option maxHeartbeats 2000000

def CenterRule (k : Fin 6) (z : Ctr) (P : Finset (Finset V) → Prop) :=
  ∀ x y X Y r c, Scan.Side x y X r → Scan.Side y x Y r → Aligned k x y r c →
    ∃ f : V → Label, Function.Injective f ∧ (∀ j, f j ≠ c z) ∧
      P (slice (missed (X ∪ Y)) (c z) f)

variable {k : Fin 6} {z : Ctr} {P : Finset (Finset V) → Prop}

theorem centerRule_of_match {a : StarTable.Rows} {n : Nat}
    (shared : ∀ p < n, ∀ i : I, StarTable.Matches a p z (traceCode k) i.val)
    (own : ∀ x y X r c, Scan.Side x y X r → Aligned k x y r c →
      ∃ s : J → Block, univ.image s = X \ through X {y} ∧
       ∃ p < n, ∀ i : J, StarTable.Matches a p z (fun j => privateCode s (c j)) i.val)
    (sound : ∀ p < n, ∀ q < n, ∀ U, StarTable.completeFor a p q U → P U) :
    CenterRule k z P := by
  intro x y X Y r c l h e
  obtain ⟨s,hs,p,hp,mp⟩ := own _ _ _ _ _ l e
  obtain ⟨t,ht,q,hq,mq⟩ := own _ _ _ _ _ h e.symm
  exact ⟨_,e.skip_inj z,e.skip_ne z,sound p hp q hq _ (completeOfCovers e
    (sideCover l e hs (shared p hp) mp)
    (sideCover h e.symm ht (shared q hq) mq))⟩

def CommonSym (k : Fin 6) (u : I → I) (v : Ctr → Ctr) : Prop :=
  univ.image u = univ ∧ univ.image v = univ ∧ ∀ i j,
    (traceCode k (v j)).testBit (u i).val = (traceCode k j).testBit i.val

instance (k : Fin 6) (u : I → I) (v : Ctr → Ctr) : Decidable (CommonSym k u v) := by
  unfold CommonSym
  infer_instance

private theorem bij {α : Type} [DecidableEq α] [Fintype α] {f : α → α}
    (h : univ.image f = univ) : Function.Bijective f := by
  apply (Fintype.bijective_iff_surjective_and_card f).mpr
  refine ⟨fun a => ?_,rfl⟩
  obtain ⟨b,_,hb⟩ := mem_image.mp (show a ∈ univ.image f by rw [h]; exact mem_univ _)
  exact ⟨b,hb⟩

theorem CenterRule.transport {u : I → I} {v : Ctr → Ctr}
    (s : CommonSym k u v) (h : CenterRule k z P) : CenterRule k (v z) P := by
  intro x y X Y r c l t e
  have side {a b A} (m : Scan.Side a b A r) : Scan.Side a b A (r ∘ u) :=
    ⟨m.link,m.diff,m.inj.comp (bij s.1).1,by rw [← image_image,s.1,m.im]⟩
  apply h _ _ _ _ _ (c ∘ v) (side l) (side t)
  have order (f : Ctr → Label) : (List.range 13).map (extend f) = (List.finRange 13).map f := by
    rw [← show (List.finRange 13).map Fin.val = List.range 13 by decide,List.map_map]
    simp [Function.comp_def]
  have cv : (List.finRange 13).Perm ((List.finRange 13).map v) := by
    rw [List.perm_ext_iff_of_nodup (List.nodup_finRange _) ((List.nodup_finRange _).map (bij s.2.1).1)]
    intro i
    obtain ⟨j,hj⟩ := (bij s.2.1).2 i
    exact ⟨fun _ => List.mem_map.mpr ⟨j,List.mem_finRange _,hj⟩,fun _ => List.mem_finRange _⟩
  constructor
  constructor
  · apply e.order.1.trans
    rw [order,order,← List.map_map]
    exact cv.map c
  · rw [← e.order.2]
    apply List.map_congr_left
    intro j hj
    let i : Ctr := ⟨j,List.mem_range.mp hj⟩
    have eq : Packed.column (r ∘ u) (c (v i)) = Packed.column r (c i) := by
      ext m
      rw [Packed.mem_column,Packed.mem_column,Function.comp_apply,← e.bit,← e.bit,s.2.2]
    simp only [extend,dite_eq_left (List.mem_range.mp hj),Function.comp_apply]
    exact congrArg Packed.encode eq

def firstCap (z : Ctr) : Nat := if z < 11 then 3 else if z = 11 then 2 else 1
abbrev AtOne (z : Ctr) := CenterRule 0 z (fun U => LocalDemand.rejects U (firstCap z))

def atIdx {n : Nat} (l : List (Fin n)) (i : Fin n) := l[i.val]?.getD i

theorem first_of_seven (a : AtOne 0) (b : AtOne 2) (c : AtOne 4)
    (d : AtOne 6) (e : AtOne 10) (f : AtOne 11) (g : AtOne 12) : First := by
  let u : I → I := atIdx [0,2,1,3,4,6,5]
  let v : Ctr → Ctr := atIdx [1,0,3,2,7,8,9,4,5,6,10,11,12]
  let t : Ctr → Ctr := atIdx [0,1,2,3,5,4,6,7,8,9,10,11,12]
  have s : CommonSym 0 u v := by decide +kernel
  have r : CommonSym 0 id t := by decide +kernel
  have pass (z : Ctr) : AtOne z := by
    have split : ∀ j : Ctr, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by decide
    rcases split z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact a
    · exact CenterRule.transport s a
    · exact b
    · exact CenterRule.transport s b
    · exact c
    · exact CenterRule.transport r c
    · exact d
    · exact CenterRule.transport s c
    · exact CenterRule.transport s (CenterRule.transport r c)
    · exact CenterRule.transport s d
    · exact e
    · exact f
    · exact g
  intro x y X Y r p
  obtain ⟨m,hm⟩ := relabel p
  refine ⟨m,firstCap,hm.inj,?_,fun z => ?_⟩
  · have all : (List.finRange 13).toFinset = (univ : Finset Ctr) := by ext; simp
    rw [← all,List.sum_toFinset _ (List.nodup_finRange 13)]
    decide +kernel
  · obtain ⟨w,iw,aw,reject⟩ := pass z _ _ _ _ _ _
      ⟨p.left,p.diff,p.inj,p.image.trans p.first.symm⟩
      ⟨p.right,p.diff.symm,p.inj,p.image.trans p.second.symm⟩ hm
    exact ⟨w,iw,aw,_,Subset.rfl,reject⟩

end C1584.Geo
