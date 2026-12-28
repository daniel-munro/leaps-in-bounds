import LeapsInBounds.Proofs.Geo.Structural.Inputs
import LeapsInBounds.Proofs.Geo.Expansion
import LeapsInBounds.Proofs.Geo.StarTest

/-! Return to the original catalogue types. The order on labels is supplied
    by the caller and used unchanged for the eight output row positions. -/
namespace C1584.Geo.Structural
open Matrix Packed Scan Finset StarTable
open LeapsInBounds.Proofs.CoveringDesignSeven (I)
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

def Separated (ts : Table) : Prop :=
  ∀ t ∈ ts, t.length = 8 ∧ ∀ i : Fin 8,
    (size13 (rowAt t i) = 6 ∨ size13 (rowAt t i) = 7) ∧
    ∀ j : Fin 8, i ≠ j → 7 < size13 (rowAt t i ||| rowAt t j)
instance (ts : Table) : Decidable (Separated ts) := by unfold Separated; infer_instance

/-- The row extension argument of Geo.Expansion, starting with the actual
    row inclusions instead of a recognizer. -/
theorem expandResult {ts : Table} {xs : CList} {b : Fin 13 → Nat}
    (shape : Separated ts) (sz : ∀ i, (actual b i).card = 7)
    (w : Witness ts xs) (alignedBits : ∀ j : Fin 13, ∃ x, xs[j.val]? = some x ∧ x.2 = b j) :
    CatalogTest.Expands ts b := by
  obtain ⟨t,ht,res⟩ := w
  obtain ⟨len,d⟩ := shape t ht
  have each (j : Fin 8) : ∃ i, points (rowAt t j) ⊆ actual b i := by
    have le : j.val < t.length := by omega
    have m : rowAt t j ∈ t := by
      simp only [rowAt,List.getElem?_eq_getElem le]
      exact List.getElem_mem ..
    obtain ⟨n,hn,hit⟩ := res _ m
    refine ⟨⟨n,List.mem_range.mp hn⟩,?_⟩
    intro q hq
    obtain ⟨x,hx,e⟩ := alignedBits q
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [← e]
    exact hit _ _ hx (mem_filter.mp hq).2
  choose f inc using each
  have sep (i j : Fin 8) (s : Finset (Fin 13)) (size : s.card = 7)
      (hi : points (rowAt t i) ⊆ s) (hj : points (rowAt t j) ⊆ s) : i = j := by
    by_contra ne
    have big := (d i).2 j ne
    rw [← size_points] at big
    have eq : points (rowAt t i ||| rowAt t j) = points (rowAt t i) ∪ points (rowAt t j) := by
      ext; simp [points,Nat.testBit_or]
    rw [eq] at big
    exact (not_le.mpr big) ((card_le_card (union_subset hi hj)).trans size.le)
  have inj : Function.Injective f := fun i j e => sep i j _ (sz (f i)) (inc i) (e.symm ▸ inc j)
  have unique : Function.Injective (rowAt t) :=
    fun i j e => sep i j _ (sz (f i)) (inc i) (e ▸ inc i)
  choose v hv hv' using fun j => extendRow (inc j) (sz _) (d j).1
  let g := v ∘ Function.invFun (rowAt t)
  have eq (j : Fin 8) : g (rowAt t j) = v j := congrArg v (Function.leftInverse_invFun unique j)
  refine ⟨t,ht,g,?_,?_⟩
  · intro r hr
    obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp hr
    let j : Fin 8 := ⟨n,by omega⟩
    have ej : rowAt t j = t[n] := by simp [rowAt,j,hn]
    rw [← ej,eq]
    exact hv j
  · intro i
    obtain ⟨j,rfl⟩ := Finite.surjective_of_injective inj i
    have hj : j.val < t.length := by omega
    have mem : rowAt t j ∈ t := by simp only [rowAt,List.getElem?_eq_getElem hj]; exact List.getElem_mem ..
    refine ⟨rowAt t j,mem,fun q hq => ?_⟩
    rw [eq]
    exact (mem_filter.mp (hv' j (show q ∈ actual b (f j) from
      mem_filter.mpr ⟨mem_univ _,hq⟩))).2

variable {x y : Label} {X : Design} {r : I → Block} {s : J → Block}
variable {k : Fin 6} {c : Fin 13 → Label}

def small (X : Design) (j : Label) := decide (degree X j = 7)

theorem splitMem (h : Side x y X r) {l : List Label}
    (mem : ∀ j ∈ l, j ∈ field x y) :
    ((l.filter (small X)).map (Packed.code r),
      (l.filter (fun i => !small X i)).map (Packed.code r)) ∈ pats (l.map (Packed.code r)) := by
  induction l with
  | nil => simp [pats]
  | cons i l ih =>
    have a := ih fun j hj => mem j (by simp [hj])
    cases e : small X i with
    | true =>
      have m := h.low (mem i (by simp)) (of_decide_eq_true e)
      simp only [List.map_cons,pats,m,beq_self_eq_true,ite_true,List.filter_cons,e,
        Bool.not_true,Bool.false_eq_true,ite_false]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,a,rfl⟩)
    | false =>
      simp only [List.map_cons,pats,List.filter_cons,e,Bool.not_false,Bool.false_eq_true,
        ite_false,ite_true]
      split
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,a,rfl⟩)
      · exact List.mem_map.mpr ⟨_,a,rfl⟩

theorem eligible (h : Side x y X r) {l : List Label}
    (p : (field x y).toList.Perm l) :
    ((l.filter (small X)).map (Packed.code r),
      (l.filter (fun i => !small X i)).map (Packed.code r)) ∈ roster (l.map (Packed.code r)) := by
  rw [roster,List.mem_eraseDups,List.mem_filter]
  refine ⟨splitMem h (fun _ m => mem_toList.mp (p.mem_iff.mpr m)),decide_eq_true ?_⟩
  simp only [List.length_map]
  rw [← (p.filter _).length_eq,← List.toFinset_card_of_nodup
    (List.Nodup.filter _ (nodup_toList _)),List.toFinset_filter,toList_toFinset]
  simpa [small] using h.budgetOK

theorem privateRows (h : Fill x y X r s) (al : Aligned k x y r c) :
    ∀ i, (actual (fun j => privateCode s (c j)) i).card = 7 := by
  intro i
  have w := (privateValid h.link h.diff h.im h.imB (word r s s) leftCol
    (fun _ => rfl) (fun _ => rfl)).2.1 i.val (List.mem_range.mpr i.isLt)
  rw [countList,← al.image,filter_image,card_image_of_injective _ al.inj] at w
  exact w

theorem catalogue {ts : Table} (shape : Separated ts) (ch : chart (representatives k) ts = true)
    (charge : weightOK (representatives k) = true)
    (d : Done (representatives k) ts (roster (representatives k))) : CatalogOf k ts := by
  intro x y X r c h al
  let z := (List.range 13).map (extend c)
  let l := z.filter (small X)
  let g := z.filter (fun i => !small X i)
  have p : (field x y).toList.Perm z := al.order.1
  have tags : z.map (Packed.code r) = representatives k := by
    rw [show z = _ from rfl,List.map_map]
    exact al.order.2
  have pl : (l ++ g).Perm z := List.filter_append_perm (small X) z
  have count : (X \ through X {y}).card = 8 := by
    rw [card_sdiff_of_subset (show through X {y} ⊆ X from filter_subset _ _),
      h.link.count,show (through X {y}).card = 7 from h.seven]
  obtain ⟨s,inj,im,ord⟩ := canonical count (l ++ g.reverse) (tag X r)
  have side : Fill x y X r s := ⟨h,inj,im⟩
  have lo (i : Label) (m : i ∈ l) : degree X i = 7 :=
    of_decide_eq_true (List.mem_filter.mp m).2
  have hi (i : Label) (m : i ∈ g) : degree X i ≠ 7 := by
    simpa [small] using (List.mem_filter.mp m).2
  let E := entry X r s
  have data : Input (l.map E).reverse (g.map E).reverse := by
    rw [← List.map_reverse,← List.map_reverse]
    exact makeInput side (p.trans pl.symm) lo hi ord
  have m : ((l.map E).map tr,(g.map E).map tr) ∈ roster (representatives k) := by
    rw [List.map_map,List.map_map,← tags]
    exact eligible h p
  have out := (fromInput ch charge d data m).1
  have perm : ((l.map E).reverse ++ (g.map E).reverse).Perm (z.map E) := by
    rw [← List.map_reverse,← List.map_reverse,← List.map_append]
    exact (((List.reverse_perm l).append (List.reverse_perm g)).trans pl).map E
  have t : (z.map E).map tr = representatives k := by rw [List.map_map]; exact tags
  refine ⟨s,im,expandResult shape (privateRows side al) (out _ perm t) ?_⟩
  intro j
  refine ⟨E (c j),?_,rfl⟩
  simp only [z,List.getElem?_map,List.getElem?_range j.isLt,Option.map_some,extend_val]
end C1584.Geo.Structural
