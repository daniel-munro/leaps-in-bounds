module
public import LeapsInBounds.Proofs.C1584.Weights

/-! Turn a prescribed order of tagged columns into a witness that survives
the search. Repeated tags are handled by erasing one label at a time. -/
@[expose] public section
namespace C1584.Scan
open Finset Matrix Packed
open LeapsInBounds.Proofs.CoveringDesignSeven (I)
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

theorem linearize {V : Block} {p : List Tag} (g : Label → Tag) (eq : V.val.map g = ↑p) :
    ∃ L : List Label, ↑L = V.val ∧ L.map g = p := by
  induction p generalizing V with
  | nil =>
    have len := congrArg Multiset.card eq
    simp at len
    subst V
    exact ⟨[],by simp,rfl⟩
  | cons z p ih =>
    have hz : z ∈ V.val.map g := by rw [eq]; simp
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hz
    have ca : (V.erase i).val.map g = ↑p := by
      rw [erase_val,Multiset.map_erase_of_mem g _ hi,eq,Multiset.coe_erase,List.erase_cons_head]
    obtain ⟨L,hl,hg⟩ := ih ca
    exact ⟨i::L,by rw [← Multiset.cons_coe,hl,erase_val,Multiset.cons_erase hi],
      by rw [List.map_cons,hg]⟩

theorem tally (xs : List Item) (ok : ∀ i ∈ xs, sizeOK i) :
    (xs.map fun i => wt i.1.1 + wt i.2).sum =
    7 * xs.length + ((xs.map Prod.fst).filter fun t => !t.2).length + supply xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have good := (ok i (by simp)).2.2
    have e := ih (fun j hj => ok j (List.mem_cons_of_mem i hj))
    unfold supply at *
    cases b : i.1.2 <;> simp only [List.map_cons,List.sum_cons,List.length_cons,
      List.filter_cons,extra,b,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,
      ite_false] at good e ⊢ <;> omega

theorem realize {x y X r p} (h : Side x y X r)
    (eq : (field x y).val.map (tag X r) = ↑(p : List Tag)) : blocked p = false := by
  obtain ⟨L,hl,hg⟩ := linearize (tag X r) eq
  have perm : (field x y).toList.Perm L :=
    Multiset.coe_eq_coe.mp (by rw [coe_toList,hl])
  have nd := perm.nodup (nodup_toList _)
  have mem {i : Label} : i ∈ L ↔ i ∈ field x y := perm.mem_iff.symm.trans mem_toList
  have count : (X \ through X {y}).card = 8 := by
    rw [card_sdiff_of_subset (show through X {y} ⊆ X from filter_subset _ _),
      h.link.count,show (through X {y}).card = 7 from h.seven]
  obtain ⟨s,inj,im,ord⟩ := canonical count L (tag X r)
  have a : Fill x y X r s := ⟨h,inj,im⟩
  let xs := L.map (entry X r s)
  have legal : Legal [] xs := by
    refine ⟨?_,?_,?_,?_,ord⟩
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact a.good (mem.mp hj)
    · intro n hn
      have w := (privateValid h.link h.diff h.im im (word r s s) leftCol
        (fun _ => rfl) (fun _ => rfl)).2.1 n hn
      rw [List.nil_append,← ((show ((field x y).toList.map (entry X r s)).Perm xs from
        perm.map _).filter _).length_eq]
      rw [List.filter_map,List.length_map] at w ⊢
      exact w
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp_of_mem (fun hi hj ne => a.pair (mem.mp hi) (mem.mp hj) ne) nd
    · rw [List.nil_append]
      intro i mi j mj k mk
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mj
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mk
      exact a.cover (mem.mp hi) (mem.mp hj) (mem.mp hk)
  have len : xs.length = 13 := by
    rw [show xs = L.map (entry X r s) from rfl,List.length_map,← perm.length_eq,
      length_toList,fieldCard h.diff]
  have total : (xs.map fun i => wt i.1.1 + wt i.2).sum = 98 := by
    have sum := h.degreeSum
    rw [← toList_toFinset (field x y), List.sum_toFinset _ (nodup_toList _),
        (perm.map (degree X)).sum_eq] at sum
    simpa only [xs,List.map_map,Function.comp_def,entry,tag,a.point] using sum
  rw [tally xs legal.ht,len] at total
  have e : xs.map Prod.fst = p := by rw [← hg]; exact List.map_map ..
  rw [← e]
  apply viable legal
  unfold budget
  omega

end C1584.Scan
