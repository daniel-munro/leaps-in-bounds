import LeapsInBounds.Proofs.C1584.Bridge
import Mathlib.Data.Fin.SuccPred

/-! A single labelling of both marked links. Lift a permutation of their
common columns to a permutation of labels before deleting a center. -/
namespace C1584.Geo
open Finset Packed
open LeapsInBounds.Proofs.CoveringDesignSeven (I)

def traceCode (k : Fin 6) (j : Fin 13) : Nat := (representatives k)[j.val]?.getD 0
def extend (c : Fin 13 → Label) (i : Nat) : Label := if h : i < 13 then c ⟨i,h⟩ else 0

@[simp] theorem extend_val (c : Fin 13 → Label) (i : Fin 13) : extend c i.val = c i :=
  dite_eq_left i.isLt

structure Aligned (k : Fin 6) (x y : Label) (r : I → Block) (c : Fin 13 → Label) : Prop where
  order : (field x y).toList.Perm ((List.range 13).map (extend c)) ∧
    (List.range 13).map (fun i => code r (extend c i)) = representatives k

variable {k : Fin 6} {x y : Label} {X Y : Design} {r : I → Block} {c : Fin 13 → Label}

/-- Equal columns can occur more than once. A list permutation preserves
every occurrence, with no uniqueness assumption on the common traces. -/
theorem relabel (p : PairCase k x y X Y r) : ∃ c, Aligned k x y r c := by
  have eq := congrArg (Multiset.map encode) p.table
  rw [Multiset.map_map,Multiset.map_coe,Matrix.commonCode] at eq
  have h : ∃ L, representatives k = List.map (code r) L ∧ L.Perm (field x y).toList := by
    change Relation.Comp (fun a b => a = List.map (code r) b) List.Perm _ _
    rw [List.eq_map_comp_perm]
    apply Multiset.coe_eq_coe.mp
    rw [← Multiset.map_coe, coe_toList]
    exact eq.symm
  obtain ⟨L,matchL,perm⟩ := h
  have len : L.length = 13 := by rw [perm.length_eq,length_toList,fieldCard p.diff]
  let f := fun i : Fin 13 => L[i.val]'(len.symm ▸ i.isLt)
  have a : (List.range 13).map (extend f) = L := by
    apply List.ext_getElem
    · simp [len]
    intro i _ hi
    simp [extend,f,show i < 13 by omega]
  refine ⟨f,⟨?_,?_⟩⟩
  · rw [a]; exact perm.symm
  · rw [matchL,← a,List.map_map]; rfl

theorem Aligned.inj (h : Aligned k x y r c) : Function.Injective c := by
  have d := (List.nodup_map_iff_inj_on List.nodup_range).mp
    (h.order.1.nodup (nodup_toList _))
  intro i j hij
  exact Fin.ext (d i.val (List.mem_range.mpr i.isLt) j.val (List.mem_range.mpr j.isLt)
    (by simpa using hij))

theorem Aligned.image (h : Aligned k x y r c) : univ.image c = field x y := by
  ext u
  rw [← mem_toList (s := field x y), h.order.1.mem_iff]
  simp only [List.mem_map,List.mem_range,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨i.val,i.isLt,extend_val c i⟩
  · rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,hi⟩,(extend_val c ⟨i,hi⟩).symm⟩

theorem Aligned.code (h : Aligned k x y r c) (j : Fin 13) :
    Packed.code r (c j) = traceCode k j := by
  rw [traceCode, ← h.order.2,List.getElem?_map,
    List.getElem?_eq_getElem (show j.val < (List.range 13).length by simp)]
  simp

theorem Aligned.bit (h : Aligned k x y r c) (j : Fin 13) (i : I) :
    (traceCode k j).testBit i.val = true ↔ c j ∈ r i := by rw [← h.code, codeBit]

theorem Aligned.skip_inj (h : Aligned k x y r c) (z : Fin 13) :
    Function.Injective (c ∘ z.succAbove) := h.inj.comp Fin.succAbove_right_injective

theorem Aligned.skip_ne (h : Aligned k x y r c) (z : Fin 13) (j : Fin 12) :
    c (z.succAbove j) ≠ c z := h.inj.ne (z.succAbove_ne j)

end C1584.Geo
