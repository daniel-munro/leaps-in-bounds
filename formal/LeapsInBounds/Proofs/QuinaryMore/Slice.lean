module
public import LeapsInBounds.Proofs.QuinaryMore.Choice
public import LeapsInBounds.Proofs.QuinarySeven.Packing
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
open Finset
open LeapsInBounds.Proofs.QuinarySeven (Quad score fromQuad toQuad score_sum decode_encode)
set_option maxRecDepth 100000
set_option maxHeartbeats 3500000

/-!
Pass from seven coordinates to a mixed-radius cover on four coordinates.
An agreement on the fixed coordinates is worth one extra unit.
-/
abbrev Start := Fin 3 → Sym
abbrev Head3 := Row → Start

def selected (H : Head3) (s : Start) := univ.filter (fun r => ∃ i, H r i = s i)
def agreements (H : Head3) (s : Start) (r : Row) :=
  ∑ i, if H r i = s i then 1 else 0

structure Slice (H : Head3) (s : Start) : Prop where
  apart : ∀ r i j, H r i = s i → H r j = s j → i = j
  limited : ∀ i, (univ.filter (fun r => H r i = s i)).card ≤ 4
  total : (selected H s).card ≤ 7

def Covers7 (w : Array7) : Prop :=
  ∀ x : Pos → Sym, ∃ r, 3 ≤ ∑ i, if w r i = x i then 1 else 0

def Sliced (H : Head3) (w : Row → ℕ) : Prop :=
  ∀ (s : Start) (x : ℕ), ∃ r, 3 ≤ score x (w r) + agreements H s r

theorem slice_exists (w : Array7) : ∃ (idx : Fin 3 → Pos) (s : Start),
    Function.Injective idx ∧ Slice (fun r i => w r (idx i)) s := by
  obtain ⟨i,j,k,a,b,c,ij,ik,jk,d1,d2,d3,ma,mb,mc,sum⟩ := pick_three w
  let idx : Fin 3 → Pos := ![i,j,k]
  let s : Start := ![a,b,c]
  let H : Head3 := fun r z => w r (idx z)
  refine ⟨idx,s,?_,?_,?_,?_⟩
  · intro u v eq
    fin_cases u <;> fin_cases v <;> simp [idx] at eq ⊢ <;> grind
  · intro r u v hu hv
    have e1 : w r i = a → w r j = b → False :=
      fun p q => disjoint_left.mp d1 (cell_mem.mpr p) (cell_mem.mpr q)
    have e2 : w r i = a → w r k = c → False :=
      fun p q => disjoint_left.mp d2 (cell_mem.mpr p) (cell_mem.mpr q)
    have e3 : w r j = b → w r k = c → False :=
      fun p q => disjoint_left.mp d3 (cell_mem.mpr p) (cell_mem.mpr q)
    fin_cases u <;> fin_cases v <;> simp [idx,s] at hu hv ⊢ <;> grind
  · intro u
    fin_cases u
    · exact ma
    · exact mb
    · exact mc
  · have sub : selected H s ⊆ (cell w i a ∪ cell w j b) ∪ cell w k c := by
      intro r hr
      obtain ⟨l,hl⟩ := (mem_filter.mp hr).2
      fin_cases l <;> simp [H,idx,s] at hl ⊢ <;> grind
    have c1 := card_union_le (cell w i a) (cell w j b)
    have c2 := card_union_le (cell w i a ∪ cell w j b) (cell w k c)
    exact (card_le_card sub).trans (by omega)

theorem restrict_four {w : Array7} (h : Covers7 w) :
    ∃ (H : Head3) (s : Start) (v : Row → ℕ), Slice H s ∧ Sliced H v := by
  obtain ⟨idx,a,hinj,hs⟩ := slice_exists w
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair (Fin.castAdd 4) idx
    (Fin.castAdd_injective 3 4) hinj
  let v : Row → Quad := fun r j => w r (e (Fin.natAdd 3 j))
  refine ⟨_,_,fun r => fromQuad (v r),hs,?_⟩
  intro s x
  let y : Fin (3+4) → Sym := Fin.addCases (motive := fun _ => Sym) s (toQuad x)
  obtain ⟨r,hr⟩ := h (y ∘ e.symm)
  have t := Equiv.sum_comp e (fun j => if w r j = (y ∘ e.symm) j then 1 else 0)
  rw [← t, Fin.sum_univ_add (a := 3) (b := 4)] at hr
  simp only [Function.comp_apply,Equiv.symm_apply_apply,y,Fin.addCases_left,
    Fin.addCases_right] at hr
  refine ⟨r,?_⟩
  rw [score_sum,decode_encode,agreements,add_comm]
  simpa only [he,v,eq_comm] using hr

variable {H : Head3} {s : Start} {v : Row → ℕ}

def grant (D : Finset Row) (r : Row) := if r ∈ D then 1 else 0

theorem allowance (hs : Slice H s) {D : Finset Row} (hd : selected H s ⊆ D) (r : Row) :
    agreements H s r ≤ grant D r := by
  rw [agreements,sum_boole,Nat.cast_id]
  by_cases hr : r ∈ D
  · simp only [grant,hr,↓reduceIte,card_le_one]
    exact fun i hi j hj => hs.apart r i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  · have emp : (univ.filter fun i => H r i = s i) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro i _ e
      exact hr (hd (mem_filter.mpr ⟨mem_univ _,i,e⟩))
    rw [emp,card_empty]
    exact Nat.zero_le _

def Mixed (D : Finset Row) (v : Row → Quad) : Prop :=
  ∀ x : Quad, ∃ r, 3 ≤ (∑ i, if v r i = x i then 1 else 0) + grant D r

theorem mixed_exists {w : Array7} (h : Covers7 w) :
    ∃ D : Finset Row, ∃ v, D.card = 7 ∧ Mixed D v := by
  obtain ⟨G,b,z,hb,hz⟩ := restrict_four h
  obtain ⟨D,sub,_,hd⟩ := exists_subsuperset_card_eq (subset_univ _) hb.total
    (show 7 ≤ (univ : Finset Row).card by simp [Row])
  refine ⟨D,toQuad ∘ z,hd,?_⟩
  intro x
  obtain ⟨r,hr⟩ := hz b (fromQuad x)
  rw [score_sum,decode_encode] at hr
  refine ⟨r,hr.trans (Nat.add_le_add ?_ (allowance hb sub r))⟩
  simp only [Function.comp_apply,eq_comm,le_refl]

open LeapsInBounds.CoveringCode

theorem rows_of_cover (C : Finset (Pos → Sym)) (cov : IsCovering 4 C) (b : C.card ≤ 13) :
    ∃ w, Covers7 w := by
  classical
  obtain ⟨c₀,_,_⟩ := cov (fun _ => 0)
  let w : Array7 := fun i => C.toList.getD i.val c₀
  have rep : ∀ c ∈ C, ∃ i, w i = c := by
    intro c hc
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (mem_toList.mpr hc)
    have lt : j < 13 := by rw [length_toList] at hj;omega
    exact ⟨⟨j,lt⟩,by simp only [w,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,
        Option.getD_some,he]⟩
  refine ⟨w,?_⟩
  intro x
  obtain ⟨c,hc,hd⟩ := cov x
  obtain ⟨r,rfl⟩ := rep c hc
  refine ⟨r,?_⟩
  have a := card_filter_add_card_filter_not (s := univ) (fun i => w r i = x i)
  rw [sum_boole,Nat.cast_id]
  unfold hammingDist at hd
  rw [card_univ,Fintype.card_fin] at a
  have hh : (univ.filter fun i => ¬w r i = x i).card ≤ 4 := by
    simpa only [ne_eq,eq_comm] using hd
  omega

end LeapsInBounds.Proofs.QuinaryMore
