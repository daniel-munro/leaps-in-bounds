module
public import LeapsInBounds.Proofs.FourTen.Choice
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 3500000

/-!
Pass from seven coordinates to a mixed-radius cover on four coordinates.
An agreement on the fixed coordinates is worth one extra unit. We
also retain the effect of every one-coordinate change of the fixed word.
-/
abbrev Start := Fin 3 → Sym
abbrev Head3 := Row → Start

def selected (H : Head3) (s : Start) := univ.filter (fun r => ∃ i, H r i = s i)
def agreements (H : Head3) (s : Start) (r : Row) :=
  ∑ i, if H r i = s i then 1 else 0

structure Slice (H : Head3) (s : Start) : Prop where
  apart : ∀ r i j, H r i = s i → H r j = s j → i = j
  limited : ∀ i, (univ.filter (fun r => H r i = s i)).card ≤ 3
  total : (selected H s).card ≤ 6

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

def exchange (s : Start) (i : Fin 3) := Equiv.swap (s i) (3 : Sym)
def alternative (s : Start) (i : Fin 3) (d : ℕ) : Start :=
  Function.update s i ((exchange s i).symm (Fin.ofNat 4 d))
def colorOf (H : Head3) (s : Start) (i : Fin 3) (r : Row) : ℕ :=
  (exchange s i (H r i)).val % 3

theorem changed (hs : Slice H s) {r : Row} {i : Fin 3} {d : ℕ}
    (hd : d < 3) (hr : H r i = s i) :
    agreements H (alternative s i d) r = 0 := by
  have e : (exchange s i) (s i) = 3 := Equiv.swap_apply_left _ _
  have diff : (3 : Sym) ≠ Fin.ofNat 4 d := by
    intro he
    have hh := congrArg Fin.val he
    simp [Fin.ofNat] at hh
    omega
  apply sum_eq_zero
  intro j _
  have ne : H r j ≠ alternative s i d j := by
    by_cases ij : j = i
    · subst j
      rw [hr,alternative,Function.update_self]
      intro he
      apply diff
      exact e.symm.trans ((congrArg (exchange s i) he).trans (Equiv.apply_symm_apply _ _))
    · rw [alternative,Function.update_of_ne ij]
      exact fun h => ij (hs.apart r j i h hr)
  simp [ne]

theorem shift (r : Row) (i : Fin 3) {d : ℕ} (hd : d < 3) :
    agreements H (alternative s i d) r ≤ agreements H s r +
      if colorOf H s i r = d then 1 else 0 := by
  have extra : (if colorOf H s i r = d then 1 else 0) =
      ∑ j : Fin 3, if j = i then (if colorOf H s i r = d then 1 else 0) else 0 := by simp
  unfold agreements
  rw [extra,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases ij : j = i
  · subst j
    by_cases eq : H r i = alternative s i d i
    · have cc : colorOf H s i r = d := by
        rw [colorOf,eq,alternative,Function.update_self,Equiv.apply_symm_apply]
        simp [Fin.ofNat]
        omega
      simp [cc]
      split_ifs <;> omega
    · simp [eq]
  · simp [alternative,ij]

end LeapsInBounds.Proofs.FourTen
