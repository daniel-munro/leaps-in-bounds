module
public import LeapsInBounds.Proofs.FourTen.Slice
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.FourTen
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 3500000

open LeapsInBounds.CoveringCode

/-! Obtain exactly four, five or six active rows. When a smaller
union occurs, granting free agreements to reach four only strengthens
the putative cover. No change-of-symbol test is used in that case. -/
theorem projected_exists {H : Head3} {s : Start} {v : Row → ℕ}
    (sl : Slice H s) (h : Sliced H v) : ∃ D c, Projected D v c := by
  let A := selected H s
  have ca : A.card ≤ 6 := sl.total
  have size : max 4 A.card ≤ (univ : Finset Row).card := by
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨D,sub,_,hd⟩ := exists_subsuperset_card_eq (subset_univ A) (le_max_right _ _) size
  have eq (n : 5 ≤ D.card) : D = A :=
    (eq_of_subset_of_card_le sub (by omega)).symm
  have label (r : Row) : ∃ i, r ∈ A → H r i = s i := by
    by_cases b : r ∈ A
    · obtain ⟨i,hi⟩ := (mem_filter.mp b).2
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,fun t => (b t).elim⟩
  choose l hl using label
  let c := fun r => (l r).val
  refine ⟨D,c,by omega,by omega,fun r _ => (l r).isLt,?_,?_,?_⟩
  · intro n d hd'
    refine (card_le_card ?_).trans (sl.limited ⟨d,hd'⟩)
    intro r hr
    obtain ⟨hr,hc⟩ := mem_filter.mp hr
    have e : l r = (⟨d,hd'⟩ : Fin 3) := Fin.ext hc
    rw [← e]
    exact mem_filter.mpr ⟨mem_univ _,hl r ((eq (by omega)) ▸ hr)⟩
  · intro x _
    obtain ⟨r,hr⟩ := h s x
    exact ⟨r, hr.trans (Nat.add_le_add_left (allowance sl sub r) _)⟩
  · intro n r hr t ht same
    have lrt : l r = l t := Fin.ext same
    refine ⟨colorOf H s (l r),fun _ => Nat.mod_lt _ (by decide),?_⟩
    intro x _ d dd
    obtain ⟨z,hz⟩ := h (alternative s (l r) d) x
    refine ⟨z,hz.trans (Nat.add_le_add_left ?_ _)⟩
    split
    · rename_i e
      have chosen : H z (l r) = s (l r) := by
        rcases e with rfl|rfl
        · exact hl _ ((eq n) ▸ hr)
        · rw [lrt]
          exact hl _ ((eq n) ▸ ht)
      exact (changed sl dd chosen).le
    · exact (shift _ _ dd).trans (Nat.add_le_add_right (allowance sl sub z) _)

theorem rows_of_cover (C : Finset (Pos → Sym)) (cov : IsCovering 4 C) (b : C.card ≤ 9) :
    ∃ w, Covers7 w := by
  classical
  obtain ⟨c₀,_,_⟩ := cov (fun _ => 0)
  let w : Array7 := fun i => C.toList.getD i.val c₀
  have rep : ∀ c ∈ C, ∃ i, w i = c := by
    intro c hc
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (mem_toList.mpr hc)
    have lt : j < 9 := by rw [length_toList] at hj;omega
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

theorem reduction
    (done : ∀ {A : List ℕ}, 4 ≤ A.length → A.length ≤ 6 → Short A → Best A → ¬Candidate A) :
    LowerBound 4 7 4 10 := by
  intro C h
  by_contra! small
  obtain ⟨w,hw⟩ := rows_of_cover C h (by omega)
  obtain ⟨H,s,v,sl,sv⟩ := restrict_four hw
  obtain ⟨D,c,pr⟩ := projected_exists sl sv
  obtain ⟨A,lo,hi,bd,best,here⟩ := project_obstruction pr
  exact done lo hi bd best here

end LeapsInBounds.Proofs.FourTen
