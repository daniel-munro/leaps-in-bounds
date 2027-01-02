module
public import LeapsInBounds.Proofs.QuinaryMore.Except
public import LeapsInBounds.Proofs.QuinaryMore.Portions
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 5500000

open LeapsInBounds.Proofs.QuinarySeven (Quad)

/-! The choice of seven marked rows forces every symbol to occur
on them in each of the four remaining columns. -/

private theorem split_off {D : Edge} {v : Row → Quad}
    (mixed : Mixed D v) (i : Fin 4) (a : Sym) (y : Short) :
    ∃ r, 3 ≤ (if v r i = a then 1 else 0) +
      matches3 (fun j => v r (Equiv.swap 0 i j.succ)) y + grant D r := by
  let e := Equiv.swap (0 : Fin 4) i
  let x : Quad := Fin.cons a y
  obtain ⟨r,hr⟩ := mixed (x ∘ e.symm)
  have t := Equiv.sum_comp e (fun j => if v r j = (x ∘ e.symm) j then 1 else 0)
  rw [← t,Fin.sum_univ_succ] at hr
  have he : e 0 = i := Equiv.swap_apply_left _ _
  simp only [Function.comp_apply,Equiv.symm_apply_apply] at hr
  simp only [he,x,Fin.cons_zero,Fin.cons_succ] at hr
  exact ⟨r,hr⟩

private theorem lone {D : Edge} (sz : D.card = 7) {v : Row → Quad} (i : Fin 4) (a : Sym)
    :
    ∃ b : Sym, b ≠ a ∧ ∃ u ∈ D, ∀ r ∈ D, v r i = b → r = u := by
  let S := (univ : Finset Sym).erase a
  let T (b : Sym) := D.filter fun r => v r i = b
  have t : ∑ b ∈ S, (T b).card ≤ 7 := by
    unfold T
    rw [sum_card_fiberwise_eq_card_filter _ _ (fun r => v r i)]
    exact (card_filter_le _ _).trans sz.le
  obtain ⟨b,mb,hb⟩ : ∃ b ∈ S, (T b).card ≤ 1 := by
    by_contra! h
    have c : ∑ _ ∈ S, (2 : ℕ) ≤ ∑ b ∈ S, (T b).card :=
      sum_le_sum fun b h' => h b h'
    simp [S] at c
    exact absurd (le_trans (show 8 ≤ ∑ b ∈ S, (T b).card from c) t) (by decide)
  refine ⟨b,(mem_erase.mp mb).1,?_⟩
  by_cases m : (T b).Nonempty
  · obtain ⟨u,hu⟩ := m
    exact ⟨u,(mem_filter.mp hu).1,fun r hr e =>
      card_le_one.mp hb r (mem_filter.mpr ⟨hr,e⟩) u hu⟩
  · obtain ⟨u,hu⟩ := card_pos.mp (show 0 < D.card by omega)
    exact ⟨u,hu,fun r hr e => False.elim (m ⟨r,mem_filter.mpr ⟨hr,e⟩⟩)⟩

theorem full_column {D : Edge} {v : Row → Quad} (sz : D.card = 7)
    (mixed : Mixed D v) (i : Fin 4) (a : Sym) : ∃ r ∈ D, v r i = a := by
  by_contra! missing
  let f : Row → Short := fun r j => v r (Equiv.swap 0 i j.succ)
  have same (u : Row) (hu : u ∈ Dᶜ) : v u i = a := by
    by_contra e
    obtain ⟨y,apart,one⟩ := spare_except f u
    obtain ⟨r,hr⟩ := split_off mixed i a y
    change 3 ≤ (if v r i = a then 1 else 0) + matches3 (f r) y + grant D r at hr
    unfold matches3 at hr
    by_cases d : r ∈ D
    · have := apart r (fun eq => mem_compl.mp hu (eq ▸ d))
      simp only [grant,d,missing r d,↓reduceIte] at hr
      omega
    · simp only [grant,d,↓reduceIte] at hr
      by_cases eq : r = u
      · rw [eq,ite_eq_right e] at hr
        omega
      · have := apart r eq
        split at hr <;> omega
  obtain ⟨b,ne,u,hu,uniq⟩ := lone (v := v) sz i a
  have act : (D.erase u).card = 6 := by rw [card_erase_of_mem hu,sz]
  have rest : Dᶜ.card = 6 := by simp [card_compl,sz,Row]
  apply no_survival (f := f) (u := u) act rest
  intro y avoid
  obtain ⟨r,hr⟩ := split_off mixed i b y
  change 3 ≤ (if v r i = b then 1 else 0) + matches3 (f r) y + grant D r at hr
  have nu : r ≠ u := by
    rintro rfl
    have e : matches3 (f r) y = 0 := by simp [matches3,avoid]
    rw [e] at hr
    simp only [grant,hu,↓reduceIte] at hr
    split at hr <;> omega
  by_cases d : r ∈ D
  · have t : v r i ≠ b := fun e => nu (uniq r d e)
    simp only [grant,d,t,↓reduceIte] at hr
    exact ⟨r,Or.inl ⟨mem_erase.mpr ⟨nu,d⟩,by omega⟩⟩
  · have t : v r i ≠ b := fun e => ne (e.symm.trans (same r (mem_compl.mpr d)))
    simp only [grant,d,t,↓reduceIte] at hr
    exact ⟨r,Or.inr ⟨mem_compl.mpr d,by omega⟩⟩

end LeapsInBounds.Proofs.QuinaryMore
