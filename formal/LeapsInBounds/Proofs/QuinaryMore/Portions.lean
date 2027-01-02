module
public import LeapsInBounds.Proofs.QuinaryMore.Slice
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.QuinaryMore
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 5700000

/-!
On words avoiding one distinguished row, six rows needing two hits
and six more needing three cannot suffice. Fix the first letter a.
If n of the former and m of the latter start with a, the last two
letters have at least (4−n)² choices avoiding the distinguished row
and the n rows. This forces 8 ≤ 4n+m. Adding over four a contradicts
32 > 4·6+6.
-/

abbrev Short := Fin 3 → Sym
def matches3 (x y : Short) := ∑ j, if x j = y j then 1 else 0
def portion (f : Row → Short) (A : Edge) (a : Sym) := A.filter (fun r => f r 0 = a)

private theorem portion_sum (f : Row → Short) (A : Edge) (S : Finset Sym) :
    ∑ a ∈ S, (portion f A a).card ≤ A.card := by
  unfold portion
  rw [sum_card_fiberwise_eq_card_filter _ _ (fun r => f r 0)]
  exact card_filter_le _ _

def Survives (f : Row → Short) (u : Row) (A P : Edge) : Prop :=
  ∀ y : Short, (∀ j, f u j ≠ y j) → ∃ r,
    (r ∈ A ∧ 2 ≤ matches3 (f r) y) ∨ (r ∈ P ∧ 3 ≤ matches3 (f r) y)

private theorem bound_portion {f : Row → Short} {u : Row} {A P : Edge}
    (sz : A.card = 6) (surv : Survives f u A P) (a : Sym) (ne : f u 0 ≠ a) :
    8 ≤ 4*(portion f A a).card + (portion f P a).card := by
  let J := portion f A a
  let K := portion f P a
  let B (j : Fin 3) := ((insert u J).image fun r => f r j)ᶜ
  have lb (j : Fin 3) : 4 - J.card ≤ (B j).card := by
    have t : ((insert u J).image fun r => f r j).card ≤ (insert u J).card := card_image_le
    have := card_insert_le u J
    unfold B
    rw [card_compl,Fintype.card_fin]
    omega
  have avoids (j : Fin 3) (x : Sym) (h : x ∈ B j) (r : Row) (hr : r ∈ insert u J) :
      f r j ≠ x :=
    fun eq => mem_compl.mp h (mem_image.mpr ⟨_,hr,eq⟩)
  let last2 (r : Row) := (f r 1,f r 2)
  have sub : B 1 ×ˢ B 2 ⊆ ((A \ J) ∪ K).image last2 := by
    rintro ⟨b,c⟩ h
    obtain ⟨hb,hc⟩ := mem_product.mp h
    have n1 := avoids 1 b hb
    have n2 := avoids 2 c hc
    obtain ⟨r,h⟩ := surv ![a,b,c] (by
      intro j
      fin_cases j
      · exact ne
      · exact n1 u (mem_insert_self _ _)
      · exact n2 u (mem_insert_self _ _))
    rcases h with ⟨hr,hh⟩|⟨hr,hh⟩
    · simp only [matches3,Fin.sum_univ_succ] at hh
      simp at hh
      have e : f r 0 ≠ a := by
        intro e
        have m : r ∈ insert u J := mem_insert_of_mem (mem_filter.mpr ⟨hr,e⟩)
        simp [e,n1 r m,n2 r m] at hh
      have ht : f r 1 = b ∧ f r 2 = c := by
        simp only [e,↓reduceIte] at hh
        split_ifs at hh <;> grind
      exact mem_image.mpr ⟨r,mem_union_left _ (mem_sdiff.mpr
        ⟨hr,fun he => e (mem_filter.mp he).2⟩),Prod.ext ht.1 ht.2⟩
    · simp only [matches3,Fin.sum_univ_succ] at hh
      simp at hh
      have ht : f r 0 = a ∧ f r 1 = b ∧ f r 2 = c := by
        split_ifs at hh <;> grind
      exact mem_image.mpr ⟨r,mem_union_right _ (mem_filter.mpr ⟨hr,ht.1⟩),
        Prod.ext ht.2.1 ht.2.2⟩
  have h : (4-J.card)*(4-J.card) ≤ 6-J.card+K.card := by
    have c := (card_le_card sub).trans (card_image_le.trans (card_union_le _ _))
    rw [card_product,card_sdiff_of_subset (show J ⊆ A from filter_subset _ _),sz] at c
    exact (Nat.mul_le_mul (lb 1) (lb 2)).trans c
  change 8 ≤ 4*J.card + K.card
  by_cases small : J.card ≤ 1
  · interval_cases J.card <;> omega
  · omega

theorem no_survival {f : Row → Short} {u : Row} {A P : Edge}
    (sz : A.card = 6) (sp : P.card = 6) : ¬Survives f u A P := by
  intro surv
  let S := (univ : Finset Sym).erase (f u 0)
  have h := sum_le_sum (s := S) (fun a ha =>
    bound_portion sz surv a (Ne.symm (mem_erase.mp ha).1))
  have size : S.card = 4 := by simp [S,Sym]
  rw [sum_const,smul_eq_mul,size,sum_add_distrib,← mul_sum] at h
  have l := portion_sum f A S
  have r := portion_sum f P S
  omega

end LeapsInBounds.Proofs.QuinaryMore
