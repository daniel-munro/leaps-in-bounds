import LeapsInBounds.Proofs.BookNearDiagonal.Triangle31
import LeapsInBounds.Proofs.BookNearDiagonal.Four
namespace BookPortable
open Goodman
def Has (V : List Nat) (e : Nat → Nat → Bool) (c : Bool) (k : Nat) : Prop :=
  ∃ x ∈ V, ∃ y ∈ V, x≠y ∧ e x y=c ∧ ∃ L : List Nat, L.Nodup ∧ L.length=k ∧
    L ⊆ V ∧ ∀ z ∈ L, x≠z ∧ y≠z ∧ e x z=c ∧ e y z=c
theorem cap_of_missing (nd : V.Nodup) (sym : ∀ u v, e u v=e v u)
    (hr : ¬ Has V e true (r+1)) (hb : ¬ Has V e false (b+1)) :
    ∀ x∈V, ∀ y∈V, actual V e x y ≤ allowance e r b x y := by
  intro x hx y hy
  by_cases xy : x=y
  · subst y; have h : actual V e x x=0 := by
                    change total V (fun z => mono e x x z)=0
                    simpa [mono,distinct,ind] using zero V
    rw [h];omega
  let p := fun z => distinct x y z && (e x y == e y z) && (e y z == e z x)
  let L := V.filter p
  have hc : actual V e x y=L.length := count_filter V p
  have get (k) (h : k≤L.length) : Has V e (e x y) k := by
    have ld : L.Nodup := nd.filter _
    let S := L.take k
    have sub : S⊆L := (List.take_sublist k L).subset
    refine ⟨x,hx,y,hy,xy,rfl,S,ld.sublist (List.take_sublist k L),
      List.length_take.trans (Nat.min_eq_left h),fun _ hz => (List.mem_filter.mp (sub hz)).1,?_⟩
    intro z hz
    have h := (List.mem_filter.mp (sub hz)).2
    change (distinct x y z && (e x y == e y z) && (e y z == e z x)) = true at h
    simp [distinct] at h
    grind
  cases color : e x y
  · simp [allowance,red,blue,ind,xy,color]
    by_cases le : actual V e x y≤b
    · exact le
    · exact False.elim (hb (color ▸ get (b+1) (by omega)))
  · simp [allowance,red,blue,ind,xy,color]
    by_cases le : actual V e x y≤r
    · exact le
    · exact False.elim (hr (color ▸ get (r+1) (by omega)))
def Upper (p q N : Nat) := ∀ e : Nat → Nat → Bool, (∀ u v, e u v=e v u) →
  Has (List.range N) e true p ∨ Has (List.range N) e false q
theorem upper_of (h : ∀ e, (∀ u v, e u v=e v u) →
    ¬ (∀ x∈List.range N, ∀ y∈List.range N, actual (List.range N) e x y ≤ allowance e r b x y)) :
    Upper (r+1) (b+1) N := by
  intro e sym
  by_cases hr : Has (List.range N) e true (r+1)
  · exact Or.inl hr
  right; apply Classical.byContradiction; intro hb
  exact h e sym (cap_of_missing List.nodup_range sym hr hb)
theorem upper_4_8 : Upper 4 8 25 := upper_of (fun _ sym => impossible_4_8 List.nodup_range List.length_range sym)
theorem upper_5_8 : Upper 5 8 27 := upper_of (fun _ sym => impossible_5_8 List.nodup_range List.length_range sym)
theorem upper_6_9 : Upper 6 9 31 := upper_of (fun _ sym => impossible_6_9 List.nodup_range List.length_range sym)
theorem upper_6_10 : Upper 6 10 33 := upper_of (fun _ sym => impossible_6_10 List.nodup_range List.length_range sym)
#print axioms upper_4_8
#print axioms upper_5_8
#print axioms upper_6_9
#print axioms upper_6_10
end BookPortable
