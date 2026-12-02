import LeapsInBounds.Proofs.BookNearDiagonal.Goodman
namespace Goodman
theorem square_even (V : List Nat) (f : Nat → Nat → Nat)
    (sym : ∀ x y, f x y = f y x) (diag : ∀ x, f x x=0) :
    ∃ k, total V (fun x => total V (f x)) = 2*k := by
  induction V with
  | nil => exact ⟨0,rfl⟩
  | cons a xs ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨total xs (f a)+k,?_⟩
    change f a a + total xs (f a) + total xs (fun x => f x a + total xs (f x)) = _
    rw [diag,add,hk]
    have h : total xs (fun x => f x a) = total xs (f a) := total_congr (fun x _ => sym x a)
    rw [h];omega
def colored (c : Bool) (e : Nat → Nat → Bool) (x y z : Nat) :=
  if e x y = c then mono e x y z else 0
theorem colored_swap (sym : ∀ i j, e i j = e j i) :
    colored c e x y z = colored c e x z y := by
  by_cases xy : x=y <;> by_cases yz : y=z <;> by_cases zx : z=x <;>
    cases h : e x y <;> cases j : e y z <;> cases k : e z x <;> cases c <;>
    simp_all (config := {maxSteps := 1000}) only [colored,mono,distinct,ind,
      beq_iff_eq, bne_iff_ne, Bool.and_eq_true, Bool.true_eq, ite_true, ite_false] <;> grind
def capColor (e : Nat → Nat → Bool) (r b : Nat) (c : Bool) (x y : Nat) :=
  if c then r * red e x y else b * blue e x y
def slackColor (V : List Nat) (e : Nat → Nat → Bool) (r b : Nat) (c : Bool) (x : Nat) :=
  total V (fun y => if e x y = c then allowance e r b x y - actual V e x y else 0)
theorem color_parity (sym : ∀ u v, e u v = e v u) (hx : x ∈ V)
    (cap : ∀ x ∈ V, ∀ y ∈ V, actual V e x y ≤ allowance e r b x y) (c : Bool) :
    ∃ k, slackColor V e r b c x + 2*k =
      (if c then r*degree V e x else b*codegree V e x) := by
  have diag (y) : colored c e x y y = 0 := by simp [colored,mono,distinct,ind]
  obtain ⟨k,hk⟩ := square_even V (colored c e x) (fun _ _ => colored_swap sym) diag
  refine ⟨k,?_⟩
  rw [←hk]
  unfold slackColor
  rw [←add]
  have per (y) (hy : y ∈ V) :
      (if e x y = c then allowance e r b x y - actual V e x y else 0) +
      total V (colored c e x y) = capColor e r b c x y := by
    have bounded := cap x hx y hy
    change _ + total V (fun z => colored c e x y z) = _
    cases color : e x y <;> cases c <;>
      simp [colored,capColor,allowance,actual,red,blue,ind,color,zero] at bounded ⊢ <;> exact Nat.sub_add_cancel bounded
  have hh := total_congr per
  rw [hh]
  cases c
  · exact scale V b (blue e x)
  · exact scale V r (red e x)
theorem split_slack :
    slack V e r b x = slackColor V e r b true x + slackColor V e r b false x := by
  unfold slack slackColor
  rw [←add]
  apply total_congr; intro y _
  cases h : e x y <;> simp [h]
#print axioms color_parity
end Goodman
