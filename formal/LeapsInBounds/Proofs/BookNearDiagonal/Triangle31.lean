import LeapsInBounds.Proofs.BookNearDiagonal.Force
namespace Goodman
theorem rotate_color (sym : ∀ u v, e u v = e v u) :
    colored c e x y z = colored c e y z x := by
  by_cases xy : x=y <;> by_cases yz : y=z <;> by_cases zx : z=x <;>
    cases h : e x y <;> cases j : e y z <;> cases k : e z x <;> cases c <;>
    simp_all only [colored, mono, distinct,ind, beq_iff_eq,bne_iff_ne,Bool.and_eq_true,Bool.true_eq,ite_true] <;> grind
def first (c : Bool) (e : Nat → Nat → Bool) (x y z : Nat) :=
  if x < y ∧ x < z then colored c e x y z else 0
theorem tri_three (V : List Nat) (sym : ∀ u v, e u v = e v u) (c : Bool) :
    ∃ t, triple V (colored c e) = 3*t := by
  refine ⟨triple V (first c e),?_⟩
  have part (x y z : Nat) : colored c e x y z =
      first c e x y z + first c e y z x + first c e z x y := by
    unfold first
    have r : colored c e x y z = colored c e y z x := rotate_color sym
    have s : colored c e y z x = colored c e z x y := rotate_color sym
    rw [←s,←r]
    by_cases xy : x=y
    · subst y; simp [colored,mono,distinct,ind]
    by_cases yz : y=z
    · subst z; simp [colored,mono,distinct,ind]
    by_cases zx : z=x
    · subst z; simp [colored,mono,distinct,ind]
    split <;> split <;> split <;> omega
  have eq := congrArg (triple V) (funext fun x => funext fun y => funext fun z => part x y z)
  simp only [triple_add] at eq
  have r := rotate V (first c e)
  have s := rotate V (fun x y z => first c e y z x)
  rw [s,r] at eq
  omega
theorem red_row (saturated : ∀ y ∈ V, actual V e x y = allowance e r b x y) :
    total V (fun y => total V (colored true e x y)) = r*degree V e x := by
  unfold degree
  rw [←scale]
  apply total_congr; intro y hy
  have h := saturated y hy
  change total V (fun z => colored true e x y z) = _
  cases color : e x y <;> simp [colored,allowance,red,blue,ind,color,actual,zero] at h ⊢
  exact h
theorem impossible_6_9 (nd : V.Nodup) (order : V.length=31) (sym : ∀ u v, e u v = e v u) :
    ¬ (∀ x ∈ V, ∀ y ∈ V, actual V e x y ≤ allowance e 5 8 x y) := by
  intro cap
  have prof : profile V.length 5 8 14 := order ▸ force_6_9
  have forced := force nd sym cap prof
  obtain ⟨t,tri⟩ := tri_three V sym true
  have all : triple V (colored true e) = 70*V.length := by
    rw [←constant]
    apply total_congr; intro x hx
    obtain ⟨degree,sat⟩ := forced x hx
    rw [red_row sat,degree]
  omega
#print axioms impossible_6_9
end Goodman
