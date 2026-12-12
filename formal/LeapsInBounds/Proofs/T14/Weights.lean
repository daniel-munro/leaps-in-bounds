module

public import LeapsInBounds.Proofs.T14.Coordinates
public import LeapsInBounds.Proofs.T14.Occupancy

/-!
Each occupied cell carries three nonnegative weights of total r. Use the
distances above its three lower bounds for an upright triangle, or the
distances below its upper bounds for an inverted triangle.

An ordinary edge of a cycle joins opposite orientations. The two weights
along the edge sum to more than r. A turn across a missing neighbor
instead bounds the sum of two weights on the remaining ordinary edges
by r, strictly. This lets a single counting argument handle both full
and interrupted cycles.
-/

@[expose] public section
namespace LeapsInBounds.Proofs.T14

structure Layout (labels : Fin 14 → Fin 16) (r : ℝ) where
  pt : Fin 16 → Point
  pos : 0 ≤ r
  box : ∀ i, Hit labels i → InBox r i (pt i)
  total : ∀ i, Hit labels i → Total r (pt i)
  far : ∀ i j, Hit labels i → Hit labels j → i ≠ j → Far r (pt i) (pt j)

variable {labels : Fin 14 → Fin 16} {r : ℝ} (g : Layout labels r)

noncomputable def weight (i : Fin 16) (k : Fin 3) : ℝ :=
  if i.val < 10 then g.pt i k - (base i k : ℝ)*r
  else (base i k : ℝ)*r + r - g.pt i k

private theorem wpos (i : Fin 16) (hi : Hit labels i) (k : Fin 3) :
    0 ≤ weight g i k := by
  obtain ⟨a,b⟩ := g.box i hi k
  unfold weight
  split <;> linarith

private theorem wsum (i : Fin 16) (hi : Hit labels i) :
    weight g i 0 + weight g i 1 + weight g i 2 = r := by
  have values : ∀ j : Fin 16, base j 0 + base j 1 + base j 2 =
      if j.val < 10 then 3 else 2 := by decide
  have total := g.total i hi
  unfold Total at total
  have v := values i
  by_cases lt : i.val < 10
  · rw [ite_eq_left lt] at v
    have e : (base i 0 : ℝ) + base i 1 + base i 2 = 3 := by exact_mod_cast v
    simp only [weight,ite_eq_left lt]
    linarith only [congrArg (fun a : ℝ => a*r) e,total]
  · rw [ite_eq_right lt] at v
    have e : (base i 0 : ℝ) + base i 1 + base i 2 = 2 := by exact_mod_cast v
    simp only [weight,ite_eq_right lt]
    linarith only [congrArg (fun a : ℝ => a*r) e,total]

private theorem two_of_three (f : Fin 3 → ℝ) (nn : ∀ t, 0 ≤ f t)
    (s : f 0 + f 1 + f 2 = r) (a b : Fin 3) (ab : a ≠ b) : f a + f b ≤ r := by
  have aa : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have bb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases aa with rfl | rfl | rfl <;> rcases bb with rfl | rfl | rfl <;>
    first | exact (ab rfl).elim | linarith only [s,nn 0,nn 1,nn 2]

theorem pair (i : Fin 16) (a b : Fin 3) (hi : Hit labels i) (ab : a ≠ b) :
    weight g i a + weight g i b ≤ r :=
  two_of_three _ (wpos g i hi) (wsum g i hi) a b ab

private theorem larger {i j : Fin 16} {t : Fin 3} (hi : Hit labels i) (hj : Hit labels j)
    (gap : r < g.pt i t - g.pt j t) : base j t < base i t := by
  by_contra! h
  have b : (base i t : ℝ) ≤ base j t := by exact_mod_cast h
  linarith only [gap,(g.box i hi t).2,(g.box j hj t).1,mul_le_mul_of_nonneg_right b g.pos]

theorem edge (i j : Fin 16) (k : Fin 3) (hi : Hit labels i) (hj : Hit labels j)
    (e : i.val < 10 ∧ 10 ≤ j.val ∧ ∀ t, base i t = base j t + (if t=k then 1 else 0)) :
    r < weight g i k + weight g j k := by
  obtain ⟨up,down,d⟩ := e
  have ne : i ≠ j := by omega
  obtain ⟨t,lt | lt⟩ := g.far i j hi hj ne
  · have tk : t = k := by
      have l := larger g hi hj lt
      by_contra h
      rw [d t,ite_eq_right h,Nat.add_zero] at l
      exact (lt_irrefl _ l)
    subst t
    have ek : base i k = base j k + 1 := by simpa using d k
    simp only [weight,ite_eq_left up,ite_eq_right (not_lt.mpr down),ek,Nat.cast_add,Nat.cast_one]
    linarith
  · have l := larger g hj hi lt
    rw [d t] at l
    omega

/-- If the first cell starts higher in a coordinate, that coordinate
must match the specified turn of the path. -/
def Turn (i j : Fin 16) (a b : Fin 3) : Prop :=
  ∀ t, base j t < base i t →
    base i t = base j t + 1 ∧
    ((i.val < 10 ∧ j.val < 10 ∧ t = b) ∨ (10 ≤ i.val ∧ 10 ≤ j.val ∧ t = a))

instance (i j : Fin 16) (a b : Fin 3) : Decidable (Turn i j a b) := by
  unfold Turn
  infer_instance

private theorem across {i j : Fin 16} {a b t : Fin 3} (hi : Hit labels i) (hj : Hit labels j)
    (ab : a ≠ b) (turn : Turn i j a b) (gap : r < g.pt i t - g.pt j t) :
    weight g i a + weight g j b < r := by
  obtain ⟨d,h⟩ := turn t (larger g hi hj gap)
  rcases h with ⟨u,v,e⟩ | ⟨u,v,e⟩
  · subst b
    have cmp : weight g j t < weight g i t := by
      simp only [weight,ite_eq_left u,ite_eq_left v,d,Nat.cast_add,Nat.cast_one]
      linarith
    linarith only [cmp,pair g i a t hi ab]
  · subst a
    have cmp : weight g i t < weight g j t := by
      simp only [weight,ite_eq_right (not_lt.mpr u),ite_eq_right (not_lt.mpr v),d,Nat.cast_add,Nat.cast_one]
      linarith
    linarith only [cmp,pair g j t b hj ab]

theorem skip (i j : Fin 16) (a b : Fin 3) (hi : Hit labels i) (hj : Hit labels j)
    (check : i ≠ j ∧ a ≠ b ∧ Turn i j a b ∧ Turn j i b a) :
    weight g i a + weight g j b < r := by
  obtain ⟨ne,ab,up,down⟩ := check
  obtain ⟨t,f | f⟩ := g.far i j hi hj ne
  · exact across g hi hj ab up f
  · rw [add_comm]
    exact across g hj hi ab.symm down f

end LeapsInBounds.Proofs.T14
