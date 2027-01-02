import LeapsInBounds.Proofs.JointCount

namespace LeapsInBounds.Proofs.JointDegree
open Finset LeapsInBounds.Proofs.RamseyCounting
set_option maxHeartbeats 2000000

variable {V : Type} [DecidableEq V] {c : V → V → Fin 3} {S : Finset V} {k b : ℕ}
variable {x y z : V}

def Limit (b t h : ℕ) : Prop :=
  ∀ (V : Type) [DecidableEq V] (c : V → V → Fin 3), (∀ x y, c x y = c y x) →
    ∀ S : Finset V, Free c S ![3,b,t] → ∀ x ∈ S, degree c S x ≤ h

def Need (b t n : ℕ) (w : ℤ) : Prop :=
  ∀ (V : Type) [DecidableEq V] (c : V → V → Fin 3), (∀ x y, c x y = c y x) →
    ∀ S : Finset V, #S = n → Free c S ![3,b,t] → w ≤ vol c S

theorem lower (sym : ∀ x y, c x y = c y x) (ok : Free c S ![3,b,k+1])
    (hx : x ∈ S) : Free c (nbhd c S 2 x) ![3,b,k] := by
  intro a T ht n f
  have h := ht.trans (filter_subset _ _)
  have e : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases e with rfl|rfl|rfl
  · exact ok 0 _ h n f
  · exact ok 1 _ h n f
  obtain ⟨u,g⟩ := extend sym ht f
  apply ok 2 _ (insert_subset hx h) _ g
  rw [u,n]
  rfl

theorem split (c : V → V → Fin 3) (S : Finset V) (x : V) :
    degree c S x = #(nbhd c S 0 x) + #(nbhd c S 1 x) := by
  have l : joint c S x = nbhd c S 0 x ∪ nbhd c S 1 x := by
    ext y
    simp only [joint,nbhd,mem_filter,mem_union]
    by_cases t : y ∈ S
    · by_cases u : x = y
      · simp [u]
      · simp [t,u]
        omega
    · simp [t]
  have e : Disjoint (nbhd c S 0 x) (nbhd c S 1 x) := by
    apply disjoint_left.mpr
    intro y hy hz
    have h := (mem_filter.mp hy).2.2
    have g := (mem_filter.mp hz).2.2
    omega
  rw [degree,l,card_union_of_disjoint e]

theorem size (c : V → V → Fin 3) (hx : x ∈ S) :
    degree c S x + #(nbhd c S 2 x) + 1 = #S := by
  have a := sum_card_nbhd (col := c) hx
  rw [Fin.sum_univ_three] at a
  have p := card_pos.mpr ⟨x,hx⟩
  rw [split]
  omega

theorem parity (sym : ∀ x y, c x y = c y x) (S : Finset V) : Even (vol c S) := by
  have t := even_sum_card (fun x y => x ≠ y ∧ c x y ≠ 2)
    (fun x y h => ⟨Ne.symm h.1,by rw [sym]; exact h.2⟩) (fun _ h => h.1 rfl) S
  obtain ⟨j,e⟩ := t
  refine ⟨j,?_⟩
  simp only [vol,degree,joint,← Nat.cast_sum]
  exact_mod_cast e

theorem three : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide

theorem two {n : ℕ} (h : Bound ![3,k] n) : Bound ![3,2,k] n := by
  apply perm (Equiv.swap 0 1)
  convert drop2 h using 1
  funext i
  have e := three i
  rcases e with rfl|rfl|rfl <;> rfl

theorem limitTwo (k : ℕ) : Limit 2 (k+1) k := by
  intro V _ c sy S ok x hx
  by_contra! bad
  obtain ⟨T,hT,t⟩ := exists_subset_card_eq bad
  apply ok 2 T (hT.trans (filter_subset _ _)) t
  intro y hy z hz e
  obtain ⟨ys,xy,l⟩ := mem_filter.mp (hT hy)
  obtain ⟨zs,xz,m⟩ := mem_filter.mp (hT hz)
  have a := no_blue sy ok hx ys xy
  have d := no_blue sy ok hx zs xz
  have u := no_blue sy ok ys zs e
  have g := mono sy ok (Or.inl rfl) hx ys zs xy xz l (by omega) e
  omega

theorem limitThree {r : ℕ} (h : Bound ![3,2,k] (r+1)) : Limit 3 k (2*r) := by
  intro V _ c sy S ok x hx
  have j : Bound ![2,3,k] (r+1) := by
    apply perm (Equiv.swap 0 1)
    convert h using 1
    funext i
    have e := three i
    rcases e with rfl|rfl|rfl <;> rfl
  have a : #(nbhd c S 0 x) < r+1 := by
    refine card_nbhd sy ok (by exact (show 1 ≤ 3 by decide)) ?_ hx
    convert j using 1
    funext i
    have e := three i
    rcases e with rfl|rfl|rfl <;> rfl
  have d : #(nbhd c S 1 x) < r+1 := by
    refine card_nbhd sy ok (by exact (show 1 ≤ 3 by decide)) ?_ hx
    convert h using 1
    funext i
    have e := three i
    rcases e with rfl|rfl|rfl <;> rfl
  rw [split]
  omega

theorem finish {n h : ℕ} {w : ℤ} (l : Limit b k h) (u : Need b k n w)
    (e : (n:ℤ)*h < w) : Bound ![3,b,k] n := by
  intro V _ c sy S hs
  by_contra bad
  obtain ⟨T,t,m⟩ := exists_subset_card_eq hs
  have f : Free c T ![3,b,k] := fun i U hU g r => bad ⟨i,U,hU.trans t,g,r⟩
  have d := u V c sy T m f
  have a := sum_le_sum (s := T) (fun x hx => Int.ofNat_le.mpr (l V c sy T f x hx))
  rw [sum_const,nsmul_eq_mul,m] at a
  exact (not_lt_of_ge (d.trans a)) e

end LeapsInBounds.Proofs.JointDegree
