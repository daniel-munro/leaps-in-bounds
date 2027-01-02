import LeapsInBounds.Proofs.RamseyCounting
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

namespace LeapsInBounds.Proofs.SparseTriangle
open Finset LeapsInBounds.Proofs.RamseyCounting
set_option maxHeartbeats 2000000

/- The identity of Graver and Yackel, in the registry's finite-set formulation.
   See M. Kejriwal, Small Ramsey numbers in Lean (2026), §4.3. -/
variable {V : Type} [DecidableEq V] (c : V → V → Fin 2) (S : Finset V)

def edge (x y : V) : ℤ := if x ≠ y ∧ c x y = 0 then 1 else 0
def degree (x : V) : ℤ := ∑ y ∈ S, edge c x y
def vol : ℤ := ∑ x ∈ S, degree c S x

theorem deg_card (x : V) : degree c S x = #(nbhd c S 0 x) := by
  simp only [degree,edge,nbhd,sum_boole]

variable {c S} {k : ℕ}

theorem esym (sym : ∀ x y, c x y = c y x) (x y : V) : edge c x y = edge c y x := by
  simp only [edge,ne_comm,sym x y]

theorem triangle (sym : ∀ x y, c x y = c y x)
    (ok : Free c S ![3,k]) {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (xy : x ≠ y ∧ c x y = 0) (xz : x ≠ z ∧ c x z = 0) (yz : y ≠ z ∧ c y z = 0) :
    False := by
  have T : ({y,z} : Finset V) ⊆ nbhd c S 0 x := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact mem_filter.mpr ⟨hy,xy⟩
    · exact mem_filter.mpr ⟨hz,xz⟩
  have H : ∀ a ∈ ({y,z} : Finset V), ∀ b ∈ ({y,z} : Finset V), a ≠ b → c a b = 0 := by
    simp only [mem_insert,mem_singleton]
    rintro a (rfl|rfl) b (rfl|rfl) hab
    · exact (hab rfl).elim
    · exact yz.2
    · exact (sym _ _).trans yz.2
    · exact (hab rfl).elim
  obtain ⟨n,h⟩ := extend sym T H
  refine ok 0 _ (insert_subset hx (T.trans (filter_subset _ _))) ?_ h
  rw [n,card_insert_of_notMem (by simpa using yz.1),card_singleton]
  rfl

private theorem split_edge (sym : ∀ x y, c x y = c y x) (ok : Free c S ![3,k])
    {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    edge c y z =
      (if x ≠ y ∧ c x y = 1 then (if x ≠ z ∧ c x z = 1 then edge c y z else 0) else 0) +
      edge c x y * edge c y z + edge c x z * edge c z y := by
  rw [esym sym z y]
  by_cases yz : y ≠ z ∧ c y z = 0
  · by_cases e : x = y
    · subst y
      simp [edge,yz]
    by_cases f : x = z
    · subst z
      have h := (sym _ _).trans yz.2
      simp [edge,e,yz.1,yz.2,h]
    have h : ¬ (c x y = 0 ∧ c x z = 0) := fun p =>
      triangle sym ok hx hy hz ⟨e,p.1⟩ ⟨f,p.2⟩ yz
    have n : ∀ a b : Fin 2, ¬ (a = 0 ∧ b = 0) →
        (1:ℤ) = (if a = 1 then (if b = 1 then 1 else 0) else 0) +
          (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) := by decide
    simpa [edge,e,f,yz] using n _ _ h
  · simp [edge,yz]

theorem local_sum (sym : ∀ x y, c x y = c y x) (ok : Free c S ![3,k])
    {x : V} (hx : x ∈ S) :
    vol c S = vol c (nbhd c S 1 x) + 2 * ∑ y ∈ S, edge c x y * degree c S y := by
  have b := sum_congr (rfl : S = S) (fun y hy =>
    sum_congr (rfl : S = S) (fun z hz => split_edge sym ok hx hy hz))
  simp only [sum_add_distrib,← mul_sum] at b
  rw [sum_comm (s := S) (t := S) (f := fun y z => edge c x z * edge c z y)] at b
  unfold vol degree nbhd
  simp only [sum_filter]
  simp only [← mul_sum] at b
  simp only [ite_sum_zero]
  linarith

/-- Count the removed degrees again, this time by the endpoint that is removed. -/
theorem gy (sym : ∀ x y, c x y = c y x) (ok : Free c S ![3,k]) :
    (#S:ℤ) * vol c S =
      ∑ x ∈ S, (vol c (nbhd c S 1 x) + 2 * degree c S x * degree c S x) := by
  have a := sum_congr (rfl : S = S) (fun x hx => local_sum sym ok hx)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,sum_comm] at a
  rw [a,sum_add_distrib]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro y _
  rw [← sum_mul,← mul_assoc]
  have e : ∑ x ∈ S, edge c x y = degree c S y :=
    sum_congr rfl (fun x _ => esym sym x y)
  rw [e]

/-- A lower bound on twice the number of red edges. -/
def Need (p n : ℕ) (w : ℤ) : Prop :=
  ∀ (V : Type) [DecidableEq V] (c : V → V → Fin 2), (∀ x y, c x y = c y x) →
    ∀ S : Finset V, #S = n → Free c S ![3,p] → w ≤ vol c S

theorem down (sym : ∀ x y, c x y = c y x) (ok : Free c S ![3,k+1])
    {x : V} (hx : x ∈ S) : Free c (nbhd c S 1 x) ![3,k] := by
  intro a T ht n f
  have h : T ⊆ S := ht.trans (filter_subset _ _)
  by_cases e : a = 0
  · subst a
    exact ok 0 _ h n f
  have a1 := fin2_eq_one _ e
  subst a
  obtain ⟨b,g⟩ := extend sym ht f
  apply ok 1 _ (insert_subset hx h) _ g
  rw [b,n]
  rfl

theorem side (sym : ∀ x y, c x y = c y x) (ok : Free c S ![3,k+1])
    {x : V} (hx : x ∈ S) :
    #(nbhd c S 0 x) ≤ k ∧
      #(nbhd c S 0 x) + #(nbhd c S 1 x) + 1 = #S := by
  constructor
  · by_contra! bad
    obtain ⟨T,hT,hs⟩ := exists_subset_card_eq bad
    apply ok 1 T (hT.trans (filter_subset _ _)) hs
    intro y hy z hz yz
    obtain ⟨yS,xy⟩ := mem_filter.mp (hT hy)
    obtain ⟨zS,xz⟩ := mem_filter.mp (hT hz)
    exact fin2_eq_one _ (fun eq => triangle sym ok hx yS zS xy xz ⟨yz,eq⟩)
  · have a := sum_card_nbhd (col := c) hx
    rw [Fin.sum_univ_two] at a
    have p := card_pos.mpr ⟨x,hx⟩
    omega

theorem order {r : ℕ} (h : Bound ![3,k] r) (sym : ∀ x y, c x y = c y x)
    (ok : Free c S ![3,k+1]) {x : V} (hx : x ∈ S) : #(nbhd c S 1 x) < r := by
  by_contra! bad
  obtain ⟨i,T,b,v,m⟩ := h V c sym _ bad
  exact down sym ok hx i T b v m

theorem trivial_need (k n : ℕ) : Need k n 0 := by
  intro V _ c _ S _ _
  apply sum_nonneg
  intro x _
  rw [deg_card]
  omega

theorem basic {n r : ℕ} {w : ℤ} (b : Bound ![3,k] r)
    (g : w ≤ (n:ℤ) * ((n:ℤ)-r)) : Need (k+1) n w := by
  intro V _ c sy S sn ok
  have p : ∀ x ∈ S, (n:ℤ) - r ≤ degree c S x := by
    intro x hx
    have h := order b sy ok hx
    have e := (side sy ok hx).2
    rw [deg_card]
    omega
  have t := sum_le_sum p
  rw [sum_const,nsmul_eq_mul,sn] at t
  exact g.trans t

/-- A linear lower estimate for the two terms in the Graver–Yackel identity. -/
theorem line {n r : ℕ} {w : ℤ} (b : Bound ![3,k] r) (a u : ℤ)
    (per : ∀ d : ℕ, n-r ≤ d → d ≤ k →
      ∃ z, Need k (n-1-d) z ∧ a*d + u ≤ z + 2*(d:ℤ)*d)
    (p : a < (n:ℤ)) (q : ((n:ℤ)-a)*(w-1) < (n:ℤ)*u) : Need (k+1) n w := by
  intro V _ c sy S sn ok
  have aux : ∀ x ∈ S, a * degree c S x + u ≤
      vol c (nbhd c S 1 x) + 2 * degree c S x * degree c S x := by
    intro x hx
    obtain ⟨l,h⟩ := side sy ok hx
    have m := order b sy ok hx
    obtain ⟨z,nz,ab⟩ := per _ (by omega) l
    rw [deg_card]
    exact ab.trans (add_le_add_left (nz V c sy _ (by omega) (down sy ok hx)) _)
  have t := sum_le_sum aux
  rw [← gy sy ok, sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,sn] at t
  change a * vol c S + n * u ≤ (n:ℤ) * vol c S at t
  by_contra! bad
  have s := mul_le_mul_of_nonneg_left (show vol c S ≤ w-1 by omega)
      (show 0 ≤ (n:ℤ)-a by omega)
  linarith

theorem finish {n : ℕ} {w : ℤ} (h : Need (k+1) n w) (s : (n:ℤ)*k < w) :
    Bound ![3,k+1] n := by
  intro V _ c sy G gn
  obtain ⟨S,sg,sn⟩ := exists_subset_card_eq gn
  by_contra bad
  have ok : Free c S ![3,k+1] := fun i t ts e a => bad ⟨i,t,ts.trans sg,e,a⟩
  have q : ∀ x ∈ S, degree c S x ≤ (k:ℤ) := by
    intro x hx
    rw [deg_card]
    exact_mod_cast (side sy ok hx).1
  have t := sum_le_sum q
  rw [sum_const,nsmul_eq_mul,sn] at t
  exact (not_lt.mpr ((h V c sy S sn ok).trans t)) s

end LeapsInBounds.Proofs.SparseTriangle
