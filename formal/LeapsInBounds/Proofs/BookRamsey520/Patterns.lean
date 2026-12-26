module

public import LeapsInBounds.Proofs.BookRamsey520.Norm
public import LeapsInBounds.Proofs.BookRamsey520.Cover

@[expose] public section

/-!
# Opposite adjacency patterns across positive deficit edges
-/

namespace LeapsInBounds.Proofs.BookRamsey520

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 50
variable {A : V → V → ℤ}


def agrees (A : V → V → ℤ) (x z : V) : Prop :=
  z ∉ endpoints A ∧ ∀ i ∈ endpoints A, A i z = A i x
def differs (A : V → V → ℤ) (x z : V) : Prop :=
  z ∉ endpoints A ∧ ∀ i ∈ endpoints A, A i z + A i x = 1
open scoped Classical in
noncomputable def signal (A : V → V → ℤ) (x z : V) : ℤ :=
  (if agrees A x z then 1 else 0) - (if differs A x z then 1 else 0)

variable (h : Avoiding 4 19 A)
include h

theorem ep_next {z t : V} (p : 0 < D A z t) (ez : z ∈ endpoints A) : t ∈ endpoints A := by
  obtain ⟨u,zu,d⟩ := ep.mp ez
  by_cases e : t = u
  · rw [e]
    exact ep.mpr ⟨z,(h.symm u z).trans zu,(Dsym h _ _).trans d⟩
  · rw [isolate h d t e] at p; omega

theorem flip {x y : V} (xy : A x y = 1) (dxy : D A x y = 1)
    {z t : V} (p : 0 < D A z t) : agrees A x z ↔ differs A x t := by
  have pp : 0 < D A t z := by rw [Dsym h t z]; exact p
  constructor
  · rintro ⟨b,e⟩
    refine ⟨fun et => b (ep_next h pp et), ?_⟩
    intro i hi
    obtain ⟨j,a,d⟩ := ep.mp hi
    have ej := e j (ep.mpr ⟨i, (h.symm _ _).trans a, (Dsym h _ _).trans d⟩)
    linarith only [ej,hits h a d xy dxy,swap h d pp]
  · rintro ⟨b,e⟩
    refine ⟨fun ez => b (ep_next h p ez), ?_⟩
    intro i hi
    obtain ⟨j,a,d⟩ := ep.mp hi
    have ej := e j (ep.mpr ⟨i, (h.symm _ _).trans a, (Dsym h _ _).trans d⟩)
    linarith only [ej,hits h a d xy dxy,swap h d p]

theorem anti {x y : V} (xy : A x y = 1) (dxy : D A x y = 1)
    (z t : V) (p : 0 < D A z t) : signal A x t = -signal A x z := by
  classical
  have pp : 0 < D A t z := by rw [Dsym h t z]; exact p
  unfold signal
  rw [flip h xy dxy p,flip h xy dxy pp]
  ring

theorem red_count {x : V} (nx : x ∉ endpoints A) :
    redRow A x = ((ones A x).card : ℤ) := by
  rw [← sum_ind]
  apply sum_congr rfl
  intro y _
  rcases h.binary x y with e|e
  · simp [ind,e]
  · rcases allowed h e with d|d|d
    · simp [ind,e,d]
    · simp [ind,e,d]
    · exact (nx (ep.mpr ⟨y,e,d⟩)).elim

omit h in
theorem signal_sq (x z : V) {i : V} (ei : i ∈ endpoints A) :
    2 * (A i z * signal A x z) - signal A x z = (2 * A i x - 1) * (signal A x z)^2 := by
  classical
  unfold signal
  split_ifs with h1 h2 h3
  · norm_num
  · rw [h1.2 i ei]; ring
  · have u := h3.2 i ei
    linarith
  · ring

theorem endpoint_norm {x y : V} (xy : A x y = 1) (dxy : D A x y = 1)
    {i : V} (ei : i ∈ endpoints A) :
    (action A (signal A x) i)^2 = (size (signal A x))^2 := by
  have z : signal A x i = 0 := by
    classical
    simp [signal,agrees,differs,ei]
  have e := sum_congr (s₁:=univ) rfl (fun j _ => signal_sq x j ei)
  rw [sum_sub_distrib,← mul_sum,← mul_sum,mass_zero h (anti h xy dxy),sub_zero] at e
  unfold action act size
  rw [z,mul_zero,add_zero,e]
  rcases h.binary i x with a|a <;> rw [a] <;> ring

omit h in
theorem signal_self {x : V} (nx : x ∉ endpoints A) (ex : (endpoints A).Nonempty) :
    signal A x x = 1 := by
  classical
  have a : agrees A x x := ⟨nx,fun _ _ => rfl⟩
  have b : ¬differs A x x := by
    obtain ⟨i,ei⟩ := ex
    intro bad
    have z := bad.2 i ei
    omega
  simp [signal,a,b]

theorem capacity {x : V} (nx : x ∉ endpoints A) :
    2 * (endpoints A).card * redRow A x ≤ (81:ℤ) := by
  by_cases ex : (endpoints A).Nonempty
  · by_cases eo : (ones A x).Nonempty
    · obtain ⟨y,ey⟩ := eo
      obtain ⟨xy,dxy⟩ := one_mem.mp ey
      let w := signal A x
      have neg := anti h xy dxy
      have lb : 2 * redRow A x ≤ size w := by
        have e : (∑ z, 2*ind (ones A x) z) ≤ ∑ z, (w z ^ 2 - w z) := by
          apply sum_le_sum; intro z _
          by_cases ez : z ∈ ones A x
          · have u := neg x z (by have := (one_mem.mp ez).2; omega)
            rw [signal_self nx ex] at u
            simp [ind,ez,w,u]
          · rw [show ind (ones A x) z = 0 by simp [ind,ez],mul_zero]
            rcases le_or_gt (w z) 0 with e|e
            · nlinarith [sq_nonneg (w z)]
            · have t : 1 ≤ w z := by omega
              nlinarith
        rw [← mul_sum,sum_ind,sum_sub_distrib, mass_zero h neg,sub_zero] at e
        rw [red_count h nx]
        exact e
      have ub : ((endpoints A).card : ℤ) * (size w)^2 ≤ 81 * size w := by
        rw [← norm_eq h neg]
        have t : (∑ i ∈ endpoints A, (action A w i)^2) ≤ size (action A w) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
        rw [sum_congr rfl (fun i hi => endpoint_norm h xy dxy hi),sum_const,nsmul_eq_mul] at t
        exact t
      have pos : 0 < size w := by
        have r := card_pos.mpr (show (ones A x).Nonempty from ⟨y,ey⟩)
        rw [red_count h nx] at lb
        omega
      have t : ((endpoints A).card : ℤ) * size w ≤ 81 := by
        apply le_of_mul_le_mul_right _ pos
        rw [mul_assoc,← sq]; exact ub
      linarith only [t,mul_le_mul_of_nonneg_left lb (Nat.cast_nonneg (α:=ℤ) (endpoints A).card)]
    · rw [red_count h nx,not_nonempty_iff_eq_empty.mp eo]; norm_num
  · rw [not_nonempty_iff_eq_empty.mp ex]; norm_num

end LeapsInBounds.Proofs.BookRamsey520
