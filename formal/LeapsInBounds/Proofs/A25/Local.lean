import LeapsInBounds.Proofs.A25.Columns

namespace A25
open Finset
open scoped BigOperators
set_option maxHeartbeats 5000000

/-- Two arms of distance at least 20 cannot occur at one center. -/
theorem no_two_far {m : ℕ} {x : Code m} (g : Good x) {i j k : Fin m}
    (_hij : i ≠ j) (_hik : i ≠ k) (hjk : j ≠ k)
    (hj : 20 ≤ D x i j) (hk : 20 ≤ D x i k) : False := by
  have p := perimeter x i j k
  have q := (g j k hjk).1
  omega

theorem far20_neighbor {m : ℕ} {x : Code m} (g : Good x) {i j v : Fin m}
    (hij : i ≠ j) (hiv : i ≠ v) (hjv : j ≠ v)
    (hj : 20 ≤ D x i j) : D x i v ≤ 18 := by
  by_contra h
  have hv : 20 ≤ D x i v := by
    have he := (g i v hiv).2
    omega
  exact no_two_far g hij hiv hjv hj hv

def same {m : ℕ} (x : Code m) (i j : Fin m) : Finset J :=
  univ.filter fun k => x i k = x j k

lemma same_size {m : ℕ} (x : Code m) (i j : Fin m) :
    ((same x i j).card : ℤ) = 25-D x i j := by
  have h (a b : Bool) : (if a=b then (1:ℤ) else 0) = 1-bit (a ^^ b) := by
    cases a <;> cases b <;> decide
  unfold same D dist
  rw [← sum_boole]
  simp [h,sum_sub_distrib]

lemma same_card {m : ℕ} (x : Code m) (i j : Fin m) :
    D x i j + (same x i j).card = 25 := by
  have h := same_size x i j
  omega

lemma edge_identity {m : ℕ} (x : Code m) (i j v : Fin m) :
    D x i v + D x j v = D x i j +
      2*(∑ k ∈ same x i j, bit (x i k ^^ x v k)) := by
  unfold D dist same
  rw [sum_filter,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  cases x i k <;> cases x j k <;> cases x v k <;> decide

lemma far24_third {m : ℕ} {x : Code m} (g : Good x) {i j v : Fin m}
    (_hij : i ≠ j) (hiv : i ≠ v) (hjv : j ≠ v) (edge : D x i j = 24) :
    (D x i v = 12 ∨ D x i v = 14) ∧ (D x j v = 12 ∨ D x j v = 14) := by
  let w : ℤ := ∑ k ∈ same x i j, bit (x i k ^^ x v k)
  have w0 : 0 ≤ w := by
    apply sum_nonneg; intro k _; exact (bit_bounds _).1
  have wu : w ≤ 1 := by
    have h := sum_le_sum (s := same x i j) (fun k _ => (bit_bounds (x i k ^^ x v k)).2)
    have hc := same_card x i j
    rw [edge] at hc
    have card1 : (same x i j).card = 1 := by omega
    simpa [w,card1] using h
  have id := edge_identity x i j v
  rw [edge] at id
  have li := (g i v hiv).1
  have lj := (g j v hjv).1
  have hi : D x i v ≤ 14 := by omega
  have hj : D x j v ≤ 14 := by omega
  have ei := lengths g i v hiv
  have ej := lengths g j v hjv
  constructor <;> omega

def Z {m : ℕ} (x : Code m) (i j : Fin m) (a : J) : ℤ :=
  if x i a = x j a then 1 else 0

lemma sizeZ {m : ℕ} (x : Code m) (i j : Fin m) :
    ∑ a, Z x i j a = 25-D x i j := by
  unfold Z
  rw [sum_boole]
  exact same_size _ _ _

lemma meetZ {m : ℕ} (x : Code m) (i j k : Fin m) :
    2*(∑ a, Z x i j a * Z x i k a) = 50-D x i j-D x i k-D x j k := by
  have h (a b c : Bool) : 2*((if a=b then (1:ℤ) else 0) * (if a=c then 1 else 0)) =
      2-bit (a ^^ b)-bit (a ^^ c)-bit (b ^^ c) := by
    cases a <;> cases b <;> cases c <;> decide
  unfold Z
  rw [mul_sum]
  simp only [h,sum_sub_distrib]
  simp [D,dist]

lemma same_meet {m : ℕ} (x : Code m) (i j k : Fin m) :
    2*((same x i j ∩ same x i k).card : ℤ) =
      50-D x i j-D x i k-D x j k := by
  have h : (∑ a, Z x i j a * Z x i k a) =
      ((same x i j ∩ same x i k).card : ℤ) := by
    unfold Z
    have q (a : J) :
        (if x i a = x j a then (1:ℤ) else 0) * (if x i a = x k a then 1 else 0) =
          if x i a = x j a ∧ x i a = x k a then 1 else 0 := by
      by_cases h : x i a = x j a ∧ x i a = x k a
      · rcases h with ⟨h1,h2⟩
        have h3 : x j a = x k a := h1.symm.trans h2
        simp [h1,h3]
      · by_cases h1 : x i a = x j a <;> by_cases h2 : x i a = x k a <;>
          simp_all
    simp_rw [q]
    rw [sum_boole]
    have hs : (univ.filter fun a => x i a = x j a ∧ x i a = x k a) =
        same x i j ∩ same x i k := by
      ext a
      simp [same]
    rw [hs]
  rw [← h]
  exact meetZ x i j k

lemma meet_upper {m : ℕ} {x : Code m} (g : Good x) {i j k : Fin m}
    (hjk : j ≠ k) :
    2*((same x i j ∩ same x i k).card : ℤ) ≤ 38-D x i j-D x i k := by
  have z := same_meet x i j k
  have d := (g j k hjk).1
  omega

lemma meet18 {m : ℕ} {x : Code m} (g : Good x) {i j k : Fin m}
    (hjk : j ≠ k) (hj : D x i j = 18) (hk : D x i k = 18) :
    (same x i j ∩ same x i k).card ≤ 1 := by
  have z := meet_upper g (i:=i) hjk
  rw [hj,hk] at z
  exact_mod_cast (show ((same x i j ∩ same x i k).card:ℤ) ≤ 1 by omega)

lemma meet16 {m : ℕ} {x : Code m} (g : Good x) {i j k : Fin m}
    (hjk : j ≠ k) (hj : D x i j = 16) (hk : D x i k = 16) :
    (same x i j ∩ same x i k).card ≤ 3 := by
  have z := meet_upper g (i:=i) hjk
  rw [hj,hk] at z
  exact_mod_cast (show ((same x i j ∩ same x i k).card:ℤ) ≤ 3 by omega)

end A25
