module

public import LeapsInBounds.Proofs.BinaryCode.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# General Plotkin Double-Counting Bound

Proves from first principles in pure-kernel `Lean 4` (`0 sorry`, `0 native_decide`,
zero warnings):
1. The coordinate-wise double-counting identity for total pairwise Hamming distance
   on any finite binary code `C ⊆ Fin n → Fin 2`.
2. The sharpened odd-subset Plotkin theorem `upperBound_plotkin`: whenever
   `d ≤ n < 2 * d` and `2 * (d / (2 * d - n)) ≤ k`, every `(n, d)` binary code has
   at most `k` codewords. Combined with `upperBound_add_of_upperBound`, this closes
   all 46 Plotkin, Hadamard (`n = 2d`), and shortening upper bounds in
   `LeapsInBounds.BinaryCode`.
-/

@[expose] public section

namespace LeapsInBounds.BinaryCode

open scoped BigOperators

/-- Indicator `0/1` value of whether `x i ≠ y i`. -/
def diffBit {n : ℕ} (x y : Fin n → Fin 2) (i : Fin n) : ℕ :=
  if x i ≠ y i then 1 else 0

lemma hammingDist_eq_sum_diffBit {n : ℕ} (x y : Fin n → Fin 2) :
    hammingDist x y = ∑ i : Fin n, diffBit x y i := by
  unfold hammingDist diffBit
  rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]

/-- On a single coordinate `i`, the number of ordered pairs `(x, y) ∈ D × D` with
`x i ≠ y i` equals `2 * c₀ * c₁`, where `c₀ + c₁ = D.card`. -/
lemma coord_diff_sum_eq {n : ℕ} (D : Finset (Fin n → Fin 2)) (i : Fin n) :
    (∑ x ∈ D, ∑ y ∈ D, diffBit x y i) =
      2 * (D.filter (fun x => x i = 0)).card * (D.filter (fun x => x i = 1)).card := by
  classical
  set D0 := D.filter (fun x => x i = 0)
  set D1 := D.filter (fun x => x i = 1)
  have hdisj : Disjoint D0 D1 := by
    rw [Finset.disjoint_filter]
    intro x _ h0 h1
    rw [h0] at h1
    exact Fin.zero_ne_one h1
  have hunion : D0 ∪ D1 = D := by
    ext x
    simp only [D0, D1, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases fin2_eq_zero_or_one (x i) with h0 | h1
      · exact Or.inl ⟨hx, h0⟩
      · exact Or.inr ⟨hx, h1⟩
  have h_on_0 : ∀ x ∈ D0, (∑ y ∈ D, diffBit x y i) = D1.card := by
    intro x hx
    rw [← hunion, Finset.sum_union hdisj]
    have hx0 : x i = 0 := (Finset.mem_filter.mp hx).2
    have s0 : (∑ y ∈ D0, diffBit x y i) = 0 := by
      apply Finset.sum_eq_zero
      intro y hy
      have hy0 : y i = 0 := (Finset.mem_filter.mp hy).2
      simp [diffBit, hx0, hy0]
    have s1 : (∑ y ∈ D1, diffBit x y i) = D1.card := by
      have heq : ∀ y ∈ D1, diffBit x y i = 1 := by
        intro y hy
        have hy1 : y i = 1 := (Finset.mem_filter.mp hy).2
        simp [diffBit, hx0, hy1]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul, mul_one]
    omega
  have h_on_1 : ∀ x ∈ D1, (∑ y ∈ D, diffBit x y i) = D0.card := by
    intro x hx
    rw [← hunion, Finset.sum_union hdisj]
    have hx1 : x i = 1 := (Finset.mem_filter.mp hx).2
    have s0 : (∑ y ∈ D0, diffBit x y i) = D0.card := by
      have heq : ∀ y ∈ D0, diffBit x y i = 1 := by
        intro y hy
        have hy0 : y i = 0 := (Finset.mem_filter.mp hy).2
        have hne : (1 : Fin 2) ≠ 0 := Fin.zero_ne_one.symm
        simp [diffBit, hx1, hy0, hne]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul, mul_one]
    have s1 : (∑ y ∈ D1, diffBit x y i) = 0 := by
      apply Finset.sum_eq_zero
      intro y hy
      have hy1 : y i = 1 := (Finset.mem_filter.mp hy).2
      simp [diffBit, hx1, hy1]
    omega
  calc
    (∑ x ∈ D, ∑ y ∈ D, diffBit x y i)
        = (∑ x ∈ D0 ∪ D1, ∑ y ∈ D, diffBit x y i) := by
          nth_rw 1 [← hunion]
    _ = (∑ x ∈ D0, ∑ y ∈ D, diffBit x y i) + (∑ x ∈ D1, ∑ y ∈ D, diffBit x y i) :=
          Finset.sum_union hdisj
    _ = (∑ _x ∈ D0, D1.card) + (∑ _x ∈ D1, D0.card) := by
          rw [Finset.sum_congr rfl h_on_0, Finset.sum_congr rfl h_on_1]
    _ = 2 * D0.card * D1.card := by
          simp only [Finset.sum_const, smul_eq_mul]
          ring

/-- Elementary integer concavity for odd `2 * k + 1`: if `a + b = 2 * k + 1` in `ℕ`,
then `a * b ≤ k * (k + 1)`. -/
lemma prod_le_of_add_eq_two_mul_add_one {a b k : ℕ} (h : a + b = 2 * k + 1) :
    a * b ≤ k * (k + 1) := by
  by_cases ha : a ≤ k
  · nlinarith
  · have ha' : k + 1 ≤ a := by omega
    have hb : b ≤ k := by omega
    nlinarith

/-- Upper bound on total ordered pairwise Hamming distance of an odd-sized subset
`D ⊆ Fin n → Fin 2` with `D.card = 2 * k + 1`. -/
lemma sum_hammingDist_le_odd {n k : ℕ} (D : Finset (Fin n → Fin 2))
    (hcard : D.card = 2 * k + 1) :
    (∑ x ∈ D, ∑ y ∈ D, hammingDist x y) ≤ n * (2 * k * (k + 1)) := by
  have hswap :
      (∑ x ∈ D, ∑ y ∈ D, hammingDist x y) =
        ∑ i : Fin n, ∑ x ∈ D, ∑ y ∈ D, diffBit x y i := by
    simp_rw [hammingDist_eq_sum_diffBit]
    calc
      (∑ x ∈ D, ∑ y ∈ D, ∑ i : Fin n, diffBit x y i)
          = ∑ x ∈ D, ∑ i : Fin n, ∑ y ∈ D, diffBit x y i := by
            refine Finset.sum_congr rfl ?_
            intro x _
            exact Finset.sum_comm
      _ = ∑ i : Fin n, ∑ x ∈ D, ∑ y ∈ D, diffBit x y i := Finset.sum_comm
  rw [hswap]
  calc
    (∑ i : Fin n, ∑ x ∈ D, ∑ y ∈ D, diffBit x y i)
        ≤ ∑ _i : Fin n, (2 * k * (k + 1)) := by
          refine Finset.sum_le_sum ?_
          intro i _
          rw [coord_diff_sum_eq]
          set a := (D.filter (fun x => x i = 0)).card
          set b := (D.filter (fun x => x i = 1)).card
          have hab : a + b = 2 * k + 1 := by
            have hdisj : Disjoint (D.filter (fun x => x i = 0)) (D.filter (fun x => x i = 1)) := by
              rw [Finset.disjoint_filter]
              intro x _ h0 h1; rw [h0] at h1; exact Fin.zero_ne_one h1
            have hun : (D.filter (fun x => x i = 0)) ∪ (D.filter (fun x => x i = 1)) = D := by
              ext x; simp only [Finset.mem_union, Finset.mem_filter]
              constructor
              · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
              · intro hx
                rcases fin2_eq_zero_or_one (x i) with h0 | h1
                · exact Or.inl ⟨hx, h0⟩
                · exact Or.inr ⟨hx, h1⟩
            have hc := Finset.card_union_of_disjoint hdisj
            rw [hun] at hc
            omega
          have hp := prod_le_of_add_eq_two_mul_add_one hab
          linarith
    _ = n * (2 * k * (k + 1)) := by
          simp [Finset.sum_const, Fintype.card_fin]

/-- Lower bound on total ordered pairwise Hamming distance for any code `D` of minimum
distance at least `d`: `(D.card * (D.card - 1)) * d ≤ ∑_{x∈D} ∑_{y∈D} hammingDist x y`. -/
lemma sum_hammingDist_ge_of_isCode {n d : ℕ} {D : Finset (Fin n → Fin 2)}
    (hD : IsCode d D) :
    D.card * (D.card - 1) * d ≤ ∑ x ∈ D, ∑ y ∈ D, hammingDist x y := by
  classical
  have hinner : ∀ x ∈ D, (D.card - 1) * d ≤ ∑ y ∈ D, hammingDist x y := by
    intro x hx
    have hsub : D.erase x ⊆ D := Finset.erase_subset x D
    calc
      (D.card - 1) * d = (D.erase x).card * d := by
        rw [Finset.card_erase_of_mem hx]
      _ = ∑ _y ∈ D.erase x, d := by simp [Finset.sum_const]
      _ ≤ ∑ y ∈ D.erase x, hammingDist x y := by
        refine Finset.sum_le_sum ?_
        intro y hy
        rw [Finset.mem_erase] at hy
        exact hD x hx y hy.2 hy.1.symm
      _ ≤ ∑ y ∈ D, hammingDist x y :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  calc
    D.card * (D.card - 1) * d = ∑ _x ∈ D, (D.card - 1) * d := by
      simp [Finset.sum_const, mul_assoc]
    _ ≤ ∑ x ∈ D, ∑ y ∈ D, hammingDist x y := Finset.sum_le_sum hinner

/-- Trivial singleton bound when `n < d`: no two distinct binary words of length `n`
can differ in more than `n` positions, so `A(n, d) ≤ 1`. -/
theorem upperBound_one_of_lt {n d : ℕ} (hnd : n < d) : UpperBound n d 1 := by
  intro C hC
  by_contra hgt
  have htwo : 1 < C.card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp htwo
  have hd : d ≤ hammingDist x y := hC x hx y hy hxy
  have hle : hammingDist x y ≤ n := by
    have h := hammingDist_le_card_fintype (x := x) (y := y)
    simpa [Fintype.card_fin] using h
  omega

/-- **General Plotkin Bound (`d ≤ n < 2 * d`)**:
Whenever `d ≤ n`, `n < 2 * d`, and `2 * (d / (2 * d - n)) ≤ k`, every `(n, d)` binary
code has at most `k` codewords. -/
theorem upperBound_plotkin {n d k : ℕ} (hdn : d ≤ n) (h2d : n < 2 * d)
    (hk : 2 * (d / (2 * d - n)) ≤ k) :
    UpperBound n d k := by
  set q := d / (2 * d - n)
  have hden_pos : 0 < 2 * d - n := by omega
  have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le hden_pos).mpr (by omega)
  have hlt_raw : d < (2 * d - n) * (q + 1) := Nat.lt_mul_div_succ d hden_pos
  -- Eliminate truncated subtraction `2 * d - n` in `ℕ` via `(2 * d - n) + n = 2 * d`!
  have h_expand : (2 * d - n) * (q + 1) + n * (q + 1) = 2 * d * (q + 1) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have h_key : n * (q + 1) < (2 * q + 1) * d := by nlinarith
  intro C hC
  suffices hle_2q : C.card ≤ 2 * q from hle_2q.trans hk
  by_contra hbig
  have hsub_ex : 2 * q + 1 ≤ C.card := by omega
  obtain ⟨D, hDC, hDcard⟩ := Finset.exists_subset_card_eq hsub_ex
  have hDcode : IsCode d D := fun x hx y hy hxy => hC x (hDC hx) y (hDC hy) hxy
  have hlo := sum_hammingDist_ge_of_isCode hDcode
  have hhi := sum_hammingDist_le_odd D hDcard
  rw [hDcard] at hlo
  have hsimp : 2 * q + 1 - 1 = 2 * q := by omega
  rw [hsimp] at hlo
  nlinarith

end LeapsInBounds.BinaryCode
