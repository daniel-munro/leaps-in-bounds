module

public import LeapsInBounds.Statements.BinaryCode
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace LeapsInBounds.BinaryCode

theorem UpperBound.mono {n d k l : ℕ} (h : UpperBound n d k) (hkl : k ≤ l) :
    UpperBound n d l :=
  fun C hC => (h C hC).trans hkl

theorem IsCode.anti_d {n d₁ d₂ : ℕ} {C : Finset (Fin n → Fin 2)}
    (hd : d₁ ≤ d₂) (hC : IsCode d₂ C) : IsCode d₁ C :=
  fun x hx y hy hxy => hd.trans (hC x hx y hy hxy)

lemma fin2_eq_zero_or_one (b : Fin 2) : b = 0 ∨ b = 1 := by
  rcases b with ⟨_ | _ | _, hlt⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-- Restrict a codeword of length `n + 1` to its last `n` coordinates (`Fin.tail`). -/
def tailWord {n : ℕ} (x : Fin (n + 1) → Fin 2) : Fin n → Fin 2 :=
  fun i => x i.succ

/-- Shorten a code `C ⊆ {0,1}^{n+1}` at coordinate `0` with prescribed bit `b ∈ Fin 2`,
projecting onto the remaining `n` coordinates. -/
noncomputable def shortenZero {n : ℕ} (C : Finset (Fin (n + 1) → Fin 2)) (b : Fin 2) :
    Finset (Fin n → Fin 2) :=
  (C.filter (fun x => x 0 = b)).image tailWord

lemma tailWord_injOn_fiber {n : ℕ} (b : Fin 2) :
    ∀ x y : Fin (n + 1) → Fin 2, x 0 = b → y 0 = b → tailWord x = tailWord y → x = y := by
  intro x y hx hy htail
  funext i
  refine Fin.cases ?_ ?_ i
  · rw [hx, hy]
  · intro j
    exact congr_fun htail j

lemma hammingDist_eq_of_eq_zero_coord {n : ℕ} {x y : Fin (n + 1) → Fin 2}
    (h0 : x 0 = y 0) :
    hammingDist x y = hammingDist (tailWord x) (tailWord y) := by
  unfold hammingDist tailWord
  rw [← Finset.card_image_of_injective _ (Fin.succ_injective n)]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · refine Fin.cases ?_ ?_ i
    · intro hne
      exact absurd h0 hne
    · intro j hne
      exact ⟨j, hne, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact hj

lemma isCode_shortenZero {n d : ℕ} {C : Finset (Fin (n + 1) → Fin 2)}
    (hC : IsCode d C) (b : Fin 2) :
    IsCode d (shortenZero C b) := by
  intro u hu v hv huv
  rcases Finset.mem_image.mp hu with ⟨x, hxF, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨y, hyF, rfl⟩
  rw [Finset.mem_filter] at hxF hyF
  have hxy : x ≠ y := by
    intro h_eq
    exact huv (congr_arg tailWord h_eq)
  have hd : d ≤ hammingDist x y := hC x hxF.1 y hyF.1 hxy
  rwa [hammingDist_eq_of_eq_zero_coord (hxF.2.trans hyF.2.symm)] at hd

lemma card_shortenZero {n : ℕ} (C : Finset (Fin (n + 1) → Fin 2)) (b : Fin 2) :
    (shortenZero C b).card = (C.filter (fun x => x 0 = b)).card := by
  unfold shortenZero
  apply Finset.card_image_of_injOn
  intro x hx y hy h_eq
  rw [Finset.mem_coe, Finset.mem_filter] at hx hy
  exact tailWord_injOn_fiber b x y hx.2 hy.2 h_eq

/-- Classical shortening inequality: `A(n + 1, d) ≤ 2 * A(n, d)`. -/
theorem upperBound_succ_of_upperBound {n d k : ℕ} (h : UpperBound n d k) :
    UpperBound (n + 1) d (2 * k) := by
  intro C hC
  have h0 : (shortenZero C 0).card ≤ k := h _ (isCode_shortenZero hC 0)
  have h1 : (shortenZero C 1).card ≤ k := h _ (isCode_shortenZero hC 1)
  rw [card_shortenZero] at h0 h1
  have hpart : C.card =
      (C.filter (fun x => x 0 = 0)).card + (C.filter (fun x => x 0 = 1)).card := by
    have hdisj : Disjoint (C.filter (fun x => x 0 = 0)) (C.filter (fun x => x 0 = 1)) := by
      rw [Finset.disjoint_filter]
      intro x _ hx0 hx1
      rw [hx0] at hx1
      exact Fin.zero_ne_one hx1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      rcases fin2_eq_zero_or_one (x 0) with h_z | h_o
      · exact Or.inl ⟨hx, h_z⟩
      · exact Or.inr ⟨hx, h_o⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  omega

/-- Iterated shortening inequality: `A(n + s, d) ≤ 2^s * A(n, d)`. -/
theorem upperBound_add_of_upperBound {n d k : ℕ} (s : ℕ) (h : UpperBound n d k) :
    UpperBound (n + s) d (2 ^ s * k) := by
  induction s with
  | zero =>
    simpa using h
  | succ s ih =>
    have hstep := upperBound_succ_of_upperBound ih
    have hn : n + (s + 1) = n + s + 1 := by omega
    have hk : 2 ^ (s + 1) * k = 2 * (2 ^ s * k) := by ring
    rw [hn, hk]
    exact hstep

end LeapsInBounds.BinaryCode
