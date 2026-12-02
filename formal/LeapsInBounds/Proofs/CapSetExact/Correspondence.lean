import LeapsInBounds.Proofs.CapSetExact.CapMask
import LeapsInBounds.Statements.CapSet
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

namespace LeapsInBounds.Proofs.CapSetExact.Internal
open LeapsInBounds.Proofs.CapSetExact.CapMask LeapsInBounds.CapSet

abbrev Point (n : ℕ) := Fin n → ZMod 3

/-- Encode the coordinates with the first coordinate at the least significant trit. -/
def index {n : ℕ} : Point n ≃ Fin (3 ^ n) := finFunctionFinEquiv

/-- Reading a trit at an encoded index recovers the original coordinate. -/
theorem coord_index {n} (p : Point n) (k : Fin n) :
    coord (index p) k = (p k).val :=
  congrArg Fin.val (congrFun (index.symm_apply_apply p) k)

/-- The seam's left fold sums the trits with the same positional weights as the equivalence. -/
theorem ofCoords_sum (n : ℕ) (f : ℕ → ℕ) :
    ofCoords n f = ∑ k : Fin n, f k % 3 * 3 ^ (k : ℕ) := by
  induction n with
  | zero => simp [ofCoords]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simpa [ofCoords, List.range_succ] using
      congrArg (· + f n % 3 * 3 ^ n) ih

/-- The seam's third point encodes precisely the additive completion on the board. -/
theorem third_index {n} (p q : Point n) :
    third n (index p) (index q) = index (-(p + q)) := by
  rw [third, ofCoords_sum]
  change _ = ∑ k : Fin n, ((-(p+q)) k).val * 3^(k : ℕ)
  apply Finset.sum_congr rfl
  intro k _
  rw [coord_index, coord_index]
  have digit : ∀ a b : ZMod 3, (6 - a.val - b.val) % 3 = (-(a + b)).val := by decide
  rw [digit]
  rfl

/-- Every board set described by a mask consists of the points whose encoded bits are set. -/
def points (n m : ℕ) : Finset (Point n) := Finset.univ.filter fun p => mem m (index p)

@[simp] theorem mem_points {n m} (p : Point n) : p ∈ points n m ↔ mem m (index p) := by
  simp [points]

/-- Counting set bits in range counts the board points, including when higher bits are set. -/
theorem card_points (n m) : (points n m).card = card n m := by
  let t := (Finset.range (3 ^ n)).filter fun i => mem m i
  have hc : t.card = card n m := by
    rfl
  rw [← hc]
  apply Finset.card_bij (fun p _ => (index p).val)
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (index p).isLt, (mem_points p).mp hp⟩
  · intro p _ q _ h
    exact index.injective (Fin.ext h)
  · intro i hi
    obtain ⟨hlt, hb⟩ := Finset.mem_filter.mp hi
    let j : Fin (3 ^ n) := ⟨i, Finset.mem_range.mp hlt⟩
    refine ⟨index.symm j, (mem_points _).mpr ?_, ?_⟩
    · simpa [j] using hb
    · simp [j]

/-- A cap has no pair of distinct points whose additive completion also belongs to it. -/
theorem cap_iff_completion {n} (s : Finset (Point n)) :
    IsCap s ↔ ∀ p ∈ s, ∀ q ∈ s, p ≠ q → -(p + q) ∉ s := by
  have diag : ∀ a b : ZMod 3, a = -(a+b) → a = b := by decide
  constructor
  · intro h p hp q hq hne hr
    apply h p hp q hq _ hr hne
    · intro he
      exact hne (funext fun k => diag _ _ (congrFun he k))
    · intro he
      apply hne.symm
      exact funext fun k => diag _ _ (by simpa [add_comm] using congrFun he k)
    · exact add_neg_cancel _
  · intro h p hp q hq r hr hne _ _ hz
    exact h p hp q hq hne ((eq_neg_of_add_eq_zero_right hz) ▸ hr)

/-- Testing the smaller index second enumerates precisely the unordered pairs. -/
private theorem mask_iff_ordered {n m} :
    isCap n m = true ↔ ∀ x < 3^n, ∀ y < x,
      mem m x → mem m y → mem m (third n x y) = false := by
  simp [isCap]
  grind

/-- The executable cap test and the board's ternary relation agree for every mask. -/
theorem isCap_points (n m) : isCap n m = true ↔ IsCap (points n m) := by
  rw [cap_iff_completion, mask_iff_ordered]
  constructor
  · intro h p hp q hq hne hr
    have ordered (a b : Point n) (hab : index b < index a)
        (ha : a ∈ points n m) (hb : b ∈ points n m) : -(a+b) ∉ points n m := by
      have hh := h _ (index a).isLt _ hab ((mem_points _).mp ha) ((mem_points _).mp hb)
      simpa [third_index] using hh
    rcases lt_or_gt_of_ne (index.injective.ne hne) with hlt | hgt
    · exact ordered q p hlt hq hp (by simpa [add_comm] using hr)
    · exact ordered p q hgt hp hq hr
  · intro h x hx y hy bx by'
    let i : Fin (3^n) := ⟨x, hx⟩
    let j : Fin (3^n) := ⟨y, hy.trans hx⟩
    have hn : index.symm i ≠ index.symm j := by
      apply index.symm.injective.ne
      exact ne_of_gt (show j < i from hy)
    have hh := h (index.symm i) (by simpa [i] using bx) (index.symm j)
      (by simpa [j] using by') hn
    rw [mem_points, ← third_index] at hh
    simpa [i, j] using hh

/-- Every board set has a representative mask with exactly the specified number of bits available. -/
theorem exists_mask {n} (s : Finset (Point n)) :
    ∃ m : Fin (2^(3^n)), points n m = s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by ext; simp [mem]⟩
  | insert p s _ ih =>
    obtain ⟨m, rfl⟩ := ih
    refine ⟨⟨(m.val ||| 2^(index p).val) % 2^(3^n), Nat.mod_lt _ (Nat.two_pow_pos _)⟩, ?_⟩
    ext q
    simp [mem, Nat.testBit_or, Nat.testBit_two_pow, (index q).isLt, Fin.val_inj]
    grind

/-- A verified witness gives a lower bound on the board. -/
theorem lower_of_mask {n m k} (h : isCap n m = true) (hc : k ≤ card n m) : LowerBound n k :=
  ⟨points n m, (isCap_points n m).mp h, (card_points n m).symm ▸ hc⟩

/-- A verified bound on all in-range masks gives an upper bound on the board. -/
theorem upper_of_masks {n k} (h : ∀ m : Fin (2^(3^n)), isCap n m → card n m ≤ k) :
    UpperBound n k := by
  intro s hs
  obtain ⟨m, rfl⟩ := exists_mask s
  rw [card_points]
  exact h m ((isCap_points n m).mpr hs)

end LeapsInBounds.Proofs.CapSetExact.Internal
