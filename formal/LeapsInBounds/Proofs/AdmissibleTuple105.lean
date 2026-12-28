module

public import LeapsInBounds.Statements.AdmissibleTuple
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Finset.Max
import Mathlib.Data.ZMod.Basic

/-!
# Why Maynard’s admissible 105-tuple needs diameter 600

Move the least element to zero. For each prime the resulting set misses
some *nonzero* residue. Keep a superset of the possible positions and try
each such missing class in turn. Stop a branch as soon as the superset
has fewer than 105 points. Primes up to 53 suffice.

A position `i` is stored at bit `10 * i`. Bitwise AND intersects sets.
Since `2 ^ 10 ≡ 1 [MOD 1023]`, a single remainder counts all the occupied
positions in any interval of fewer than 1023 integers. The kernel checks
both these facts as well as the finite searches.
-/

namespace LeapsInBounds.Proofs.AdmissibleTuple105

open LeapsInBounds.AdmissibleTuple Finset

private def bits (s : Finset ℕ) : ℕ := ∑ i ∈ s, 2 ^ (10 * i)

/-- Geometric series marking every p-th position. -/
private def lanes (p j : ℕ) : ℕ :=
  (2 ^ (10 * (p * j)) - 1) / (2 ^ (10 * p) - 1)

/-- Strike out the positions congruent to `r + 1` in full periods covering `[0,d)`. -/
private def keep (d p r : ℕ) : ℕ :=
  let j := d / p + 1
  let all := lanes 1 (p * j)
  let strip := lanes p j
  all - 2 ^ (10 * (r + 1)) * strip

private def row (d p : ℕ) : List ℕ := (List.range (p - 1)).map (keep d p)

/-- All branches die before exhausting the primes. -/
private def ruledOut (k : ℕ) : List (List ℕ) → ℕ → Bool
  | [], _ => false
  | m :: ms, x => m.all fun b ↦
    let y := x &&& b
    Nat.blt (y % 1023) k || ruledOut k ms y

private theorem bits_test (s : Finset ℕ) (j : ℕ) :
    (bits s).testBit j = true ↔ ∃ i ∈ s, 10 * i = j := by
  have hi : Function.Injective (fun n : ℕ ↦ 10 * n) := by
    intro a b h
    dsimp at h
    omega
  have he : (bits s).bitIndices.toFinset = s.image (10 * ·) := by
    unfold bits
    have h := Finset.toFinset_bitIndices_sum_two_pow (s.image (10 * ·))
    rw [sum_image hi.injOn] at h
    exact h
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, he, mem_image]

private theorem bits_inter (s t : Finset ℕ) :
    bits s &&& bits t = bits (s ∩ t) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Bool.eq_iff_iff, Nat.testBit_and, Bool.and_eq_true, bits_test, bits_test, bits_test]
  constructor
  · rintro ⟨⟨x, hx, he⟩, ⟨y, hy, hf⟩⟩
    have : y = x := by omega
    exact ⟨x, mem_inter.mpr ⟨hx, this ▸ hy⟩, he⟩
  · rintro ⟨x, hx, he⟩
    exact ⟨⟨x, (mem_inter.mp hx).1, he⟩, ⟨x, (mem_inter.mp hx).2, he⟩⟩

private theorem bits_mod (s : Finset ℕ) (hs : #s < 1023) : bits s % 1023 = #s := by
  have h (t : Finset ℕ) : bits t ≡ #t [MOD 1023] := by
    induction t using Finset.induction_on with
    | empty => simp [bits, Nat.ModEq]
    | @insert a t ha ih =>
      have hp : (2 : ℕ) ^ (10 * a) ≡ 1 [MOD 1023] := by
        rw [pow_mul]
        simpa using (show (2 : ℕ) ^ 10 ≡ 1 [MOD 1023] by decide).pow a
      unfold bits at *
      rw [sum_insert ha, card_insert_of_notMem ha, Nat.add_comm #t 1]
      exact hp.add ih
  exact Eq.trans (h s) (Nat.mod_eq_of_lt hs)

private theorem lanes_eq {p : ℕ} (hp : 0 < p) (j : ℕ) :
    lanes p j = ∑ i ∈ range j, 2 ^ (10 * (p * i)) := by
  have h : 1 < (2 : ℕ) ^ (10 * p) := one_lt_pow₀ (by decide) (by omega)
  simp only [lanes, ← Nat.mul_assoc, pow_mul]
  rw [pow_mul] at h
  rw [← geom_sum_mul_of_one_le h.le]
  exact Nat.mul_div_cancel _ (Nat.sub_pos_of_lt h)

private theorem lanes_one (n : ℕ) : lanes 1 n = bits (range n) := by
  simp only [lanes_eq (by decide : 0 < 1), one_mul, bits]

private theorem keep_eq {p a : ℕ} (hp : 0 < p) (ha : a < p) (d r : ℕ)
    (hr : r + 1 = a) :
    keep d p r = bits (range (p * (d / p + 1)) \
      (range (d / p + 1)).image fun i ↦ a + p * i) := by
  let j := d / p + 1
  let U := (range j).image fun i ↦ a + p * i
  have hu : U ⊆ range (p * j) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have h := Nat.mul_le_mul_left p (mem_range.mp hi)
    rw [Nat.mul_succ] at h
    exact mem_range.mpr (by omega)
  have hu' : bits U = 2 ^ (10 * a) * lanes p j := by
    have hi : Function.Injective (fun i : ℕ ↦ a + p * i) := by
      intro i l h
      exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel h)
    unfold bits U
    rw [sum_image hi.injOn, lanes_eq hp, Finset.mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [Nat.mul_add, pow_add]
  have hs : bits (range (p * j) \ U) + bits U = bits (range (p * j)) := sum_sdiff hu
  change lanes 1 (p * j) - 2 ^ (10 * (r + 1)) * lanes p j = bits (range (p * j) \ U)
  rw [hr, ← hu', lanes_one, ← hs, Nat.add_sub_cancel]

private theorem has_branch {H : Finset ℕ} (ha : IsAdmissible H) (hz : 0 ∈ H)
    {n p : ℕ} (hH : H ⊆ range n) (hp : p.Prime) :
    ∃ T : Finset ℕ, H ⊆ T ∧ bits T ∈ row n p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨a, h⟩ := ha p hp
  have h₁ : a.val < p := a.val_lt
  have h₂ : a.val ≠ 0 := by
    intro he
    apply h 0 hz
    rw [← ZMod.natCast_zmod_val a, he]
  let U := (range (n / p + 1)).image fun i ↦ a.val + p * i
  refine ⟨range (p * (n / p + 1)) \ U, fun i hi ↦ mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩
  · have h₃ := Nat.mod_add_div n p
    have h₄ := Nat.mod_lt n hp.pos
    have := mem_range.mp (hH hi)
    rw [Nat.mul_succ]
    exact mem_range.mpr (by omega)
  · intro hh
    obtain ⟨l, _, he⟩ := mem_image.mp hh
    apply h i hi
    rw [← he, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val]
  · apply List.mem_map.mpr
    exact ⟨a.val - 1, List.mem_range.mpr (by omega), keep_eq hp.pos h₁ _ _ (by omega)⟩

private theorem cannot_rule_out {k n : ℕ} {H : Finset ℕ} (ha : IsAdmissible H)
    (hz : 0 ∈ H) (hk : k ≤ #H) (hd : n < 1023) (ps : List ℕ)
    (hp : ∀ p ∈ ps, Nat.Prime p) {S : Finset ℕ} (hH : H ⊆ S) (hs : S ⊆ range n) :
    ruledOut k (ps.map (row n)) (bits S) ≠ true := by
  induction ps generalizing S with
  | nil => simp [ruledOut]
  | cons p ps ih =>
    have hps : ∀ q ∈ ps, Nat.Prime q := fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)
    rw [List.map_cons, ruledOut]
    intro h
    obtain ⟨U, hu, hm⟩ := has_branch ha hz (hH.trans hs) (hp p (by simp))
    have hsub : H ⊆ S ∩ U := subset_inter hH hu
    have hr : S ∩ U ⊆ range n := inter_subset_left.trans hs
    have hc : #(S ∩ U) < 1023 := (card_le_card hr).trans_lt (by simpa using hd)
    have he := List.all_eq_true.mp h (bits U) hm
    simp only [bits_inter, bits_mod _ hc, Bool.or_eq_true, Nat.blt_eq] at he
    exact he.elim (not_lt.mpr (hk.trans (card_le_card hsub))) (ih hps hsub hr)

private theorem translate {s : Finset ℕ} (hs : IsAdmissible s)
    (a : ℕ) (hle : ∀ x ∈ s, a ≤ x) : IsAdmissible (s.image (· - a)) := by
  intro p hp
  obtain ⟨r, hr⟩ := hs p hp
  refine ⟨r - a, fun u hu he ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  rw [Nat.cast_sub (hle x hx)] at he
  exact hr x hx (sub_left_inj.mp he)

private theorem lower {k d : ℕ} (hk : 0 < k) (hd : d < 1023)
    (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p)
    (hcheck : ruledOut k (ps.map (row d)) (lanes 1 d) = true) :
    LowerBound k d := by
  intro s hcard ha
  have hne := card_pos.mp (by omega : 0 < #s)
  let a := s.min' hne
  let H := s.image (· - a)
  have hle : ∀ x ∈ s, a ≤ x := fun x hx ↦ min'_le _ x hx
  have he : H.image (· + a) = s := by
    rw [show H = s.image (· - a) from rfl, image_image]
    exact (image_congr (g := fun x ↦ x)
      (fun x hx ↦ Nat.sub_add_cancel (hle x hx))).trans image_id'
  have hG : k ≤ #H := by
    rw [← hcard, ← he]
    exact card_image_le
  have hz : 0 ∈ H := mem_image.mpr ⟨a, min'_mem _ _, Nat.sub_self _⟩
  refine ⟨a, min'_mem _ _, ?_⟩
  by_contra! h
  have hb : H ⊆ range d := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (h y hy)
  rw [lanes_one] at hcheck
  exact cannot_rule_out (translate ha a hle) hz hG hd ps hp hb (Subset.refl _) hcheck

private theorem step {ps : List ℕ} {p x : ℕ} (h : ∀ r < p - 1,
    ruledOut 105 (ps.map (row 600)) (x &&& keep 600 p r) = true) :
    ruledOut 105 ((p :: ps).map (row 600)) x = true := by
  rw [List.map_cons, ruledOut]
  refine List.all_eq_true.mpr fun b hb ↦ ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
  rw [Bool.or_eq_true]
  exact Or.inr (h r (List.mem_range.mp hr))

private def finish (i j l : ℕ) : Bool :=
  ruledOut 105 ([11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53].map (row 600))
    (lanes 1 600 &&& keep 600 2 0 &&& keep 600 3 i &&& keep 600 5 j &&& keep 600 7 l)

set_option maxHeartbeats 4000000 in
/-- The first four primes split the finite computation into 48 checks.
Each `decide +kernel` below treats one fixed triple of missing residues. -/
private theorem checked (i j l : ℕ) (hi : i < 2) (hj : j < 4) (hl : l < 6) :
    finish i j l = true := by
  have ha : i = 0 ∨ i = 1 := by omega
  have hb : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  have hc : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by omega
  rcases ha with rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

/-- An admissible 105-tuple cannot fit inside any 600 consecutive integers. -/
public theorem lower105 : LowerBound 105 600 := by
  refine lower (by decide) (by decide)
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] (by decide +kernel) ?_
  apply step
  intro r hr
  have he : r = 0 := by omega
  subst r
  apply step
  intro i hi
  apply step
  intro j hj
  apply step
  intro l hl
  exact checked i j l hi hj hl

end LeapsInBounds.Proofs.AdmissibleTuple105
