module

public import LeapsInBounds.Proofs.BookRamseyRow4.SignSum

@[expose] public section

/-!
# Uniform estimate on the squared eigenvalues

Each interval certificate expands the signed difference into nonnegative multiples
of powers of the two distances to the endpoints. All coefficients are integers.
-/

namespace LeapsInBounds.Proofs.BookRamsey520
open LeapsInBounds.Proofs.BookRamseyRow4.Sign
set_option maxHeartbeats 1500000

theorem lower_P (y : ℝ) (ha : 49 ≤ y) (hb : y ≤ 81) :
    (1 - 7/5000) ^ 2 * 65 ≤ y * Pf 65 (2573/5000) (39/100) y ^ 2 := by
  rcases le_or_gt y 73 with h | ha
  · have h1 : 0 ≤ y-49 := by linarith
    have h2 : 0 ≤ 73-y := by linarith
    have eq : 3553445376000000000000 * (y * Pf 65 (2573/5000) (39/100) y ^ 2 - (1 - 7/5000) ^ 2 * 65) =
          8193633214975 * (y-49) ^ 0 * (73-y) ^ 5 +
          1087764847415675 * (y-49) ^ 1 * (73-y) ^ 4 +
          2003746905949750 * (y-49) ^ 2 * (73-y) ^ 3 +
          999060353178550 * (y-49) ^ 3 * (73-y) ^ 2 +
          61644817727675 * (y-49) ^ 4 * (73-y) ^ 1 +
          17038034058175 * (y-49) ^ 5 * (73-y) ^ 0 := by unfold Pf; ring
    have hn : 0 ≤ 3553445376000000000000 * (y * Pf 65 (2573/5000) (39/100) y ^ 2 - (1 - 7/5000) ^ 2 * 65) := by rw [eq]; positivity
    linarith only [hn]
  · have h1 : 0 ≤ y-73 := by linarith
    have h2 : 0 ≤ 81-y := by linarith
    have eq : 14623232000000000000 * (y * Pf 65 (2573/5000) (39/100) y ^ 2 - (1 - 7/5000) ^ 2 * 65) =
          17038034058175 * (y-73) ^ 0 * (81-y) ^ 5 +
          93038621145275 * (y-73) ^ 1 * (81-y) ^ 4 +
          304314302093750 * (y-73) ^ 2 * (81-y) ^ 3 +
          554496912132150 * (y-73) ^ 3 * (81-y) ^ 2 +
          481978972945275 * (y-73) ^ 4 * (81-y) ^ 1 +
          155920376139775 * (y-73) ^ 5 * (81-y) ^ 0 := by unfold Pf; ring
    have hn : 0 ≤ 14623232000000000000 * (y * Pf 65 (2573/5000) (39/100) y ^ 2 - (1 - 7/5000) ^ 2 * 65) := by rw [eq]; positivity
    linarith only [hn]

theorem upper_P (y : ℝ) (ha : 49 ≤ y) (hb : y ≤ 81) :
    y * Pf 65 (2573/5000) (39/100) y ^ 2 ≤ (1 + 7/5000) ^ 2 * 65 := by
  rcases le_or_gt y 59 with h | ha
  · have h1 : 0 ≤ y-49 := by linarith
    have h2 : 0 ≤ 59-y := by linarith
    have eq : 44626562500000000000 * ((1 + 7/5000) ^ 2 * 65 - y * Pf 65 (2573/5000) (39/100) y ^ 2) =
          154247054285025 * (y-49) ^ 0 * (59-y) ^ 5 +
          335069987533125 * (y-49) ^ 1 * (59-y) ^ 4 +
          191103878039750 * (y-49) ^ 2 * (59-y) ^ 3 +
          1740117245750 * (y-49) ^ 3 * (59-y) ^ 2 +
          6306209079625 * (y-49) ^ 4 * (59-y) ^ 1 +
          14466786625525 * (y-49) ^ 5 * (59-y) ^ 0 := by unfold Pf; ring
    have hn : 0 ≤ 44626562500000000000 * ((1 + 7/5000) ^ 2 * 65 - y * Pf 65 (2573/5000) (39/100) y ^ 2) := by rw [eq]; positivity
    linarith only [hn]
  · have h1 : 0 ≤ y-59 := by linarith
    have h2 : 0 ≤ 81-y := by linarith
    have eq : 2299888805500000000000 * ((1 + 7/5000) ^ 2 * 65 - y * Pf 65 (2573/5000) (39/100) y ^ 2) =
          14466786625525 * (y-59) ^ 0 * (81-y) ^ 5 +
          217594926033225 * (y-59) ^ 1 * (81-y) ^ 4 +
          1312238270240950 * (y-59) ^ 2 * (81-y) ^ 3 +
          1934057686916550 * (y-59) ^ 3 * (81-y) ^ 2 +
          851064553123525 * (y-59) ^ 4 * (81-y) ^ 1 +
          6520311360225 * (y-59) ^ 5 * (81-y) ^ 0 := by unfold Pf; ring
    have hn : 0 ≤ 2299888805500000000000 * ((1 + 7/5000) ^ 2 * 65 - y * Pf 65 (2573/5000) (39/100) y ^ 2) := by rw [eq]; positivity
    linarith only [hn]

theorem poly (y : ℝ) (ha : 49 ≤ y) (hb : y ≤ 81) :
    0 < Pf 65 (2573/5000) (39/100) y ∧
    (1 - 7/5000) ^ 2 * 65 ≤ y * Pf 65 (2573/5000) (39/100) y ^ 2 ∧
    y * Pf 65 (2573/5000) (39/100) y ^ 2 ≤ (1 + 7/5000) ^ 2 * 65 := by
  refine ⟨?_, lower_P y ha hb, upper_P y ha hb⟩
  unfold Pf
  linarith [sq_nonneg ((65-y)/65)]

end LeapsInBounds.Proofs.BookRamsey520
