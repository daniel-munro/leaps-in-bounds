module

public import LeapsInBounds.Proofs.BinaryCode.KrawtchoukDelsarte

/-!
# Literal-Pyramid Pure-Kernel Evaluators (`O(1)` Lookup Depth)

Stores precomputed integer pyramids `pascal28` (`n <= 28`) and `cwPyr4 .. cwPyr12` (`n <= 28`),
verified once against the defining recurrences `Nat.choose_succ_succ` and `cwRJ` by pure-kernel
`decide`, and proves extensional equality with `checkDelsarteCWCert`.
Every concrete certificate in `LeapsCertificates.lean` then reduces in a few thousand kernel steps
at default `maxRecDepth` with `0 sorry` and `0 native_decide`.
-/

@[expose] public section

namespace LeapsInBounds.BinaryCode

open scoped BigOperators

/-! ## 0. Quotient-Free `sumRangeZ` and `List.getD` Bounds -/

def sumRangeZ (L : ℕ) (f : ℕ → ℤ) : ℤ :=
  match L with
  | 0 => 0
  | k + 1 => sumRangeZ k f + f k

lemma sumRangeZ_eq_finset_sum (f : ℕ → ℤ) : ∀ L : ℕ,
    sumRangeZ L f = ∑ i ∈ Finset.range L, f i
  | 0 => by simp [sumRangeZ]
  | k + 1 => by simp [sumRangeZ, Finset.sum_range_succ, sumRangeZ_eq_finset_sum f k]

lemma list_getD_of_length_le {α : Type*} (d : α) :
    ∀ (xs : List α) (k : ℕ), xs.length ≤ k → xs.getD k d = d
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: xs, k + 1, h => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at h
    exact list_getD_of_length_le d xs k h

/-! ## 1. Verified Pascal Pyramid `pascal28` (`n = 0..28`) -/

def pascal28 : List (List ℕ) :=
  [
    [1],
    [1, 1],
    [1, 2, 1],
    [1, 3, 3, 1],
    [1, 4, 6, 4, 1],
    [1, 5, 10, 10, 5, 1],
    [1, 6, 15, 20, 15, 6, 1],
    [1, 7, 21, 35, 35, 21, 7, 1],
    [1, 8, 28, 56, 70, 56, 28, 8, 1],
    [1, 9, 36, 84, 126, 126, 84, 36, 9, 1],
    [1, 10, 45, 120, 210, 252, 210, 120, 45, 10, 1],
    [1, 11, 55, 165, 330, 462, 462, 330, 165, 55, 11, 1],
    [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1],
    [1, 13, 78, 286, 715, 1287, 1716, 1716, 1287, 715, 286, 78, 13, 1],
    [1, 14, 91, 364, 1001, 2002, 3003, 3432, 3003, 2002, 1001, 364, 91, 14, 1],
    [1, 15, 105, 455, 1365, 3003, 5005, 6435, 6435, 5005, 3003, 1365, 455, 105, 15, 1],
    [1, 16, 120, 560, 1820, 4368, 8008, 11440, 12870, 11440, 8008, 4368, 1820, 560, 120, 16, 1],
    [1, 17, 136, 680, 2380, 6188, 12376, 19448, 24310, 24310, 19448, 12376, 6188, 2380, 680, 136, 17, 1],
    [1, 18, 153, 816, 3060, 8568, 18564, 31824, 43758, 48620, 43758, 31824, 18564, 8568, 3060, 816, 153, 18, 1],
    [1, 19, 171, 969, 3876, 11628, 27132, 50388, 75582, 92378, 92378, 75582, 50388, 27132, 11628, 3876, 969, 171, 19, 1],
    [1, 20, 190, 1140, 4845, 15504, 38760, 77520, 125970, 167960, 184756, 167960, 125970, 77520, 38760, 15504, 4845, 1140, 190, 20, 1],
    [1, 21, 210, 1330, 5985, 20349, 54264, 116280, 203490, 293930, 352716, 352716, 293930, 203490, 116280, 54264, 20349, 5985, 1330, 210, 21, 1],
    [1, 22, 231, 1540, 7315, 26334, 74613, 170544, 319770, 497420, 646646, 705432, 646646, 497420, 319770, 170544, 74613, 26334, 7315, 1540, 231, 22, 1],
    [1, 23, 253, 1771, 8855, 33649, 100947, 245157, 490314, 817190, 1144066, 1352078, 1352078, 1144066, 817190, 490314, 245157, 100947, 33649, 8855, 1771, 253, 23, 1],
    [1, 24, 276, 2024, 10626, 42504, 134596, 346104, 735471, 1307504, 1961256, 2496144, 2704156, 2496144, 1961256, 1307504, 735471, 346104, 134596, 42504, 10626, 2024, 276, 24, 1],
    [1, 25, 300, 2300, 12650, 53130, 177100, 480700, 1081575, 2042975, 3268760, 4457400, 5200300, 5200300, 4457400, 3268760, 2042975, 1081575, 480700, 177100, 53130, 12650, 2300, 300, 25, 1],
    [1, 26, 325, 2600, 14950, 65780, 230230, 657800, 1562275, 3124550, 5311735, 7726160, 9657700, 10400600, 9657700, 7726160, 5311735, 3124550, 1562275, 657800, 230230, 65780, 14950, 2600, 325, 26, 1],
    [1, 27, 351, 2925, 17550, 80730, 296010, 888030, 2220075, 4686825, 8436285, 13037895, 17383860, 20058300, 20058300, 17383860, 13037895, 8436285, 4686825, 2220075, 888030, 296010, 80730, 17550, 2925, 351, 27, 1],
    [1, 28, 378, 3276, 20475, 98280, 376740, 1184040, 3108105, 6906900, 13123110, 21474180, 30421755, 37442160, 40116600, 37442160, 30421755, 21474180, 13123110, 6906900, 3108105, 1184040, 376740, 98280, 20475, 3276, 378, 28, 1]
  ]

def validPascalCell (pyr : List (List ℕ)) (n k : ℕ) : Bool :=
  let cur := (pyr.getD n []).getD k 0
  match n, k with
  | 0, 0 => cur == 1
  | 0, _ + 1 => cur == 0
  | _ + 1, 0 => cur == 1
  | m + 1, j + 1 =>
    cur == (pyr.getD m []).getD j 0 + (pyr.getD m []).getD (j + 1) 0

def validPascalPyr (pyr : List (List ℕ)) : Bool :=
  (List.range 29).all fun n =>
    ((pyr.getD n []).length == n + 1) &&
    (List.range 30).all fun k => validPascalCell pyr n k

theorem valid_pascal28 : validPascalPyr pascal28 = true := by decide

lemma getD_of_validPascalPyr {pyr : List (List ℕ)} (hv : validPascalPyr pyr = true) :
    ∀ n : ℕ, n < 29 → ∀ k : ℕ, (pyr.getD n []).getD k 0 = Nat.choose n k := by
  unfold validPascalPyr at hv
  rw [List.all_eq_true] at hv
  intro n
  induction n with
  | zero =>
    intro hn k
    have hrow := hv 0 (List.mem_range.mpr hn)
    rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hrow
    rcases k with _ | k
    · have hc := hrow.2 0 (List.mem_range.mpr (by omega))
      unfold validPascalCell at hc
      rw [beq_iff_eq] at hc
      simpa using hc
    · by_cases hk : k + 1 < 30
      · have hc := hrow.2 (k + 1) (List.mem_range.mpr hk)
        unfold validPascalCell at hc
        rw [beq_iff_eq] at hc
        simpa using hc
      · rw [list_getD_of_length_le 0 _ _ (by omega), Nat.choose_zero_succ]
  | succ m ih =>
    intro hm k
    have hrow := hv (m + 1) (List.mem_range.mpr hm)
    rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hrow
    rcases k with _ | j
    · have hc := hrow.2 0 (List.mem_range.mpr (by omega))
      unfold validPascalCell at hc
      rw [beq_iff_eq] at hc
      simpa using hc
    · by_cases hk : j + 1 < 30
      · have hc := hrow.2 (j + 1) (List.mem_range.mpr hk)
        unfold validPascalCell at hc
        rw [beq_iff_eq] at hc
        rw [hc, ih (by omega) j, ih (by omega) (j + 1), Nat.choose_succ_succ]
      · rw [list_getD_of_length_le 0 _ _ (by omega), Nat.choose_eq_zero_of_lt (by omega)]

def fastChoose28 (n k : ℕ) : ℕ :=
  if n < 29 then (pascal28.getD n []).getD k 0 else Nat.choose n k

lemma fastChoose28_eq (n k : ℕ) : fastChoose28 n k = Nat.choose n k := by
  unfold fastChoose28
  split_ifs with hn
  · exact getD_of_validPascalPyr valid_pascal28 n hn k
  · rfl

def fastEvalKrawPoly (m : ℕ) (α : List ℕ) (w : ℕ) : ℤ :=
  sumRangeZ α.length fun t =>
    (α.getD t 0 : ℤ) *
      sumRangeZ (t + 1) fun j =>
        (-1 : ℤ) ^ j * (fastChoose28 w j : ℤ) * (fastChoose28 (m - w) (t - j) : ℤ)

lemma fastEvalKrawPoly_eq (m : ℕ) (α : List ℕ) (w : ℕ) :
    fastEvalKrawPoly m α w = evalKrawPoly m α w := by
  unfold fastEvalKrawPoly evalKrawPoly krawtchouk
  rw [sumRangeZ_eq_finset_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [sumRangeZ_eq_finset_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fastChoose28_eq, fastChoose28_eq]

/-! ## 2. Verified Constant-Weight Restricted-Johnson Pyramids (`d = 4, 6, 8, 10, 12`) -/

def cwPyr4 : List (List ℕ) :=
  [
    [1],
    [1, 1],
    [1, 1, 1],
    [1, 1, 1, 1],
    [1, 1, 2, 1, 1],
    [1, 1, 2, 2, 1, 1],
    [1, 1, 3, 4, 3, 1, 1],
    [1, 1, 3, 7, 7, 3, 1, 1],
    [1, 1, 4, 8, 14, 8, 4, 1, 1],
    [1, 1, 4, 12, 18, 18, 12, 4, 1, 1],
    [1, 1, 5, 13, 30, 36, 30, 13, 5, 1, 1],
    [1, 1, 5, 17, 35, 66, 66, 35, 17, 5, 1, 1],
    [1, 1, 6, 20, 51, 84, 132, 84, 51, 20, 6, 1, 1],
    [1, 1, 6, 26, 65, 132, 182, 182, 132, 65, 26, 6, 1, 1],
    [1, 1, 7, 28, 91, 182, 308, 364, 308, 182, 91, 28, 7, 1, 1],
    [1, 1, 7, 35, 105, 273, 455, 660, 660, 455, 273, 105, 35, 7, 1, 1],
    [1, 1, 8, 37, 140, 336, 728, 1040, 1320, 1040, 728, 336, 140, 37, 8, 1, 1],
    [1, 1, 8, 44, 157, 476, 952, 1768, 2210, 2210, 1768, 952, 476, 157, 44, 8, 1, 1],
    [1, 1, 9, 48, 198, 565, 1428, 2448, 3978, 4420, 3978, 2448, 1428, 565, 198, 48, 9, 1, 1],
    [1, 1, 9, 57, 228, 752, 1789, 3876, 5814, 8398, 8398, 5814, 3876, 1789, 752, 228, 57, 9, 1, 1],
    [1, 1, 10, 60, 285, 912, 2506, 5111, 9690, 12920, 16796, 12920, 9690, 5111, 2506, 912, 285, 60, 10, 1, 1],
    [1, 1, 10, 70, 315, 1197, 3192, 7518, 13416, 22610, 27132, 27132, 22610, 13416, 7518, 3192, 1197, 315, 70, 10, 1, 1],
    [1, 1, 11, 73, 385, 1386, 4389, 10032, 20674, 32794, 49742, 54264, 49742, 32794, 20674, 10032, 4389, 1386, 385, 73, 11, 1, 1],
    [1, 1, 11, 83, 419, 1771, 5313, 14421, 28842, 52833, 75426, 104006, 104006, 75426, 52833, 28842, 14421, 5313, 1771, 419, 83, 11, 1, 1],
    [1, 1, 12, 88, 498, 2011, 7084, 18216, 43263, 76912, 126799, 164565, 208012, 164565, 126799, 76912, 43263, 18216, 7084, 2011, 498, 88, 12, 1, 1],
    [1, 1, 12, 100, 550, 2490, 8379, 25300, 56925, 120175, 192280, 288179, 342843, 342843, 288179, 192280, 120175, 56925, 25300, 8379, 2490, 550, 100, 12, 1, 1],
    [1, 1, 13, 104, 650, 2860, 10790, 31122, 82225, 164450, 312455, 454480, 624387, 685686, 624387, 454480, 312455, 164450, 82225, 31122, 10790, 2860, 650, 104, 13, 1, 1],
    [1, 1, 13, 117, 702, 3510, 12870, 41618, 105036, 246675, 444015, 766935, 1022580, 1296803, 1296803, 1022580, 766935, 444015, 246675, 105036, 41618, 12870, 3510, 702, 117, 13, 1, 1],
    [1, 1, 14, 121, 819, 3931, 16380, 51480, 145663, 326778, 690690, 1130220, 1789515, 2202480, 2593606, 2202480, 1789515, 1130220, 690690, 326778, 145663, 51480, 16380, 3931, 819, 121, 14, 1, 1]
  ]

def cwPyr6 : List (List ℕ) :=
  [
    [1],
    [1, 1],
    [1, 1, 1],
    [1, 1, 1, 1],
    [1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1],
    [1, 1, 1, 2, 1, 1, 1],
    [1, 1, 1, 2, 2, 1, 1, 1],
    [1, 1, 1, 2, 4, 2, 1, 1, 1],
    [1, 1, 1, 3, 4, 4, 3, 1, 1, 1],
    [1, 1, 1, 3, 6, 8, 6, 3, 1, 1, 1],
    [1, 1, 1, 3, 8, 13, 13, 8, 3, 1, 1, 1],
    [1, 1, 1, 4, 9, 19, 26, 19, 9, 4, 1, 1, 1],
    [1, 1, 1, 4, 13, 23, 41, 41, 23, 13, 4, 1, 1, 1],
    [1, 1, 1, 4, 14, 35, 53, 82, 53, 35, 14, 4, 1, 1, 1],
    [1, 1, 1, 5, 15, 42, 87, 113, 113, 87, 42, 15, 5, 1, 1, 1],
    [1, 1, 1, 5, 20, 48, 112, 198, 226, 198, 112, 48, 20, 5, 1, 1, 1],
    [1, 1, 1, 5, 21, 68, 136, 272, 420, 420, 272, 136, 68, 21, 5, 1, 1, 1],
    [1, 1, 1, 6, 22, 75, 204, 349, 612, 840, 612, 349, 204, 75, 22, 6, 1, 1, 1],
    [1, 1, 1, 6, 27, 83, 237, 552, 828, 1292, 1292, 828, 552, 237, 83, 27, 6, 1, 1, 1],
    [1, 1, 1, 6, 30, 108, 276, 677, 1380, 1840, 2584, 1840, 1380, 677, 276, 108, 30, 6, 1, 1, 1],
    [1, 1, 1, 7, 31, 126, 378, 828, 1777, 3220, 3864, 3864, 3220, 1777, 828, 378, 126, 31, 7, 1, 1, 1],
    [1, 1, 1, 7, 37, 136, 462, 1188, 2277, 4343, 7084, 7728, 7084, 4343, 2277, 1188, 462, 136, 37, 7, 1, 1, 1],
    [1, 1, 1, 7, 40, 170, 521, 1518, 3415, 5819, 9988, 14812, 14812, 9988, 5819, 3415, 1518, 521, 170, 40, 7, 1, 1, 1],
    [1, 1, 1, 8, 42, 192, 680, 1786, 4554, 9106, 13965, 21792, 29624, 21792, 13965, 9106, 4554, 1786, 680, 192, 42, 8, 1, 1, 1],
    [1, 1, 1, 8, 50, 210, 800, 2428, 5581, 12650, 22765, 31738, 45400, 45400, 31738, 22765, 12650, 5581, 2428, 800, 210, 50, 8, 1, 1, 1],
    [1, 1, 1, 8, 52, 260, 910, 2971, 7891, 16122, 32890, 53808, 68765, 90800, 68765, 53808, 32890, 16122, 7891, 2971, 910, 260, 52, 8, 1, 1, 1],
    [1, 1, 1, 9, 54, 280, 1170, 3510, 10027, 23673, 43529, 80730, 121068, 142819, 142819, 121068, 80730, 43529, 23673, 10027, 3510, 1170, 280, 54, 9, 1, 1, 1],
    [1, 1, 1, 9, 63, 302, 1306, 4680, 12285, 31195, 66284, 110801, 188370, 260761, 285638, 260761, 188370, 110801, 66284, 31195, 12285, 4680, 1306, 302, 63, 9, 1, 1, 1]
  ]

def cwPyr8 : List (List ℕ) :=
  [
    [1],
    [1, 1],
    [1, 1, 1],
    [1, 1, 1, 1],
    [1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 2, 1, 1, 1, 1],
    [1, 1, 1, 1, 2, 2, 1, 1, 1, 1],
    [1, 1, 1, 1, 2, 4, 2, 1, 1, 1, 1],
    [1, 1, 1, 1, 2, 4, 4, 2, 1, 1, 1, 1],
    [1, 1, 1, 1, 3, 4, 8, 4, 3, 1, 1, 1, 1],
    [1, 1, 1, 1, 3, 6, 8, 8, 6, 3, 1, 1, 1, 1],
    [1, 1, 1, 1, 3, 8, 14, 16, 14, 8, 3, 1, 1, 1, 1],
    [1, 1, 1, 1, 3, 9, 20, 30, 30, 20, 9, 3, 1, 1, 1, 1],
    [1, 1, 1, 1, 4, 9, 24, 45, 60, 45, 24, 9, 4, 1, 1, 1, 1],
    [1, 1, 1, 1, 4, 12, 25, 58, 95, 95, 58, 25, 12, 4, 1, 1, 1, 1],
    [1, 1, 1, 1, 4, 14, 36, 64, 130, 190, 130, 64, 36, 14, 4, 1, 1, 1, 1],
    [1, 1, 1, 1, 4, 15, 44, 97, 152, 274, 274, 152, 97, 44, 15, 4, 1, 1, 1, 1],
    [1, 1, 1, 1, 5, 16, 50, 125, 242, 337, 548, 337, 242, 125, 50, 16, 5, 1, 1, 1, 1],
    [1, 1, 1, 1, 5, 21, 56, 150, 328, 564, 707, 707, 564, 328, 150, 56, 21, 5, 1, 1, 1, 1],
    [1, 1, 1, 1, 5, 22, 77, 176, 412, 801, 1240, 1414, 1240, 801, 412, 176, 77, 22, 5, 1, 1, 1, 1],
    [1, 1, 1, 1, 5, 23, 84, 253, 506, 1052, 1842, 2592, 2592, 1842, 1052, 506, 253, 84, 23, 5, 1, 1, 1, 1],
    [1, 1, 1, 1, 6, 24, 92, 288, 759, 1349, 2524, 4018, 5184, 4018, 2524, 1349, 759, 288, 92, 24, 6, 1, 1, 1, 1],
    [1, 1, 1, 1, 6, 30, 100, 328, 900, 2107, 3372, 5736, 8370, 8370, 5736, 3372, 2107, 900, 328, 100, 30, 6, 1, 1, 1, 1],
    [1, 1, 1, 1, 6, 31, 130, 371, 1066, 2600, 5478, 7970, 12428, 16740, 12428, 7970, 5478, 2600, 1066, 371, 130, 31, 6, 1, 1, 1, 1],
    [1, 1, 1, 1, 6, 32, 139, 500, 1252, 3198, 7020, 13446, 17932, 25812, 25812, 17932, 13446, 7020, 3198, 1252, 500, 139, 32, 6, 1, 1, 1, 1],
    [1, 1, 1, 1, 7, 33, 149, 556, 1750, 3895, 8954, 17869, 31374, 38622, 51624, 38622, 31374, 17869, 8954, 3895, 1750, 556, 149, 33, 7, 1, 1, 1, 1]
  ]

def cwPyr10 : List (List ℕ) :=
  [
    [1],
    [1, 1],
    [1, 1, 1],
    [1, 1, 1, 1],
    [1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 2, 4, 2, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 2, 4, 4, 2, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 2, 4, 8, 4, 2, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 3, 5, 8, 8, 5, 3, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 3, 8, 11, 16, 11, 8, 3, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 3, 8, 18, 23, 23, 18, 8, 3, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 3, 9, 20, 40, 46, 40, 20, 9, 3, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 3, 9, 24, 47, 84, 84, 47, 24, 9, 3, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 4, 10, 25, 60, 104, 168, 104, 60, 25, 10, 4, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 4, 14, 30, 65, 140, 218, 218, 140, 65, 30, 14, 4, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 4, 14, 44, 82, 158, 308, 436, 308, 158, 82, 44, 14, 4, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 4, 15, 46, 125, 209, 363, 644, 644, 363, 209, 125, 46, 15, 4, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 4, 16, 51, 138, 333, 501, 792, 1288, 792, 501, 333, 138, 51, 16, 4, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 5, 16, 57, 159, 383, 832, 1138, 1650, 1650, 1138, 832, 383, 159, 57, 16, 5, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 5, 20, 59, 185, 459, 995, 1966, 2465, 3300, 2465, 1966, 995, 459, 185, 59, 20, 5, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 5, 22, 77, 199, 555, 1239, 2442, 4423, 5119, 5119, 4423, 2442, 1239, 555, 199, 77, 22, 5, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 5, 23, 88, 269, 619, 1554, 3153, 5698, 9526, 10238, 9526, 5698, 3153, 1554, 619, 269, 88, 23, 5, 1, 1, 1, 1, 1]
  ]

def cwPyr12 : List (List ℕ) :=
  [
    [1],
    [1, 1],
    [1, 1, 1],
    [1, 1, 1, 1],
    [1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 2, 4, 2, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 2, 4, 4, 2, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 2, 4, 8, 4, 2, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 2, 4, 8, 8, 4, 2, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 3, 5, 9, 16, 9, 5, 3, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 3, 7, 11, 19, 19, 11, 7, 3, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 3, 8, 17, 24, 38, 24, 17, 8, 3, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 3, 9, 21, 39, 50, 50, 39, 21, 9, 3, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 3, 9, 24, 51, 85, 100, 85, 51, 24, 9, 3, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 3, 9, 25, 61, 117, 177, 177, 117, 61, 25, 9, 3, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 4, 10, 27, 66, 146, 255, 354, 255, 146, 66, 27, 10, 4, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 4, 13, 31, 75, 165, 331, 531, 531, 331, 165, 75, 31, 13, 4, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 4, 14, 42, 89, 195, 390, 717, 1062, 717, 390, 195, 89, 42, 14, 4, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 4, 15, 47, 126, 240, 478, 877, 1489, 1489, 877, 478, 240, 126, 47, 15, 4, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 4, 16, 52, 146, 352, 610, 1115, 1888, 2978, 1888, 1115, 610, 352, 146, 52, 16, 4, 1, 1, 1, 1, 1, 1]
  ]

def validCWCell (d : ℕ) (pyr : List (List ℕ)) (n w : ℕ) : Bool :=
  let cur := (pyr.getD n []).getD w 1
  match n, w with
  | 0, _ => cur == 1
  | _ + 1, 0 => cur == 1
  | m + 1, j + 1 =>
    cur ==
      if m + 1 ≤ j + 1 then 1
      else if 2 * (j + 1) < d ∧ 2 * ((m + 1) - (j + 1)) < d then 1
      else if 2 * (j + 1) < d then 1
      else if 2 * ((m + 1) - (j + 1)) < d then 1
      else
        min (((m + 1) * (pyr.getD m []).getD j 1) / (j + 1))
            (((m + 1) * (pyr.getD m []).getD (j + 1) 1) / ((m + 1) - (j + 1)))

def validCWPyr (d : ℕ) (pyr : List (List ℕ)) : Bool :=
  (List.range 29).all fun n =>
    ((pyr.getD n []).length == n + 1) &&
    (List.range 30).all fun w => validCWCell d pyr n w

theorem valid_cwPyr4  : validCWPyr 4  cwPyr4  = true := by decide
theorem valid_cwPyr6  : validCWPyr 6  cwPyr6  = true := by decide
theorem valid_cwPyr8  : validCWPyr 8  cwPyr8  = true := by decide
theorem valid_cwPyr10 : validCWPyr 10 cwPyr10 = true := by decide
theorem valid_cwPyr12 : validCWPyr 12 cwPyr12 = true := by decide

lemma getD_of_validCWPyr {d : ℕ} {pyr : List (List ℕ)} (hv : validCWPyr d pyr = true) :
    ∀ n : ℕ, n < 29 → ∀ w : ℕ, (pyr.getD n []).getD w 1 = cwRJ n d w := by
  unfold validCWPyr at hv
  rw [List.all_eq_true] at hv
  intro n
  induction n with
  | zero =>
    intro hn w
    have hrow := hv 0 (List.mem_range.mpr hn)
    rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hrow
    by_cases hw : w < 30
    · have hc := hrow.2 w (List.mem_range.mpr hw)
      unfold validCWCell at hc
      rw [beq_iff_eq] at hc
      simpa [cwRJ] using hc
    · rw [list_getD_of_length_le 1 _ _ (by omega)]
      simp [cwRJ]
  | succ m ih =>
    intro hm w
    have hrow := hv (m + 1) (List.mem_range.mpr hm)
    rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hrow
    rcases w with _ | j
    · have hc := hrow.2 0 (List.mem_range.mpr (by omega))
      unfold validCWCell at hc
      rw [beq_iff_eq] at hc
      simpa [cwRJ] using hc
    · by_cases hw : j + 1 < 30
      · have hc := hrow.2 (j + 1) (List.mem_range.mpr hw)
        unfold validCWCell at hc
        rw [beq_iff_eq] at hc
        rw [hc, ih (by omega) j, ih (by omega) (j + 1)]
        rfl
      · rw [list_getD_of_length_le 1 _ _ (by omega)]
        have hge : m + 1 ≤ j + 1 := by omega
        simp [cwRJ, hge]

def fastCW28 (n d w : ℕ) : ℕ :=
  if n < 29 then
    if d = 4 then (cwPyr4.getD n []).getD w 1
    else if d = 6 then (cwPyr6.getD n []).getD w 1
    else if d = 8 then (cwPyr8.getD n []).getD w 1
    else if d = 10 then (cwPyr10.getD n []).getD w 1
    else if d = 12 then (cwPyr12.getD n []).getD w 1
    else cwRJ n d w
  else cwRJ n d w

lemma fastCW28_eq (n d w : ℕ) : fastCW28 n d w = cwRJ n d w := by
  unfold fastCW28
  split_ifs with hn hd4 hd6 hd8 hd10 hd12
  · subst hd4; exact getD_of_validCWPyr valid_cwPyr4 n hn w
  · subst hd6; exact getD_of_validCWPyr valid_cwPyr6 n hn w
  · subst hd8; exact getD_of_validCWPyr valid_cwPyr8 n hn w
  · subst hd10; exact getD_of_validCWPyr valid_cwPyr10 n hn w
  · subst hd12; exact getD_of_validCWPyr valid_cwPyr12 n hn w
  · rfl
  · rfl

def fastSumCWContrib (m d : ℕ) (β : List ℕ) : ℤ :=
  sumRangeZ (m + 1) fun w => (β.getD w 0 : ℤ) * (fastCW28 m d w : ℤ)

lemma fastSumCWContrib_eq (m d : ℕ) (β : List ℕ) :
    fastSumCWContrib m d β = sumCWContrib m d β := by
  unfold fastSumCWContrib sumCWContrib
  rw [sumRangeZ_eq_finset_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [fastCW28_eq]

def fastCheckDelsarteCWCert (m e k : ℕ) (α β : List ℕ) (γ : ℕ) : Bool :=
  let d := 2 * e
  (1 ≤ e) &&
  (0 < α.getD 0 0) &&
  ((List.range (m + 1)).all fun w =>
    if d ≤ w ∧ w % 2 = 0 then
      decide (fastEvalKrawPoly m α w - (β.getD w 0 : ℤ) -
        (if 2 * (m - w) < d then (γ : ℤ) else 0) ≤ 0)
    else true) &&
  decide (fastEvalKrawPoly m α 0 + fastSumCWContrib m d β + (γ : ℤ) <
    (α.getD 0 0 : ℤ) * ((k : ℤ) + 1))

lemma fastCheckDelsarteCWCert_eq (m e k : ℕ) (α β : List ℕ) (γ : ℕ) :
    fastCheckDelsarteCWCert m e k α β γ = checkDelsarteCWCert m e k α β γ := by
  unfold fastCheckDelsarteCWCert checkDelsarteCWCert
  simp_rw [fastEvalKrawPoly_eq, fastSumCWContrib_eq]

theorem upperBound_of_fastDelsarteCWCert {n e k : ℕ} {α β : List ℕ} {γ : ℕ}
    (hcert : fastCheckDelsarteCWCert (n + 1) e k α β γ = true) :
    UpperBound (n + 1) (2 * e) k := by
  rw [fastCheckDelsarteCWCert_eq] at hcert
  exact upperBound_of_delsarteCWCert hcert

end LeapsInBounds.BinaryCode
