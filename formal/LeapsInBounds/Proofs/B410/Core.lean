module
public import LeapsInBounds.Proofs.B410.Matrix

@[expose] public section

namespace LeapsInBounds.Proofs.B410

section
open Finset

section W17

variable {N : ℕ} {A : Fin N → Fin N → ℤ}

def redSet (A : Fin N → Fin N → ℤ) (u : Fin N) : Finset (Fin N) :=
  univ.filter fun v => A u v = 1

def blueSet (A : Fin N → Fin N → ℤ) (u : Fin N) : Finset (Fin N) :=
  univ.filter fun v => v ≠ u ∧ A u v = 0

def toSet (A : Fin N → Fin N → ℤ) (s : Finset (Fin N)) (i : Fin N) : ℤ :=
  ∑ j ∈ s, A i j

def commonIn (A : Fin N → Fin N → ℤ) (s : Finset (Fin N)) (i j : Fin N) : ℤ :=
  ∑ k ∈ s, A i k * A j k

def blueIn (A : Fin N → Fin N → ℤ) (s : Finset (Fin N)) (i j : Fin N) : ℤ :=
  ∑ k ∈ s, (1 - A i k) * (1 - A j k)

theorem convex_k (y k : ℤ) : 0 ≤ (y - k) * (y - k - 1) := by
  by_cases h : y ≤ k
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

theorem redSet_card {r b : ℤ} (h : Avoiding r b A) (u : Fin N) :
    ((redSet A u).card : ℤ) = deg A u := by
  unfold redSet deg
  rw [card_filter]
  push_cast
  apply sum_congr rfl
  intro i _
  rcases h.binary u i with e | e <;> simp [e]

theorem split_univ {r b : ℤ} (h : Avoiding r b A) (u : Fin N) (f : Fin N → ℤ) :
    ∑ k, f k = f u + (∑ k ∈ redSet A u, f k) + ∑ k ∈ blueSet A u, f k := by
  unfold redSet blueSet
  rw [sum_filter, sum_filter, ← (sum_ite_eq' univ u f).trans (ite_eq_left (mem_univ _)),
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  by_cases hk : k = u
  · subst hk; simp [h.loopless]
  rcases h.binary u k with e | e <;> simp [hk, e]

theorem blueSet_card {r b : ℤ} (h : Avoiding r b A) (u : Fin N) :
    ((blueSet A u).card : ℤ) = (N : ℤ) - 1 - deg A u := by
  have eq := split_univ h u (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,redSet_card h,card_univ,Fintype.card_fin] at eq
  omega

theorem red_sum {A : M} (h : Avoid A) (u v : V) :
    toSet A (redSet A u) v = common A u v := by
  rw [toSet, redSet, sum_filter, common]
  apply sum_congr rfl
  intro i _
  rcases h.binary u i with e | e <;> simp [e, h.symm i v]

def W (n N k t q d : ℤ) : ℤ :=
  k * (2 * (k - 4 - t) * d - ((N - 1 - n) + 1) * (k - 4) + 8 * t - (3 - q) * (1 - q + (N - 1 - n) - 2 * d + 2 * t)) +
    (N - 1 - k) * t * (t + 1)

-- The rooted row follows by summing the unused page budgets over the
-- red neighbourhood. On its complement use the two adjacent layers t,t+1.
theorem rooted_row {A : M} (h : Avoid A) (u : V) (t : ℤ) :
    0 ≤ ∑ i ∈ redSet A u, W 10 28 (deg A u) t (common A u i) (deg A i) := by
  let R := redSet A u
  let B := blueSet A u
  let k := deg A u
  let q := common A u
  let d := deg A
  have cr : (R.card : ℤ) = k := redSet_card h u
  have cb : (B.card : ℤ) = 27 - k := by simpa [k,B] using blueSet_card h u
  have row i : ∑ j ∈ R, A i j = q i := red_sum h u i
  have col i : ∑ j ∈ R, A j i = q i :=
    (sum_congr rfl fun j _ => h.symm j i).trans (row i)
  have qu : q u = k := by
    rw [← row,← cr]
    exact (sum_congr rfl fun i hi => (mem_filter.mp hi).2).trans (by simp [R,redSet])
  have one : ∑ x, q x = ∑ i ∈ R, d i := by
    simp_rw [← col]
    rw [sum_comm]
    rfl
  have two : ∑ i ∈ R, ∑ j ∈ R, common A i j = ∑ x, q x * q x := by
    unfold common
    simp_rw [show ∀ i, ∑ j ∈ R, ∑ x, A i x * A x j = ∑ x, A i x * q x from
      fun i => by rw [sum_comm]; simp_rw [← mul_sum,row]]
    rw [sum_comm]
    simp_rw [← sum_mul,col]
  have budget := sum_nonneg (s:=R) fun i _ =>
    sum_nonneg (s:=R) fun j _ => deficit_nonnegative h i j
  have entry (i j) : deficit 3 9 A i j =
      d i + d j - 17 + (20 - d i)*A i j - A i j*d j - common A i j +
        (if i = j then 17 - d i else 0) := by unfold deficit d; push_cast; ring
  have diag (i) (hi : i ∈ R) : ∑ j ∈ R, (if i = j then 17 - d i else 0) = 17 - d i := by
    simp [hi]
  have flip : ∑ i ∈ R, ∑ j ∈ R, A i j*d j = ∑ j ∈ R, q j*d j := by
    rw [sum_comm]
    simp_rw [← sum_mul,col]
  simp only [entry,sum_add_distrib,sum_sub_distrib,← mul_sum,row,sum_const,nsmul_eq_mul,cr,
    flip,two,sum_congr (s₁:=R) rfl diag] at budget
  have low := sum_nonneg (s:=B) fun x _ => convex_k (q x) t
  simp_rw [show ∀ a : ℤ, (a-t)*(a-t-1) = a*a - (2*t+1)*a + t*(t+1) by intro; ring,
    sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,cb] at low
  rw [split_univ h u,qu] at one
  rw [split_univ h u (fun x => q x * q x),qu] at budget
  have pts i : W 10 28 k t (q i) (d i) =
      k * (k*d i + k*d i - k*17 + (20-d i)*q i - q i*d i - q i*q i + (17-d i) -
        (2*t+1)*(d i-q i)) + k*(2*t+1-k) + (27-k)*t*(t+1) := by unfold W; ring
  change 0 ≤ ∑ i ∈ R, W 10 28 k t (q i) (d i)
  simp only [pts,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,cr]
  have hk : 0 ≤ k := deg_nonneg h u
  unfold B R at *
  rw [← one] at budget ⊢
  linear_combination k * budget + k * low

theorem degreeCap {A : M} (h : Avoid A) (u : V)
    (hm : ∀ i, deg A i ≤ deg A u) : deg A u ≤ 12 := by
  by_contra! hbad
  let k := deg A u
  let t := if k = 13 then 6 else if k = 14 then 9 else k-4
  let c : ℤ := if k = 13 then 70 else if k = 14 then 20 else 0
  let R := redSet A u
  let w (i) := W 10 28 k t (common A u i) (deg A i)
  let f (i) := c * max 0 (k - deg A i - 2)
  have size : (R.card : ℤ) = k := redSet_card h u
  have top : k ≤ 28 := by
    have := card_le_univ R
    rw [Fintype.card_fin] at this
    omega
  have cf (i) : 0 ≤ f i := mul_nonneg (by unfold c; split_ifs <;> decide) (le_max_left _ _)
  have nextSum (i) : ∑ j ∈ redCommon A u i, f j = ∑ j ∈ R, A i j * f j := by
    rw [show redCommon A u i = R.filter (fun j => A i j = 1) by ext; simp [R,redSet],sum_filter]
    exact sum_congr rfl fun j _ => by rcases h.binary i j with v | v <;> simp [v]
  have pt (i) (mi : i ∈ R) :
      3 * (w i + f i) < ∑ j ∈ R, A i j * f j := by
    rw [← nextSum]
    let P := redCommon A u i
    have ui := (mem_filter.mp mi).2
    have hi := hm i
    have qi := h.red_cap u i ui
    have sz : (P.card : ℤ) = common A u i := card_redCommon h u i
    have lo : 0 ≤ common A u i := by omega
    have pos : 0 ≤ ∑ j ∈ P, f j := sum_nonneg fun j _ => cf j
    change 3 * (w i + f i) < ∑ j ∈ P, f j
    change 12 < k at hbad
    change deg A i ≤ k at hi
    by_cases big : 15 ≤ k
    · have neg : w i + f i < 0 := by
        unfold w f c t
        generalize k = d at *
        interval_cases d <;> interval_cases common A u i <;> norm_num [W] <;> omega
      omega
    have high : 0 ≤ w i + f i → 25 ≤ k + deg A i ∧ 0 < common A u i := by
      unfold w f c t
      generalize k = d at *
      interval_cases d <;> interval_cases common A u i <;> norm_num [W] <;> omega
    by_cases small : w i + f i < 0
    · omega
    obtain ⟨kd,q⟩ := high (by omega)
    by_cases one : common A u i = 1
    · obtain ⟨j,mj⟩ := card_pos.mp (show 0 < P.card by omega)
      obtain ⟨uj,ij⟩ := mem_redCommon.mp mj
      have tr := tri_sum h u i j
      have := h.red_cap u j uj
      have := h.red_cap i j ij
      have lower := single_le_sum (f:=f) (fun v _ => cf v) mj
      apply lt_of_lt_of_le _ lower
      change k + _ + _ - _ - _ - _ ≤ (28 : ℤ) at tr
      unfold w f c t
      rw [one]
      generalize k = d at *
      interval_cases d <;> norm_num [W] <;> omega
    obtain ⟨j,mj,l,ml,ne⟩ := one_lt_card.mp (show 1 < P.card by omega)
    obtain ⟨uj,ij⟩ := mem_redCommon.mp mj
    obtain ⟨ul,il⟩ := mem_redCommon.mp ml
    have jl : A j l = 1 := (h.binary j l).resolve_left fun e => by
      have b := two_page_bound h ui uj ul ij il e ne
      have := h.red_cap u j uj
      have := h.red_cap u l ul
      unfold k at kd
      omega
    have tri : k + deg A i + deg A j + deg A l ≤ 42 := by
      have v := k4_sum h ui uj ul ij il jl
      exact v
    have lower := sum_le_sum_of_subset_of_nonneg
      (show ({j,l} : Finset V) ⊆ P by simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨mj,ml⟩) (fun v _ _ => cf v)
    rw [sum_insert (by simp [ne]),sum_singleton] at lower
    apply lt_of_lt_of_le _ lower
    unfold w f c t
    generalize k = d at *
    interval_cases d <;> interval_cases common A u i <;> norm_num [W] <;> omega
  have row : 0 ≤ ∑ i ∈ R, w i := rooted_row h u t
  have sum := sum_lt_sum_of_nonempty (card_pos.mp (show 0 < R.card by unfold k at size; omega)) pt
  rw [← mul_sum,sum_add_distrib,sum_comm] at sum
  have ub (j) (mj : j ∈ R) : ∑ i ∈ R, A i j * f j ≤ 3 * f j := by
    rw [← sum_mul]
    apply mul_le_mul_of_nonneg_right _ (cf j)
    apply le_trans _ (h.red_cap _ _ (mem_filter.mp mj).2)
    rw [common,show R = redSet A u from rfl,redSet,sum_filter]
    exact le_of_eq (sum_congr rfl fun i _ => by rcases h.binary u i with v | v <;> simp [v])
  have endSum := sum_le_sum ub
  rw [← mul_sum] at endSum
  omega

theorem toSet_blue_le {r b : ℤ} (h : Avoiding r b A) (u : Fin N)
    (hmax : ∀ v, deg A v ≤ deg A u) {i : Fin N} (hi : i ∈ redSet A u) :
    toSet A (blueSet A u) i ≤ deg A u - 1 - toSet A (redSet A u) i := by
  have hau : A u i = 1 := (mem_filter.mp hi).2
  have hiu : A i u = 1 := (h.symm i u).trans hau
  have hd : deg A i = 1 + toSet A (redSet A u) i + toSet A (blueSet A u) i := by
    unfold deg toSet
    rw [split_univ h u (A i), hiu]
  have := hmax i
  omega

theorem commonIn_blue_red_le {r b : ℤ} (h : Avoiding r b A) (u : Fin N)
    {i j : Fin N} (hi : i ∈ redSet A u) (hj : j ∈ redSet A u) (hij : A i j = 1) :
    commonIn A (blueSet A u) i j ≤ r - 1 - commonIn A (redSet A u) i j := by
  have hau : A u i = 1 := (mem_filter.mp hi).2
  have hju : A u j = 1 := (mem_filter.mp hj).2
  have hcom : common A i j = 1 + commonIn A (redSet A u) i j + commonIn A (blueSet A u) i j := by
    unfold common commonIn
    have eq1 : (∑ k, A i k * A k j) = ∑ k, A i k * A j k :=
      sum_congr rfl fun k _ => by rw [h.symm k j]
    rw [eq1, split_univ h u (fun k => A i k * A j k), h.symm i u, h.symm j u, hau, hju, mul_one]
  have := h.red_cap i j hij
  omega

theorem blueIn_blue_le {r b : ℤ} (h : Avoiding r b A) (u : Fin N)
    {i j : Fin N} (hi : i ∈ redSet A u) (hj : j ∈ redSet A u) (hne : i ≠ j) (hij : A i j = 0) :
    blueIn A (blueSet A u) i j ≤ b + 2 - deg A u + toSet A (redSet A u) i + toSet A (redSet A u) j -
      commonIn A (redSet A u) i j := by
  have hau : A u i = 1 := (mem_filter.mp hi).2
  have hju : A u j = 1 := (mem_filter.mp hj).2
  have hbc : common (blueAdj A) i j =
      (∑ k ∈ redSet A u, (1 - A i k) * (1 - A j k)) + blueIn A (blueSet A u) i j - 2 := by
    have hji : A j i = 0 := (h.symm j i).trans hij
    have hpt (k : Fin N) :
        blueAdj A i k * blueAdj A k j =
          (1 - A i k) * (1 - A j k) - (if k = i then 1 else 0) - (if k = j then 1 else 0) := by
      by_cases hki : k = i
      · subst k; simp [blueAdj, hne, h.loopless, hij, hji]
      · by_cases hkj : k = j
        · subst k; simp [blueAdj, Ne.symm hne, h.loopless, hij]
        · simp [blueAdj, Ne.symm hki, hki, hkj, h.symm k j]
    unfold common blueIn
    rw [sum_congr rfl fun k _ => hpt k, sum_sub_distrib, sum_sub_distrib,
      sum_ite_eq' univ i, sum_ite_eq' univ j, ite_eq_left (mem_univ _), ite_eq_left (mem_univ _),
      split_univ h u (fun k => (1 - A i k) * (1 - A j k)),
      h.symm i u, h.symm j u, hau, hju]
    ring
  have hred : ∑ k ∈ redSet A u, (1 - A i k) * (1 - A j k) =
      deg A u - toSet A (redSet A u) i - toSet A (redSet A u) j + commonIn A (redSet A u) i j := by
    unfold toSet commonIn
    have pt : ∀ k, (1 - A i k) * (1 - A j k) = 1 - A i k - A j k + A i k * A j k := fun k => by ring
    simp_rw [pt, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, redSet_card h u]
  have := h.blue_cap i j hne hij
  omega

theorem blueIn_expand (s : Finset (Fin N)) (i j : Fin N) :
    blueIn A s i j = (s.card : ℤ) - toSet A s i - toSet A s j + commonIn A s i j := by
  unfold blueIn toSet commonIn
  have pt : ∀ k, (1 - A i k) * (1 - A j k) = 1 - A i k - A j k + A i k * A j k := fun k => by ring
  simp_rw [pt, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]

theorem omit_diag (s : Finset (Fin N)) (i : Fin N) (hi : i ∈ s) (f : Fin N → ℤ) :
    (∑ j ∈ s, if i = j then 0 else f j) = (∑ j ∈ s, f j) - f i := by
  rw [← (sum_ite_eq s i f).trans (ite_eq_left hi), ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  split <;> simp

theorem moment_id (s rows : Finset (Fin N)) (F : Fin N → Fin N → ℤ)
    (f : Fin N → ℤ) (hf : ∀ z ∈ rows, f z = ∑ i ∈ s, F i z)
    (hb : ∀ i ∈ s, ∀ z ∈ rows, F i z * F i z = F i z) :
    ∑ z ∈ rows, f z * (f z - 1) =
      ∑ i ∈ s, ∑ j ∈ s, if i = j then 0 else ∑ z ∈ rows, F i z * F j z := by
  have row (z) (hz : z ∈ rows) : f z * (f z - 1) =
      ∑ i ∈ s, ∑ j ∈ s, if i = j then 0 else F i z * F j z := by
    conv_lhs => lhs; rw [hf z hz]
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [omit_diag s i hi, mul_sub, mul_one, hf z hz, mul_sum, hb i hi z hz]
  rw [sum_congr rfl row, sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases h : i = j <;> simp [h]

theorem w17_subset_convexity {r b : ℤ} (h : Avoiding r b A) (u : Fin N)
    (hmax : ∀ v, deg A v ≤ deg A u)
    (S : Finset (Fin N)) (hS : S ⊆ redSet A u)
    (k : ℤ) (hk : ∀ i ∈ S, toSet A S i ≤ k) :
    let d := deg A u
    let bsz := (N : ℤ) - 1 - d
    let H := redSet A u
    0 ≤ bsz * k * (k + 1)
      + ∑ i ∈ S, 2 * (toSet A S i - k) * ((N : ℤ) - 2 * d + toSet A H i)
      + ∑ i ∈ S, ∑ j ∈ S,
          if i = j then 0
          else if A i j = 1 then (r - 1 - bsz - commonIn A H i j)
          else (b + 2 - d + toSet A H i + toSet A H j - commonIn A H i j) := by
  intro d bsz H
  let B := blueSet A u
  have hbcard : (B.card : ℤ) = bsz := blueSet_card h u
  let Y : Fin N → ℤ := fun z => ∑ i ∈ S, (1 - A i z)
  let y : Fin N → ℤ := fun i => bsz - toSet A B i
  have hconv : 0 ≤ ∑ z ∈ B, (Y z - k) * (Y z - k - 1) :=
    sum_nonneg fun z _ => convex_k (Y z) k
  have hexp : ∑ z ∈ B, (Y z - k) * (Y z - k - 1) =
      (∑ z ∈ B, Y z * (Y z - 1)) - 2 * k * (∑ z ∈ B, Y z) + bsz * k * (k + 1) := by
    have hpt (z : Fin N) : (Y z - k) * (Y z - k - 1) = Y z * (Y z - 1) - 2 * k * Y z + k * (k + 1) := by ring
    simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hbcard]
    ring
  have hsumY : ∑ z ∈ B, Y z = ∑ i ∈ S, y i := by
    simp only [Y]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hbcard]
    rfl
  have hmom : ∑ z ∈ B, Y z * (Y z - 1) =
      ∑ i ∈ S, ∑ j ∈ S, if i = j then 0 else blueIn A B i j := by
    exact moment_id S B (fun i z => 1 - A i z) Y (fun _ _ => rfl) (fun i _ z _ => by
      rcases h.binary i z with ha | ha <;> simp [ha])
  have hpair : ∀ i ∈ S, ∀ j ∈ S,
      (if i = j then (0 : ℤ) else blueIn A B i j) ≤
      if i = j then 0
      else A i j * (y i + y j) +
        (if A i j = 1 then (r - 1 - bsz - commonIn A H i j)
         else (b + 2 - d + toSet A H i + toSet A H j - commonIn A H i j)) := by
    intro i hi j hj
    split
    · exact le_rfl
    next hne =>
      have hiH : i ∈ H := hS hi
      have hjH : j ∈ H := hS hj
      rcases h.binary i j with ha | ha
      · rw [ha, zero_mul, zero_add, ite_eq_right (by decide)]
        exact blueIn_blue_le h u hiH hjH hne ha
      · rw [ha, one_mul, ite_eq_left rfl]
        have hr := commonIn_blue_red_le h u hiH hjH ha
        have hex := blueIn_expand (A := A) B i j
        rw [hbcard] at hex
        dsimp only [y, bsz, H, B] at hr hex ⊢
        omega
  have hpair_sum : (∑ i ∈ S, ∑ j ∈ S, if i = j then (0 : ℤ) else blueIn A B i j) ≤
      (∑ i ∈ S, ∑ j ∈ S, if i = j then (0 : ℤ) else A i j * (y i + y j)) +
      (∑ i ∈ S, ∑ j ∈ S, if i = j then (0 : ℤ)
        else if A i j = 1 then (r - 1 - bsz - commonIn A H i j)
        else (b + 2 - d + toSet A H i + toSet A H j - commonIn A H i j)) := by
    rw [← sum_add_distrib]
    apply sum_le_sum; intro i hi
    rw [← sum_add_distrib]
    apply sum_le_sum; intro j hj
    have hp := hpair i hi j hj
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte] at hp ⊢
      exact hp
  have hred_linear : (∑ i ∈ S, ∑ j ∈ S, if i = j then (0 : ℤ) else A i j * (y i + y j)) =
      ∑ i ∈ S, 2 * toSet A S i * y i := by
    have hdrop : (∑ i ∈ S, ∑ j ∈ S, if i = j then (0 : ℤ) else A i j * (y i + y j)) =
        ∑ i ∈ S, ∑ j ∈ S, (A i j * y i + A i j * y j) := by
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      by_cases hij : i = j
      · subst j; simp [h.loopless]
      · simp [hij, mul_add]
    rw [hdrop]
    simp_rw [sum_add_distrib]
    have h1 : (∑ i ∈ S, ∑ j ∈ S, A i j * y i) = ∑ i ∈ S, toSet A S i * y i := by
      apply sum_congr rfl; intro i _; rw [← sum_mul]; rfl
    have h2 : (∑ i ∈ S, ∑ j ∈ S, A i j * y j) = ∑ i ∈ S, toSet A S i * y i := by
      rw [sum_comm]
      apply sum_congr rfl; intro j _
      rw [← sum_mul]
      exact congrArg (· * y j) (sum_congr rfl fun i _ => h.symm i j)
    rw [h1, h2, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hlin_bound : (∑ i ∈ S, 2 * toSet A S i * y i) - 2 * k * (∑ i ∈ S, y i) ≤
      ∑ i ∈ S, 2 * (toSet A S i - k) * ((N : ℤ) - 2 * d + toSet A H i) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_le_sum; intro i hi
    have hdi := toSet_blue_le h u hmax (hS hi)
    have hyi : (N : ℤ) - 2 * d + toSet A H i ≤ y i := by
      dsimp only [y, bsz, d, H, B] at hdi ⊢; omega
    have hcoef : 2 * (toSet A S i - k) ≤ 0 := by have := hk i hi; omega
    have hmul := mul_le_mul_of_nonpos_left hyi hcoef
    linarith
  rw [hexp, hmom, hsumY] at hconv
  rw [hred_linear] at hpair_sum
  linarith only [hconv, hpair_sum, hlin_bound]

end W17

/-! ### Divisibility Forcing `e(N(u)) = 15` in `11^{28}` -/

section Reg11

theorem handshake_sub {A : M} (h : Avoid A) (s : Finset V) :
    Even (∑ i ∈ s, toSet A s i) := by
  let f (i j : V) : ℤ := if i < j then A i j else 0
  have he (i j : V) : A i j = f i j + f j i := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [f, hij, hij.not_gt]
    · simp [f, h.loopless]
    · simp [f, hji, hji.not_gt, h.symm j i]
  refine ⟨∑ i ∈ s, ∑ j ∈ s, f i j, ?_⟩
  simp_rw [toSet, he, sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]

theorem sum_red_common_div3 {A : M} (h : Avoid A) :
    (3 : ℤ) ∣ ∑ u : V, ∑ i ∈ redSet A u, toSet A (redSet A u) i := by
  let t (u i j : V) : ℤ := A u i * A u j * A i j
  have hrewrite : (∑ u : V, ∑ i ∈ redSet A u, toSet A (redSet A u) i) =
      ∑ u : V, ∑ i : V, ∑ j : V, t u i j := by
    apply sum_congr rfl; intro u _
    unfold toSet redSet
    rw [sum_filter]
    apply sum_congr rfl; intro i _
    rw [sum_filter]
    rcases h.binary u i with e1 | e1
    · simp [e1, t]
    · simp only [e1, ↓reduceIte]
      apply sum_congr rfl; intro j _
      rcases h.binary u j with e2 | e2 <;> simp [e1, e2, t]
  rw [hrewrite]
  let f (u i j : V) : ℤ := if u < i ∧ u < j then t u i j else 0
  have part (u i j : V) : t u i j = f u i j + f i j u + f j u i := by
    unfold f t
    by_cases h1 : u = i
    · subst i; simp [h.loopless]
    by_cases h2 : i = j
    · subst j; simp [h.loopless]
    by_cases h3 : u = j
    · subst j; simp [h.loopless]
    rw [h.symm i u, h.symm j u, h.symm j i]
    rcases lt_or_gt_of_ne h1 with a | a <;>
      rcases lt_or_gt_of_ne h3 with b | b <;>
      rcases lt_or_gt_of_ne h2 with c | c
    · simp [a, b, c, not_lt_of_gt a, not_lt_of_gt b, not_lt_of_gt c]
    · simp [a, b, c, not_lt_of_gt a, not_lt_of_gt b, not_lt_of_gt c]
    · exact absurd (lt_trans a c) (not_lt_of_gt b)
    · simp [a, b, c, not_lt_of_gt a, not_lt_of_gt b, not_lt_of_gt c]; ring
    · simp [a, b, c, not_lt_of_gt a, not_lt_of_gt b, not_lt_of_gt c]; ring
    · exact absurd (lt_trans c a) (not_lt_of_gt b)
    · simp [a, b, c, not_lt_of_gt a, not_lt_of_gt b, not_lt_of_gt c]; ring
    · simp [a, b, c, not_lt_of_gt a, not_lt_of_gt b, not_lt_of_gt c]; ring
  have rot (g : V → V → V → ℤ) :
      (∑ u : V, ∑ i : V, ∑ j : V, g i j u) = ∑ u : V, ∑ i : V, ∑ j : V, g u i j := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have hsum : (∑ u : V, ∑ i : V, ∑ j : V, t u i j) =
      3 * ∑ u : V, ∑ i : V, ∑ j : V, f u i j := by
    simp_rw [part, sum_add_distrib]
    rw [rot f, rot (fun u i j => f i j u), rot f]
    ring
  exact ⟨∑ u : V, ∑ i : V, ∑ j : V, f u i j, hsum⟩

end Reg11

end

section
open Finset

variable {A : M} (h : Avoid A)
include h

theorem max12 (i : V) : deg A i ≤ 12 := by
  obtain ⟨u, _, hu⟩ := exists_max_image univ (deg A) univ_nonempty
  exact (hu i (mem_univ _)).trans (degreeCap h u fun j => hu j (mem_univ _))

theorem positiveDeficit (i : V) : 1 ≤ rowDeficit 3 9 A i := by
  have hn := row_deficit_nonnegative h i
  obtain ⟨s, hs⟩ := handshake_sub h univ
  change ∑ j, deg A j = s + s at hs
  rw [deficit_row_sum, hs] at hn ⊢
  have hp : deg A i ^ 2 % 2 = deg A i % 2 := by
    rw [sq, Int.mul_emod]
    have := Int.emod_nonneg (deg A i) (by decide : (2 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos (deg A i) (by decide : (0 : ℤ) < 2)
    interval_cases deg A i % 2 <;> decide
  omega

theorem regular_of_le11 (hm : ∀ i, deg A i ≤ 11) : ∀ i, deg A i = 11 := by
  let y (i : V) := 11 - deg A i
  let L := ∑ i, y i
  let R (i : V) := ∑ j, A i j * y j
  have yn (i) : 0 ≤ y i := sub_nonneg.mpr (hm i)
  have dy (i) : deg A i = 11 - y i := by unfold y; omega
  have total : L ≤ 4 := by
    have hu : ∑ i, beta 28 3 9 (deg A i) ≤ ∑ i, (3 - 12 * y i) := by
      apply sum_le_sum
      intro i _
      unfold beta
      rw [dy]
      have hp := convex_k (y i) 0
      push_cast
      nlinarith
    have hl := sum_le_sum (s := univ) (fun i _ => positiveDeficit h i)
    rw [global_deficit_sum 3 9 h.symm] at hl
    simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hu hl
    unfold L
    omega
  have ru (i) : R i ≤ L - y i := by
    have he : R i ≤ ∑ j, (y j - if j = i then y i else 0) := by
      apply sum_le_sum
      intro j _
      by_cases hj : j = i
      · subst j; simp [h.loopless]
      rcases h.binary i j with e | e <;> simp [e, hj, yn]
    simpa [sum_sub_distrib, L] using he
  have rd (i) : 1 ≤ 3 - L - 3 * y i - y i ^ 2 + 2 * R i := by
    have hd := positiveDeficit h i
    rw [deficit_row_sum] at hd
    have he : (∑ j, deg A j) = 308 - L := by
      simp only [dy, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, L]
      norm_num
    have hs : (∑ j, A i j * deg A j) = deg A i * 11 - R i := by
      simp only [dy, mul_sub, sum_sub_distrib, ← sum_mul]
      change deg A i * 11 - R i = _
      rw [dy]
    rw [he, hs, dy] at hd
    push_cast at hd
    linarith
  have yb (i) : y i = 0 ∨ (y i = 1 ∧ L = 4) := by
    have := ru i
    have := rd i
    have := yn i
    have hp : y i ≤ y i ^ 2 := by nlinarith [convex_k (y i) 0]
    omega
  intro v
  rcases yb v with hv | ⟨_, hl⟩
  · rw [dy, hv]; norm_num
  have rl (i) : 1 + 2 * y i ≤ R i := by
    have hi := rd i
    rcases yb i with e | ⟨e, _⟩ <;> rw [e] at hi ⊢ <;> norm_num at hi ⊢ <;> omega
  -- Count walks of length two from an ordinary vertex to the four exceptional vertices.
  have rb (i) : R i ≤ 1 + 2 * y i := by
    rcases yb i with e | ⟨e, _⟩
    case inr => have := ru i; omega
    have lower : deg A i + 2 * R i ≤ ∑ j, common A i j * y j := by
      calc
        _ = ∑ k, A i k * (1 + 2 * y k) := by
          simp only [R, deg, mul_add, mul_one, mul_left_comm (A i _) 2, sum_add_distrib, ← mul_sum]
        _ ≤ ∑ k, A i k * R k := sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (rl k) (by rcases h.binary i k with f | f <;> omega)
        _ = _ := by
          simp only [R, common, mul_sum, sum_mul, mul_assoc]
          exact sum_comm
    have upper : ∑ j, common A i j * y j ≤ ∑ j, (4 * y j - A i j * y j) := by
      apply sum_le_sum
      intro j _
      rcases yb j with ej | ⟨ej, _⟩
      · simp [ej]
      have hn : i ≠ j := by rintro rfl; omega
      rw [ej, mul_one, mul_one, mul_one]
      rcases h.binary i j with f | f
      · have hb := h.blue_cap i j hn f
        rw [blue_common_on_pair h i j hn, dy i, dy j, f] at hb
        omega
      · have := h.red_cap i j f
        omega
    rw [sum_sub_distrib, ← mul_sum] at upper
    change _ ≤ 4 * L - R i at upper
    rw [dy] at lower
    omega
  have rs : (∑ i, R i) = 10 * L := by
    unfold R L
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro j _
    have he : (∑ i, A i j) = deg A j := sum_congr rfl fun i _ => h.symm i j
    rw [← sum_mul, he, dy]
    rcases yb j with e | ⟨e, _⟩ <;> simp [e]
  have final := sum_le_sum (s := univ) (fun i _ => rb i)
  rw [rs, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at final
  unfold L at *
  omega
