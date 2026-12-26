module

public import LeapsInBounds.Proofs.BookRamsey520.Cut

@[expose] public section

/-!
# From the rooted cut to a bound on the maximum degree
-/

namespace LeapsInBounds.Proofs.BookRamsey520

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 50
variable {A : V → V → ℤ}


def step (k : ℤ) := if k = 20 then (10 : ℤ) else k - 9
def bound (k : ℤ) := W 20 50 k (step k) 4 k + 1
def slope (k : ℤ) := 2 * k * (k - 5 - step k)
def ok (k : ℤ) : Prop :=
  0 ≤ slope k ∧ bound k ≤ slope k * (2*k-39) ∧ 6*bound k ≤ slope k * (4*k-70) ∧
  ∀ u : Fin 5, W 20 50 k (step k) u k + 1 ≤ bound k ∧
    ((u : ℤ) ≤ 1 → W 20 50 k (step k) u k < 0)
instance (k : ℤ) : Decidable (ok k) := by unfold ok; infer_instance

theorem screen {k : ℤ} (lo : 20 ≤ k) (hi : k ≤ 49) : ok k := by
  have t : ∀ v : Fin 30, ok ((v : ℤ) + 20) := by decide +kernel
  let v : Fin 30 := ⟨(k-20).toNat, by omega⟩
  have e : (v : ℤ) + 20 = k := by dsimp [v]; omega
  exact e ▸ t v

theorem value_bound {k a d : ℤ} (lo : 20 ≤ k) (hi : k ≤ 49)
    (ha : 0 ≤ a) (ha' : a ≤ 4) (hd : d ≤ k) :
    W 20 50 k (step k) a d + 1 ≤ bound k - slope k * (k-d) ∧
    (0 < W 20 50 k (step k) a d + 1 → 2 ≤ a ∧ 39 < k+d) := by
  obtain ⟨hs,hc,_,hw⟩ := screen lo hi
  let u : Fin 5 := ⟨a.toNat, by omega⟩
  have eu : (u : ℤ) = a := by dsimp [u]; omega
  have hf := hw u
  rw [eu] at hf
  have m : 0 ≤ 2*k*(4-a)*(k-d) := by
    have : 0 ≤ 4-a := by omega
    have : 0 ≤ k-d := by omega
    positivity
  have id : W 20 50 k (step k) a d =
      W 20 50 k (step k) a k - slope k * (k-d) - 2*k*(4-a)*(k-d) := by
    unfold W slope; ring
  constructor
  · linarith [hf.1]
  intro hp
  constructor
  · by_contra! e
    have v := hf.2 (by omega)
    have v' := mul_nonneg hs (sub_nonneg.mpr hd)
    linarith
  · by_contra! e
    have v := mul_le_mul_of_nonneg_left (show 2*k-39 ≤ k-d by omega) hs
    linarith [hf.1]

def val (A : V → V → ℤ) (o x : V) : ℤ :=
  W 20 50 (deg A o) (step (deg A o)) (common A o x) (deg A x) + 1

theorem degree_hi (h : Avoiding 4 19 A) (x : V) : deg A x ≤ 49 := by
  rw [← card_redNeighbors h x]
  have hs : redNeighbors A x ⊆ univ.erase x := by
    intro y hy
    exact mem_erase.mpr ⟨(red_ne h (mem_redNeighbors.mp hy)).symm,mem_univ _⟩
  have := card_le_card hs
  rw [card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] at this
  omega

theorem value_at (h : Avoiding 4 19 A) {o : V} (hm : ∀ z, deg A z ≤ deg A o)
    (lo : 20 ≤ deg A o) {x : V} (hx : A o x = 1) :
    val A o x ≤ bound (deg A o) - slope (deg A o) * (deg A o - deg A x) ∧
    (0 < val A o x → 2 ≤ common A o x ∧ 39 < deg A o + deg A x) :=
  value_bound lo (degree_hi h o) (by rw [← card_redCommon h]; omega) (h.red_cap _ _ hx) (hm _)

theorem pair_lower {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i, 0 ≤ f i) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    f i + f j ≤ ∑ u ∈ s, f u := by
  have sub : ({i,j} : Finset ι) ⊆ s := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  simpa [hne] using sum_le_sum_of_subset_of_nonneg sub
    (f := f) (fun z _ _ => hf z)

theorem local_charge (h : Avoiding 4 19 A) {o : V} (hm : ∀ z, deg A z ≤ deg A o)
    (lo : 20 ≤ deg A o) {x : V} (hx : A o x = 1) :
    4 * max (val A o x) 0 ≤ ∑ y ∈ redCommon A o x, max (-val A o y) 0 := by
  by_cases hp : 0 < val A o x
  · rw [max_eq_left hp.le]
    obtain ⟨bx,px⟩ := value_at h hm lo hx
    obtain ⟨hq,hk⟩ := px hp
    rw [← card_redCommon h] at hq
    obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp (show 1 < (redCommon A o x).card by omega)
    obtain ⟨oy,xy⟩ := mem_redCommon.mp hy
    obtain ⟨oz,xz⟩ := mem_redCommon.mp hz
    have yz : A y z = 1 := by
      rcases h.binary y z with e|e
      · have v := two_page_bound 20 h hx oy oz xy xz e ne
        linarith [h.red_cap _ _ hx, h.red_cap _ _ oy, h.red_cap _ _ oz]
      · exact e
    have u := k4_sum h hx oy oz xy xz yz
    norm_num at u
    obtain ⟨hs,_,hc,_⟩ := screen lo (degree_hi h o)
    have bd := mul_le_mul_of_nonneg_left
      (show 4*deg A o-70 ≤ 4*(deg A o - deg A x) + (deg A o - deg A y) + (deg A o - deg A z)
        by linarith [hm x]) hs
    have v := pair_lower _ (fun i => max (-val A o i) 0) (fun _ => le_max_right _ _) hy hz ne
    linarith only [v, le_max_left (-val A o y) 0, le_max_left (-val A o z) 0, bx,
      (value_at h hm lo oy).1, (value_at h hm lo oz).1, bd, hc]
  · rw [max_eq_right (le_of_not_gt hp),mul_zero]
    exact sum_nonneg fun _ _ => le_max_right _ _


theorem swap_row (h : Avoiding 4 19 A) (o : V) (f : V → ℤ) :
    (∑ x ∈ redNeighbors A o, ∑ y ∈ redCommon A o x, f y) =
    ∑ y ∈ redNeighbors A o, common A o y * f y := by
  have flip (x : V) : redCommon A o x = (redNeighbors A o).filter (fun y => A y x = 1) := by
    ext y
    simp [h.symm y x]
  have fwd (y : V) : redCommon A o y = (redNeighbors A o).filter (fun x => A y x = 1) := by
    ext x
    simp
  simp_rw [flip, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro y _
  rw [← sum_filter, ← fwd y, sum_const, nsmul_eq_mul, card_redCommon h]

theorem max_degree (h : Avoiding 4 19 A) (o : V) (hm : ∀ z, deg A z ≤ deg A o) :
    deg A o ≤ 19 := by
  by_contra! hn
  have lo : 20 ≤ deg A o := by omega
  let H := redNeighbors A o
  let pos := fun x => max (val A o x) 0
  let neg := fun x => max (-val A o x) 0
  have p : 4 * (∑ x ∈ H, pos x) ≤ 4 * (∑ y ∈ H, neg y) := by
    rw [mul_sum, mul_sum]
    calc
      _ ≤ ∑ x ∈ H, ∑ y ∈ redCommon A o x, neg y :=
        sum_le_sum fun _ hx => local_charge h hm lo (mem_redNeighbors.mp hx)
      _ = ∑ y ∈ H, common A o y * neg y := swap_row h o neg
      _ ≤ _ := sum_le_sum fun _ hy => mul_le_mul_of_nonneg_right
        (h.red_cap _ _ (mem_redNeighbors.mp hy)) (le_max_right _ _)
  have identity (x : V) : val A o x = pos x - neg x := by dsimp [pos, neg]; omega
  have bad : (∑ x ∈ H, val A o x) ≤ 0 := by
    simp_rw [identity]
    rw [sum_sub_distrib]
    omega
  let w := fun x => W 20 50 (deg A o) (step (deg A o)) (common A o x) (deg A x)
  have wr : 0 ≤ ∑ x ∈ H, w x := by
    have sr : ∑ x ∈ H, w x = ∑ x, A o x * w x := by
      unfold H redNeighbors
      rw [sum_filter]
      refine sum_congr rfl ?_
      intro x _
      rcases h.binary o x with e|e <;> simp [e]
    rw [sr]
    exact rooted_row 20 h o _
  change ∑ x ∈ H, (w x + 1) ≤ 0 at bad
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, show (H.card : ℤ) = _ from card_redNeighbors h o] at bad
  omega

-- Handshake lemma adapted from BookRamseyRow4.Local20 (MIT, Daniel Munro).
theorem even_sym_sum {M : ℕ} (f : Fin M → Fin M → ℤ) (hs : ∀ x w, f x w = f w x) (h0 : ∀ x, f x x = 0) :
    Even (∑ x, ∑ w, f x w) := by
  have key : ∀ x w, f x w = (if x < w then f x w else 0) + (if w < x then f x w else 0) := by
    intro x w
    rcases lt_trichotomy x w with hlt | heq | hgt
    · simp [hlt, not_lt.mpr hlt.le]
    · subst heq; simp [h0]
    · simp [hgt, not_lt.mpr hgt.le]
  have e2 : (∑ x, ∑ w, if w < x then f x w else 0) = ∑ x, ∑ w, if x < w then f x w else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun w _ => by rw [hs]))
  have : (∑ x, ∑ w, f x w) = (∑ x, ∑ w, if x < w then f x w else 0) + ∑ x, ∑ w, if w < x then f x w else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun w _ => key x w)
  rw [this, e2]
  exact ⟨_, rfl⟩


theorem low_clique (h : Avoiding 4 19 A) (w : V → ℤ) (hw : ∀ i, 0 ≤ w i)
    (bd : ∀ i, 18 ≤ deg A i) (cap : (∑ i, w i) ≤ 8)
    (hi : ∀ i, 0 < w i → 3 + ∑ j, w j ≤ 2 * ∑ j, A i j * w j)
    (x : V) (hx : 0 < w x) : False := by
  have exy : ∃ y, 0 < w y ∧ A x y = 1 := by
    by_contra! hh
    have z : (∑ j, A x j * w j) ≤ 0 := by
      refine sum_nonpos fun j _ => ?_
      rcases h.binary x j with e | e
      · simp [e]
      · have a : w j ≤ 0 := le_of_not_gt fun p => hh j p e
        simpa [e] using a
    have sn : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw i
    linarith [hi x hx]
  obtain ⟨y,hy,xy⟩ := exy
  have exz : ∃ z, 0 < w z ∧ A x z = 1 ∧ A y z = 1 := by
    by_contra! hh
    have z : (∑ j, (A x j * w j + A y j * w j)) ≤ ∑ j, w j := by
      refine sum_le_sum fun j _ => ?_
      by_cases hp : 0 < w j
      · have m : A x j + A y j ≤ 1 := by
          rcases h.binary x j with e|e
          · have bY := h.binary y j; omega
          · have nn := hh j hp e
            have bY := h.binary y j
            omega
        rw [← add_mul]
        exact mul_le_of_le_one_left (hw j) m
      · have a := hw j
        rw [show w j = 0 by omega]; simp
    rw [sum_add_distrib] at z
    linarith [hi x hx,hi y hy]
  obtain ⟨z,hz,xz,yz⟩ := exz
  have cover : (∑ j, (A x j * w j + A y j * w j + A z j * w j)) ≤ ∑ j, 2*w j := by
    refine sum_le_sum fun j _ => ?_
    have neq : A x j = 1 → A y j = 1 → A z j = 1 → False := by
      intro xj yj zj
      have u := k4_sum h xy xz xj yz yj zj
      norm_num at u
      linarith [bd x,bd y,bd z,bd j]
    have m : A x j + A y j + A z j ≤ 2 := by
      rcases h.binary x j with e|e <;> rcases h.binary y j with f|f <;>
        rcases h.binary z j with g|g <;> first | omega | exact (neq e f g).elim
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right m (hw j)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at cover
  linarith [hi x hx,hi y hy,hi z hz]

theorem regular (h : Avoiding 4 19 A) (v : V) : deg A v = 19 := by
  obtain ⟨o,_,hm⟩ := exists_max_image univ (deg A) univ_nonempty
  have m := max_degree h o (fun z => hm z (mem_univ z))
  have bd (i : V) : deg A i ≤ 19 := (hm i (mem_univ i)).trans m
  let w := fun i => 19 - deg A i
  have hw (i : V) : 0 ≤ w i := sub_nonneg.mpr (bd i)
  have deficit : 0 ≤ ∑ i, beta 50 4 19 (deg A i) := by
    rw [← global_deficit_sum _ _ h.symm]
    exact sum_nonneg fun i _ => row_deficit_nonnegative h i
  have summ : 0 ≤ ∑ i, (4 - 21*w i) := by
    refine deficit.trans (sum_le_sum fun i _ => ?_)
    unfold beta
    norm_num
    have key : w i ≤ w i ^ 2 := by
      rcases eq_or_lt_of_le (hw i) with e|e
      · rw [← e]; norm_num
      · have one : 1 ≤ w i := by omega
        nlinarith
    dsimp [w] at key ⊢
    linarith
  have cap : (∑ i, w i) ≤ 8 := by
    rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at summ
    obtain ⟨z,hz⟩ := even_sym_sum A h.symm h.loopless
    have ev : (∑ i, w i) = 950 - (z+z) := by
      simp only [w,deg,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hz]
      norm_num
    omega
  have id (i : V) : rowDeficit 4 19 A i =
      4-6*w i-(w i)^2 - (∑ j, w j) + 2*(∑ j, A i j * w j) := by
    rw [deficit_row_sum]
    simp only [w, mul_sub, sum_sub_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, show (∑ j, A i j) = deg A i from rfl]
    ring
  have small (i : V) : w i ≤ 1 := by
    have t : (∑ j, A i j * w j) ≤ ∑ j, w j := sum_le_sum fun j _ =>
      mul_le_of_le_one_left (hw j) (by have := h.binary i j; omega)
    by_contra! e
    have u : 2 ≤ w i := by omega
    nlinarith only [t, cap, id i, row_deficit_nonnegative h i, u, sq_nonneg (w i - 2)]
  have lo (i : V) : 18 ≤ deg A i := by have := small i; unfold w at this; omega
  have hi (i : V) (e : 0 < w i) : 3 + ∑ j, w j ≤ 2 * ∑ j, A i j * w j := by
    have a := id i
    rw [show w i = 1 by have := small i; omega] at a
    linarith only [a,row_deficit_nonnegative h i]
  by_contra hn
  exact low_clique h w hw lo cap hi v (by unfold w; have := bd v; omega)

end LeapsInBounds.Proofs.BookRamsey520
