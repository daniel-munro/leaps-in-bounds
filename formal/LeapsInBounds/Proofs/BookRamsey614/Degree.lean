module

public import LeapsInBounds.Proofs.BookRamsey614.CutTheory.Cut
public import LeapsInBounds.Proofs.BookRamseyRow4.RedDeficit

@[expose] public section

/-!
# From the rooted cut to a bound on the maximum degree
-/

namespace LeapsInBounds.Proofs.BookRamsey614

open LeapsInBounds.Proofs.BookRamsey614.CutTheory (W rooted_row k4_sum two_page_bound)
open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 41
variable {A : V → V → ℤ}

def step (k : ℤ) := k - 9
def bound (k : ℤ) := W 14 41 k (step k) 5 k + 1
def slope (k : ℤ) := 2 * k * (k - 6 - step k)
def ok (k : ℤ) : Prop :=
  0 ≤ slope k ∧ bound k ≤ slope k * (2*k-38) ∧ 7*bound k ≤ slope k * (4*k-67) ∧
  ∀ u : Fin 6, W 14 41 k (step k) u k + 1 ≤ bound k ∧
    ((u : ℤ) ≤ 1 → W 14 41 k (step k) u k < 0)
instance (k : ℤ) : Decidable (ok k) := by unfold ok; infer_instance

theorem screen {k : ℤ} (lo : 20 ≤ k) (hi : k ≤ 40) : ok k := by
  have t : ∀ v : Fin 21, ok ((v : ℤ) + 20) := by decide +kernel
  let v : Fin 21 := ⟨(k-20).toNat, by omega⟩
  have e : (v : ℤ) + 20 = k := by dsimp [v]; omega
  exact e ▸ t v

theorem value_bound {k a d : ℤ} (lo : 20 ≤ k) (hi : k ≤ 40)
    (ha : 0 ≤ a) (ha' : a ≤ 5) (hd : d ≤ k) :
    W 14 41 k (step k) a d + 1 ≤ bound k - slope k * (k-d) ∧
    (0 < W 14 41 k (step k) a d + 1 → 2 ≤ a ∧ 38 < k+d) := by
  obtain ⟨hs,hc,_,hw⟩ := screen lo hi
  let u : Fin 6 := ⟨a.toNat, by omega⟩
  have eu : (u : ℤ) = a := by dsimp [u]; omega
  have hf := hw u
  rw [eu] at hf
  have m : 0 ≤ 2*k*(5-a)*(k-d) := by
    have : 0 ≤ 5-a := by omega
    have : 0 ≤ k-d := by omega
    positivity
  have id : W 14 41 k (step k) a d =
      W 14 41 k (step k) a k - slope k * (k-d) - 2*k*(5-a)*(k-d) := by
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
    have v := mul_le_mul_of_nonneg_left (show 2*k-38 ≤ k-d by omega) hs
    linarith [hf.1]

def val (A : V → V → ℤ) (o x : V) : ℤ :=
  W 14 41 (deg A o) (step (deg A o)) (common A o x) (deg A x) + 1

theorem degree_hi (h : Avoiding 5 13 A) (x : V) : deg A x ≤ 40 := by
  rw [← card_redNeighbors h x]
  have hs : redNeighbors A x ⊆ univ.erase x := by
    intro y hy
    exact mem_erase.mpr ⟨(red_ne h (mem_redNeighbors.mp hy)).symm,mem_univ _⟩
  have := card_le_card hs
  rw [card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] at this
  omega

theorem value_at (h : Avoiding 5 13 A) {o : V} (hm : ∀ z, deg A z ≤ deg A o)
    (lo : 20 ≤ deg A o) {x : V} (hx : A o x = 1) :
    val A o x ≤ bound (deg A o) - slope (deg A o) * (deg A o - deg A x) ∧
    (0 < val A o x → 2 ≤ common A o x ∧ 38 < deg A o + deg A x) :=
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

theorem local_charge (h : Avoiding 5 13 A) {o : V} (hm : ∀ z, deg A z ≤ deg A o)
    (lo : 20 ≤ deg A o) {x : V} (hx : A o x = 1) :
    5 * max (val A o x) 0 ≤ ∑ y ∈ redCommon A o x, max (-val A o y) 0 := by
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
      · have v := two_page_bound 14 h hx oy oz xy xz e ne
        linarith [h.red_cap _ _ hx, h.red_cap _ _ oy, h.red_cap _ _ oz]
      · exact e
    have u := k4_sum h hx oy oz xy xz yz
    norm_num at u
    obtain ⟨hs,_,hc,_⟩ := screen lo (degree_hi h o)
    have bd := mul_le_mul_of_nonneg_left
      (show 4*deg A o-67 ≤ 5*(deg A o - deg A x) + (deg A o - deg A y) + (deg A o - deg A z)
        by linarith [hm x]) hs
    have v := pair_lower _ (fun i => max (-val A o i) 0) (fun _ => le_max_right _ _) hy hz ne
    linarith only [v, le_max_left (-val A o y) 0, le_max_left (-val A o z) 0, bx,
      (value_at h hm lo oy).1, (value_at h hm lo oz).1, bd, hc]
  · rw [max_eq_right (le_of_not_gt hp),mul_zero]
    exact sum_nonneg fun _ _ => le_max_right _ _

theorem swap_row (h : Avoiding 5 13 A) (o : V) (f : V → ℤ) :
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

theorem max_degree (h : Avoiding 5 13 A) (o : V) (hm : ∀ z, deg A z ≤ deg A o) :
    deg A o ≤ 19 := by
  by_contra! hn
  have lo : 20 ≤ deg A o := by omega
  let H := redNeighbors A o
  let pos := fun x => max (val A o x) 0
  let neg := fun x => max (-val A o x) 0
  have p : 5 * (∑ x ∈ H, pos x) ≤ 5 * (∑ y ∈ H, neg y) := by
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
  let w := fun x => W 14 41 (deg A o) (step (deg A o)) (common A o x) (deg A x)
  have wr : 0 ≤ ∑ x ∈ H, w x := by
    have sr : ∑ x ∈ H, w x = ∑ x, A o x * w x := by
      unfold H redNeighbors
      rw [sum_filter]
      refine sum_congr rfl ?_
      intro x _
      rcases h.binary o x with e|e <;> simp [e]
    rw [sr]
    exact rooted_row 14 h o _
  change ∑ x ∈ H, (w x + 1) ≤ 0 at bad
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, show (H.card : ℤ) = _ from card_redNeighbors h o] at bad
  omega

theorem max_lower (h : Avoiding 5 13 A) (o : V) (hm : ∀ z, deg A z ≤ deg A o) :
    18 ≤ deg A o := by
  by_contra! ne
  have up : deg A o ≤ 17 := by omega
  have z : (∑ i, beta 41 5 13 (deg A i)) < 0 := by
    apply sum_neg _ univ_nonempty
    intro i _
    unfold beta; norm_num
    nlinarith [hm i, sq_nonneg (17-deg A i)]
  rw [← global_deficit_sum _ _ h.symm] at z
  exact (not_lt_of_ge (sum_nonneg fun i _ => row_deficit_nonnegative h i)) z

theorem local_sum (h : Avoiding 5 13 A) (o y : V) (f : V → ℤ) :
    (∑ z ∈ redCommon A o y, f z) = ∑ z ∈ redNeighbors A o, A y z * f z := by
  have e : redCommon A o y = (redNeighbors A o).filter (fun z => A y z = 1) := by
    ext z; simp
  rw [e,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  rcases h.binary y z with e|e <;> simp [e]

end LeapsInBounds.Proofs.BookRamsey614
