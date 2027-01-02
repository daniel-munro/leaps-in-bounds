import LeapsInBounds.Proofs.ZJCharges

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
namespace Span
set_option maxHeartbeats 5000000
set_option maxRecDepth 25000

variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}


theorem restrict_meet (h : Rich M) (a : A ⊆ marked (flipBoard M) univ j) :
    ClearRect (flipBoard M) 4 5 (univ.erase j) A ∧
    mass (flipBoard M) (univ.erase j) A = delta M A + 11*A.card := by
  have r : marked (flipBoard M) A j = A := by
    ext i
    exact ⟨fun t => mk_sub _ _ _ t,fun t => in_mk.mpr ⟨t,(in_mk.mp (a t)).2⟩⟩
  refine ⟨sub_mass (pick (m:=4) (turn h.cl) (mem_univ j)) (Subset.refl _) a,?_⟩
  rw [erase_mass _ _ _ (mem_univ j),r,delta_mass,mass_flip]
  omega

theorem part6 (h : Rich M) (a : A ⊆ marked (flipBoard M) univ j)
    (d : 12 ≤ A.card) : delta M A ≤ 6 := by
  obtain ⟨c,r⟩ := restrict_meet h a
  have e := projectLarge h.given c (by rw [card_erase_of_mem (mem_univ _)];decide) d
  rw [r] at e
  omega

def pays (M : Large) (d : ℕ) : ℤ :=
  6 + 2*small d + negFee d - if strong M then tall d else 0

theorem local_fee (h : Rich M) (j : I) :
    delta M (marked (flipBoard M) univ j) ≤ pays M (lineDeg (flipBoard M) j) := by
  let A := marked (flipBoard M) univ j
  change delta M A ≤ pays M A.card
  have c := restrict_meet (M:=M) (j:=j) h (Subset.refl A)
  unfold pays small negFee tall
  by_cases d : A.card < 12
  · have e := smallCap h.given c.1 (by rw [card_erase_of_mem (mem_univ _)];decide) d
    rw [c.2] at e
    unfold negFee small at e
    split_ifs <;> omega
  · have u := part6 (j:=j) h (Subset.refl A) (by omega)
    by_cases g : strong M ∧ 12 < A.card
    · have := sharpen g.1 (show 13 ≤ A.card from g.2)
        (fun _ s => part6 (j:=j) h s)
      split_ifs <;> omega
    · by_cases t : strong M
      · have : A.card ≤ 12 := le_of_not_gt fun gt => g ⟨t,gt⟩
        split_ifs <;> omega
      · rw [ite_eq_right t]
        split_ifs <;> omega

theorem hit_tall (i : I) (d : lineDeg M i = 11) (t : 9 ≤ total (flipBoard M) tall) :
    ∃ j ∈ marked M univ i, 12 < lineDeg (flipBoard M) j := by
  by_contra! bad
  have a (j : I) (_ : j ∈ (univ:F)) :
      (if j ∈ marked M univ i then (1:ℤ) else 0) + tall (lineDeg (flipBoard M) j) ≤ 1 := by
    unfold tall
    split_ifs with x y
    · have := bad j x
      omega
    all_goals decide
  have z := sum_le_sum a
  rw [sum_add_distrib,sum_boole,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] at z
  have e : (univ.filter fun j => j ∈ marked M univ i) = marked M univ i := by ext; simp
  rw [e] at z
  unfold lineDeg at d
  unfold total at t
  omega

def gain (M : Large) : Prop :=
  ¬strong M ∧ total M small = 1 ∧ 9 ≤ total (flipBoard M) tall

instance (M : Large) : Decidable (gain M) := by unfold gain;infer_instance

theorem strict_line (h : Rich M) (g : gain M) :
    ∃ j, delta M (marked (flipBoard M) univ j) < pays M (lineDeg (flipBoard M) j) := by
  obtain ⟨weakM,one,nine⟩ := g
  have x : ∃ i, lineDeg M i = 11 := by
    by_contra! bad
    simp [total,small,bad] at one
  obtain ⟨i,di⟩ := x
  obtain ⟨j,jm,dj⟩ := hit_tall i di nine
  refine ⟨j,?_⟩
  have hi : i ∈ marked (flipBoard M) univ j := in_mk.mpr ⟨mem_univ _,(in_mk.mp jm).2⟩
  have u := part6 h (erase_subset i (marked (flipBoard M) univ j)) (by
    rw [card_erase_of_mem hi]
    unfold lineDeg at dj
    omega)
  unfold delta at u ⊢
  rw [←sum_erase_add _ _ hi,di]
  unfold drift at u
  unfold pays negFee small drift
  rw [ite_eq_right weakM]
  split_ifs <;> omega

theorem one_side (h : Rich M) :
    104 + 2 * total M extraUnits + total M negFee + (if gain M then 1 else 0) ≤
      102 + 2 * total (flipBoard M) small + total (flipBoard M) negFee -
      (if strong M then total (flipBoard M) tall else 0) := by
  have a : (∑ j, delta M (marked (flipBoard M) univ j)) + (if gain M then 1 else 0) ≤
      ∑ j, pays M (lineDeg (flipBoard M) j) := by
    by_cases g : gain M
    · rw [ite_eq_left g]
      apply Int.add_one_le_of_lt
      obtain ⟨j,e⟩ := strict_line h g
      exact sum_lt_sum (fun y _ => local_fee h y) ⟨j,mem_univ _,e⟩
    · rw [ite_eq_right g,add_zero]
      exact sum_le_sum fun j _ => local_fee h j
  have e := (add_le_add (account M) (le_refl _)).trans a
  have k := surplus h
  unfold pays at e
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin] at e
  unfold total at *
  by_cases g : strong M
  · simp only [ite_eq_left g] at e ⊢
    omega
  · simp only [ite_eq_right g,sum_const_zero] at e ⊢
    omega

def balance (M : Large) : ℤ :=
    2 * total M small - 2 * total M extraUnits -
    (if strong (flipBoard M) then total M tall else 0)

theorem balance_max (h : Rich M) :
    balance M ≤ (if strong M then (if strong (flipBoard M) then -4 else 9)
        else if strong (flipBoard M) then -7 else 2) := by
  have e := lower_charge h
  have t := empty_count M
  have l : 0 ≤ total M zeroAt := sum_nonneg (fun i _ => by unfold zeroAt;split <;> decide)
  have u : 0 ≤ total M extraUnits := sum_nonneg (fun _ _ => Int.natCast_nonneg _)
  unfold balance strong
  split_ifs <;> omega

theorem no_rich (h : Rich M) : False := by
  have a := one_side h
  have b := one_side (flip_rich h)
  have l := balance_max h
  have r := balance_max (flip_rich h)
  have f : flipBoard (flipBoard M) = M := rfl
  unfold balance at l r
  rw [f] at b r
  have p : 0 ≤ (if gain M then 1 else (0:ℤ)) := by split <;> decide
  have q : 0 ≤ (if gain (flipBoard M) then 1 else (0:ℤ)) := by split <;> decide
  by_cases x : strong M <;> by_cases y : strong (flipBoard M) <;>
    simp only [x,y,ite_true,ite_false] at a b l r
  all_goals try omega
  have i := lower_charge h
  have j := lower_charge (flip_rich h)
  have u : 0 ≤ total M extraUnits := sum_nonneg (fun _ _ => Int.natCast_nonneg _)
  have v : 0 ≤ total (flipBoard M) extraUnits := sum_nonneg (fun _ _ => Int.natCast_nonneg _)
  have g : gain M := by
    refine ⟨x,?_ ,?_⟩ <;> unfold strong at x y <;> omega
  rw [ite_eq_left g] at a
  omega

theorem upper_from_rectangles (b : Bounds) : UpperBound 17 5 211 := by
  intro M e
  by_contra! bad
  exact no_rich (M:=M) ⟨b,is_rect (free_clear e),by rw [←count_mass];omega⟩

end Span

end LeapsInBounds.Proofs.EdgeNeighborhood
