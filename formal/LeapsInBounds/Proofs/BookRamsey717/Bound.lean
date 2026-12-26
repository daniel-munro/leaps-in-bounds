module
public import LeapsInBounds.Proofs.BookRamsey717.Cases0
public import LeapsInBounds.Proofs.BookRamsey717.Cases1
public import LeapsInBounds.Proofs.BookRamsey717.SixCases
public import LeapsInBounds.Proofs.BookRamsey717.Count
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
@[expose] public section
open Finset LeapsInBounds.BookRamsey LeapsInBounds.Proofs.BookRamseyClasses
open LeapsInBounds.Proofs.BookRamseyRooted
namespace LeapsInBounds.Proofs.BookRamsey717
theorem sixNeg : ∀ w : ℕ, w ≤ 48 → cb w 49 6 (fun i => sixB.getD i 0) < 0 := by
  intro w h
  have l : 0 ≤ w := Nat.zero_le w
  interval_cases w <;> decide +kernel
theorem degree_sum {G : SimpleGraph (Fin 49)} [DecidableRel G.Adj] :
    ((∀ x, 20 ≤ G.degree x) → (∀ x, G.degree x ≤ 21) →
      (univ.filter fun x => G.degree x < 21).card % 2 = 1)
    ∧ ((∀ x, 21 ≤ G.degree x) → (∀ x, G.degree x ≤ 21) → False) := by
  have s := G.sum_degrees_eq_twice_card_edges
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have e : ∀ x, G.degree x + (if G.degree x < 21 then 1 else 0) = 21 := fun x => by
      have := a x; have := b x; split <;> omega
    have t := sum_congr (s₁ := univ) rfl fun x _ => e x
    rw [sum_add_distrib, sum_boole, sum_const, card_univ, Fintype.card_fin, s, Nat.cast_id] at t
    simp only [smul_eq_mul] at t
    omega
  · have e : ∀ x, G.degree x = 21 := fun x => le_antisymm (b x) (a x)
    rw [sum_congr rfl fun x _ => e x, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at s
    omega
set_option maxHeartbeats 0 in
theorem upper :
    UpperBound 7 17 49 := by
  intro G
  classical
  by_contra h
  rw [not_or] at h
  obtain ⟨hr, hb⟩ := h
  obtain ⟨v, -, hv⟩ := exists_max_image (univ : Finset (Fin 49)) (fun x => G.degree x) ⟨0, mem_univ _⟩
  obtain ⟨u, -, hu⟩ := exists_min_image (univ : Finset (Fin 49)) (fun x => G.degree x) ⟨0, mem_univ _⟩
  obtain ⟨D, hD⟩ : ∃ D, G.degree v = D := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, G.degree u = e := ⟨_, rfl⟩
  have hmax : ∀ x, G.degree x ≤ D := fun x => hD ▸ hv x (mem_univ _)
  have hmin : ∀ x, e ≤ G.degree x := fun x => he ▸ hu x (mem_univ _)
  have hlow := degree_ge G hr hb hmax u (by norm_num : 1 ≤ 7) (by norm_num : 1 ≤ 17)
  rw [he] at hlow
  have eD : e ≤ D := he ▸ hmax u
  have lo : 16 ≤ D := by
    by_contra c
    exact small_degree (m := 7) G hb hmax v hD (by omega) (by omega)
  have hi : D ≤ 30 := by
    by_contra c
    exact large_degree G hr hb v (by omega) (by norm_num : 1 ≤ 7)
  have hand := degree_sum (G := G)
  interval_cases D
  · exact no_root (z := 5) (m := 7) (n := 17) (d := 16) (lo := 15) (hi := 16) G xmax_16 hr hb v hD (fun x _ => by have := hmin x; omega) (fun x _ => hmax x)
  · exact no_root (z := 5) (m := 7) (n := 17) (d := 17) (lo := 14) (hi := 17) G xmax_17 hr hb v hD (fun x _ => by have := hmin x; omega) (fun x _ => hmax x)
  · exact no_root (z := 5) (m := 7) (n := 17) (d := 18) (lo := 13) (hi := 18) G xmax_18 hr hb v hD (fun x _ => by have := hmin x; omega) (fun x _ => hmax x)
  · exact no_root (z := 5) (m := 7) (n := 17) (d := 19) (lo := 12) (hi := 19) G xmax_19 hr hb v hD (fun x _ => by have := hmin x; omega) (fun x _ => hmax x)
  · exact no_root (z := 5) (m := 7) (n := 17) (d := 20) (lo := 11) (hi := 20) G xmax_20 hr hb v hD (fun x _ => by have := hmin x; omega) (fun x _ => hmax x)
  · have e10 : 10 ≤ e := by omega
    interval_cases e
    · exact no_root (z := 5) (m := 7) (n := 17) (d := 10) (lo := 10) (hi := 21) G xmin_21_10 hr hb u he (fun x _ => hmin x) (fun x _ => hmax x)
    · exact no_root (z := 5) (m := 7) (n := 17) (d := 11) (lo := 11) (hi := 21) G xmin_21_11 hr hb u he (fun x _ => hmin x) (fun x _ => hmax x)
    · exact no_root (z := 5) (m := 7) (n := 17) (d := 12) (lo := 12) (hi := 21) G xmin_21_12 hr hb u he (fun x _ => hmin x) (fun x _ => hmax x)
    · exact no_root (z := 5) (m := 7) (n := 17) (d := 13) (lo := 13) (hi := 21) G xmin_21_13 hr hb u he (fun x _ => hmin x) (fun x _ => hmax x)
    · exact no_root (z := 5) (m := 7) (n := 17) (d := 14) (lo := 14) (hi := 21) G xmin_21_14 hr hb u he (fun x _ => hmin x) (fun x _ => hmax x)
    · exact no_root (z := 5) (m := 7) (n := 17) (d := 15) (lo := 15) (hi := 21) G xmin_21_15 hr hb u he (fun x _ => hmin x) (fun x _ => hmax x)
    · exact no_root (z := 5) (m := 7) (n := 17) (d := 16) (lo := 16) (hi := 21) G xmin_21_16 hr hb u he (fun x _ => hmin x) (fun x _ => hmax x)
    · exact no_root (z := 5) (m := 7) (n := 17) (d := 17) (lo := 17) (hi := 21) G xmin_21_17 hr hb u he (fun x _ => hmin x) (fun x _ => hmax x)
    · exact no_root (z := 5) (m := 7) (n := 17) (d := 18) (lo := 18) (hi := 21) G xmin_21_18 hr hb u he (fun x _ => hmin x) (fun x _ => hmax x)
    · exact no_root (z := 5) (m := 7) (n := 17) (d := 19) (lo := 19) (hi := 21) G xmin_21_19 hr hb u he (fun x _ => hmin x) (fun x _ => hmax x)
    · have par := hand.1 hmin hmax
      obtain ⟨w, hw⟩ : ∃ w, (univ.filter fun x => G.degree x < 21).card = w := ⟨_, rfl⟩
      rw [hw] at par
      have w0 : 0 < w := hw ▸ card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
      have w48 : w ≤ 48 := by
        have : (univ.filter fun x => G.degree x < 21) ⊆ univ.erase v := fun x hx =>
          mem_erase.mpr ⟨fun c => by have := (mem_filter.mp hx).2; rw [c] at this; omega, mem_univ _⟩
        have := card_le_card this
        rw [hw, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
        exact this
      interval_cases w
      · obtain ⟨z, hz⟩ := card_eq_one.mp hw
        have zm : z ∈ univ.filter fun x => G.degree x < 21 := by rw [hz]; exact mem_singleton_self _
        have zd : G.degree z = 20 := by have := (mem_filter.mp zm).2; have := hmin z; omega
        refine no_hand G hr hb z zd fun x ne => ?_
        have : x ∉ univ.filter fun x => G.degree x < 21 := by rw [hz, mem_singleton]; exact ne
        rw [mem_filter, not_and] at this
        have := this (mem_univ _); have := hmax x; omega
      · omega
      · exact no_low (z := 5) (m := 7) (n := 17) (e := 20) (D := 21) G xu21_3 hr hb hmin hmax hw
      · omega
      · exact no_low (z := 5) (m := 7) (n := 17) (e := 20) (D := 21) G xu21_5 hr hb hmin hmax hw
      · omega
      · exact no_low (z := 5) (m := 7) (n := 17) (e := 20) (D := 21) G (fu21_7_47 7 (by decide +kernel)) hr hb hmin hmax hw
      · omega
      · exact no_low (z := 5) (m := 7) (n := 17) (e := 20) (D := 21) G (fu21_7_47 9 (by decide +kernel)) hr hb hmin hmax hw
      · omega
      · exact no_low (z := 5) (m := 7) (n := 17) (e := 20) (D := 21) G (fu21_7_47 11 (by decide +kernel)) hr hb hmin hmax hw
      · omega
      · exact no_low (z := 5) (m := 7) (n := 17) (e := 20) (D := 21) G (fu21_7_47 13 (by decide +kernel)) hr hb hmin hmax hw
      · omega
      · exact no_low (z := 5) (m := 7) (n := 17) (e := 20) (D := 21) G (fu21_7_47 15 (by decide +kernel)) hr hb hmin hmax hw
      · omega
      · exact no_low (z := 5) (m := 7) (n := 17) (e := 20) (D := 21) G (fu21_7_47 17 (by decide +kernel)) hr hb hmin hmax hw
      · omega
      · exact no_low (z := 5) (m := 7) (n := 17) (e := 20) (D := 21) G (fu21_7_47 19 (by decide +kernel)) hr hb hmin hmax hw
      · omega
      · exact no_low (z := 5) (m := 7) (n := 17) (e := 20) (D := 21) G (fu21_7_47 21 (by decide +kernel)) hr hb hmin hmax hw
      · omega
      · exact no_low (z := 5) (m := 7) (n := 17) (e := 20) (D := 21) G (fu21_7_47 23 (by decide +kernel)) hr hb hmin hmax hw
      · omega
      · exact no_low (z := 5) (m := 7) (n := 17) (e := 20) (D := 21) G (fu21_7_47 25 (by decide +kernel)) hr hb hmin hmax hw
      · omega
      · exact no_low (z := 5) (m := 7) (n := 17) (e := 20) (D := 21) G (fu21_7_47 27 (by decide +kernel)) hr hb hmin hmax hw
      · omega
      · exact no_low (z := 5) (m := 7) (n := 17) (e := 20) (D := 21) G (fu21_7_47 29 (by decide +kernel)) hr hb hmin hmax hw
      · omega
      · exact no_low (z := 5) (m := 7) (n := 17) (e := 20) (D := 21) G (fu21_7_47 31 (by decide +kernel)) hr hb hmin hmax hw
      · omega
      · exact no_low (z := 5) (m := 7) (n := 17) (e := 20) (D := 21) G (fu21_7_47 33 (by decide +kernel)) hr hb hmin hmax hw
      · omega
      · exact no_low (z := 5) (m := 7) (n := 17) (e := 20) (D := 21) G (fu21_7_47 35 (by decide +kernel)) hr hb hmin hmax hw
      · omega
      · exact no_low (z := 5) (m := 7) (n := 17) (e := 20) (D := 21) G (fu21_7_47 37 (by decide +kernel)) hr hb hmin hmax hw
      · omega
      · exact no_low (z := 5) (m := 7) (n := 17) (e := 20) (D := 21) G (fu21_7_47 39 (by decide +kernel)) hr hb hmin hmax hw
      · omega
      · exact no_low (z := 5) (m := 7) (n := 17) (e := 20) (D := 21) G (fu21_7_47 41 (by decide +kernel)) hr hb hmin hmax hw
      · omega
      · exact no_low (z := 5) (m := 7) (n := 17) (e := 20) (D := 21) G (fu21_7_47 43 (by decide +kernel)) hr hb hmin hmax hw
      · omega
      · exact no_low (z := 5) (m := 7) (n := 17) (e := 20) (D := 21) G (fu21_7_47 45 (by decide +kernel)) hr hb hmin hmax hw
      · omega
      · exact no_low (z := 5) (m := 7) (n := 17) (e := 20) (D := 21) G (fu21_7_47 47 (by decide +kernel)) hr hb hmin hmax hw
      · omega
    · have par := hand.2 hmin hmax
      omega
  · rcases Nat.lt_or_ge e 17 with a | a
    · have e9 : 9 ≤ e := by omega
      interval_cases e
      · exact no_root (z := 5) (m := 7) (n := 17) (d := 9) (lo := 9) (hi := 22) G xmin_22_9 hr hb u he (fun x _ => hmin x) (fun x _ => hmax x)
      · exact no_root (z := 5) (m := 7) (n := 17) (d := 10) (lo := 10) (hi := 22) G xmin_22_10 hr hb u he (fun x _ => hmin x) (fun x _ => hmax x)
      · exact no_root (z := 5) (m := 7) (n := 17) (d := 11) (lo := 11) (hi := 22) G xmin_22_11 hr hb u he (fun x _ => hmin x) (fun x _ => hmax x)
      · exact no_root (z := 5) (m := 7) (n := 17) (d := 12) (lo := 12) (hi := 22) G xmin_22_12 hr hb u he (fun x _ => hmin x) (fun x _ => hmax x)
      · exact no_root (z := 5) (m := 7) (n := 17) (d := 13) (lo := 13) (hi := 22) G xmin_22_13 hr hb u he (fun x _ => hmin x) (fun x _ => hmax x)
      · exact no_root (z := 5) (m := 7) (n := 17) (d := 14) (lo := 14) (hi := 22) G xmin_22_14 hr hb u he (fun x _ => hmin x) (fun x _ => hmax x)
      · exact no_root (z := 5) (m := 7) (n := 17) (d := 15) (lo := 15) (hi := 22) G xmin_22_15 hr hb u he (fun x _ => hmin x) (fun x _ => hmax x)
      · exact no_root (z := 5) (m := 7) (n := 17) (d := 16) (lo := 16) (hi := 22) G xmin_22_16 hr hb u he (fun x _ => hmin x) (fun x _ => hmax x)
    have h17 : ∀ x, 17 ≤ G.degree x := fun x => le_trans a (hmin x)
    obtain ⟨w, hw⟩ : ∃ w, (univ.filter fun x => G.degree x < 22).card = w := ⟨_, rfl⟩
    have w48 : w ≤ 48 := by
      have : (univ.filter fun x => G.degree x < 22) ⊆ univ.erase v := fun x hx =>
        mem_erase.mpr ⟨fun c => by have := (mem_filter.mp hx).2; rw [c] at this; omega, mem_univ _⟩
      have := card_le_card this
      rw [hw, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
      exact this
    exact no_low (z := 6) (m := 7) (n := 17) (e := 17) (D := 22) G (six w (sixNeg w w48)) hr hb h17 hmax hw
  · exact no_root (z := 5) (m := 7) (n := 17) (d := 23) (lo := 8) (hi := 23) G xmax_23 hr hb v hD (fun x _ => by have := hmin x; omega) (fun x _ => hmax x)
  · exact no_root (z := 5) (m := 7) (n := 17) (d := 24) (lo := 8) (hi := 24) G xmax_24 hr hb v hD (fun x _ => by have := hmin x; omega) (fun x _ => hmax x)
  · exact no_root (z := 5) (m := 7) (n := 17) (d := 25) (lo := 8) (hi := 25) G xmax_25 hr hb v hD (fun x _ => by have := hmin x; omega) (fun x _ => hmax x)
  · exact no_root (z := 5) (m := 7) (n := 17) (d := 26) (lo := 8) (hi := 26) G xmax_26 hr hb v hD (fun x _ => by have := hmin x; omega) (fun x _ => hmax x)
  · exact no_root (z := 5) (m := 7) (n := 17) (d := 27) (lo := 8) (hi := 27) G xmax_27 hr hb v hD (fun x _ => by have := hmin x; omega) (fun x _ => hmax x)
  · exact no_root (z := 5) (m := 7) (n := 17) (d := 28) (lo := 8) (hi := 28) G xmax_28 hr hb v hD (fun x _ => by have := hmin x; omega) (fun x _ => hmax x)
  · exact no_root (z := 5) (m := 7) (n := 17) (d := 29) (lo := 8) (hi := 29) G xmax_29 hr hb v hD (fun x _ => by have := hmin x; omega) (fun x _ => hmax x)
  · exact no_root (z := 5) (m := 7) (n := 17) (d := 30) (lo := 8) (hi := 30) G xmax_30 hr hb v hD (fun x _ => by have := hmin x; omega) (fun x _ => hmax x)
end LeapsInBounds.Proofs.BookRamsey717
