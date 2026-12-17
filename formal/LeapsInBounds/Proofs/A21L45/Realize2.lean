import LeapsInBounds.Proofs.A21L45.Groups

namespace A21L45.Energy
open Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 6500000

theorem realize2 {t : ℤ} (hlift : Lift2 t) :
    ∃ (i : Word) (c : Cells) (K A B : Finset Word), Hist2 c t ∧
    Group i c K Cell.v 2 16 ⟨0,5,2,3,18⟩ ∧
    Group i c A Cell.a 2 14 ⟨1,2,9,4,24⟩ ∧
    Group i c B Cell.b 6 10 ⟨1,6,8,6,41⟩ ∧
    Cross K A ∧ Cross K B ∧ Cross A B := by
  classical
  obtain ⟨i, j, k, l, u, a0, a1, b0, b1, b2, b3, b4, b5, hi_j, hi_k, hi_l, hj_u, hi_a0, hi_a1, hj_b0, hj_b1, hj_b2, hj_b3, hj_b4, hj_b5, hi_u, hi_b0, hi_b1, hi_b2, hi_b3, hi_b4, hi_b5, hj_k, hj_l, hj_a0, hj_a1, hk_l, hk_u, hk_a0, hk_a1, hk_b0, hk_b1, hk_b2, hk_b3, hk_b4, hk_b5, hl_u, hl_a0, hl_a1, hl_b0, hl_b1, hl_b2, hl_b3, hl_b4, hl_b5, hu_a0, hu_a1, hu_b0, hu_b1, hu_b2, hu_b3, hu_b4, hu_b5, ha0_a1, ha0_b0, ha0_b1, ha0_b2, ha0_b3, ha0_b4, ha0_b5, ha1_b0, ha1_b1, ha1_b2, ha1_b3, ha1_b4, ha1_b5, hb0_b1, hb0_b2, hb0_b3, hb0_b4, hb0_b5, hb1_b2, hb1_b3, hb1_b4, hb1_b5, hb2_b3, hb2_b4, hb2_b5, hb3_b4, hb3_b5, hb4_b5, hist⟩ := hlift
  have hk_j := (flipWord k j).trans hj_k
  have nek_l := apartOf hk_l
  have hl_j := (flipWord l j).trans hj_l
  have hl_k := (flipWord l k).trans hk_l
  have ha0_j := (flipWord a0 j).trans hj_a0
  have ha0_k := (flipWord a0 k).trans hk_a0
  have ha0_l := (flipWord a0 l).trans hl_a0
  have ha0_u := (flipWord a0 u).trans hu_a0
  have nea0_a1 := apartOf ha0_a1
  have ha1_j := (flipWord a1 j).trans hj_a1
  have ha1_k := (flipWord a1 k).trans hk_a1
  have ha1_l := (flipWord a1 l).trans hl_a1
  have ha1_u := (flipWord a1 u).trans hu_a1
  have ha1_a0 := (flipWord a1 a0).trans ha0_a1
  have hb0_j := (flipWord b0 j).trans hj_b0
  have hb0_k := (flipWord b0 k).trans hk_b0
  have hb0_l := (flipWord b0 l).trans hl_b0
  have hb0_u := (flipWord b0 u).trans hu_b0
  have hb0_a0 := (flipWord b0 a0).trans ha0_b0
  have hb0_a1 := (flipWord b0 a1).trans ha1_b0
  have neb0_b1 := apartOf hb0_b1
  have neb0_b2 := apartOf hb0_b2
  have neb0_b3 := apartOf hb0_b3
  have neb0_b4 := apartOf hb0_b4
  have neb0_b5 := apartOf hb0_b5
  have hb1_j := (flipWord b1 j).trans hj_b1
  have hb1_k := (flipWord b1 k).trans hk_b1
  have hb1_l := (flipWord b1 l).trans hl_b1
  have hb1_u := (flipWord b1 u).trans hu_b1
  have hb1_a0 := (flipWord b1 a0).trans ha0_b1
  have hb1_a1 := (flipWord b1 a1).trans ha1_b1
  have hb1_b0 := (flipWord b1 b0).trans hb0_b1
  have neb1_b2 := apartOf hb1_b2
  have neb1_b3 := apartOf hb1_b3
  have neb1_b4 := apartOf hb1_b4
  have neb1_b5 := apartOf hb1_b5
  have hb2_j := (flipWord b2 j).trans hj_b2
  have hb2_k := (flipWord b2 k).trans hk_b2
  have hb2_l := (flipWord b2 l).trans hl_b2
  have hb2_u := (flipWord b2 u).trans hu_b2
  have hb2_a0 := (flipWord b2 a0).trans ha0_b2
  have hb2_a1 := (flipWord b2 a1).trans ha1_b2
  have hb2_b0 := (flipWord b2 b0).trans hb0_b2
  have hb2_b1 := (flipWord b2 b1).trans hb1_b2
  have neb2_b3 := apartOf hb2_b3
  have neb2_b4 := apartOf hb2_b4
  have neb2_b5 := apartOf hb2_b5
  have hb3_j := (flipWord b3 j).trans hj_b3
  have hb3_k := (flipWord b3 k).trans hk_b3
  have hb3_l := (flipWord b3 l).trans hl_b3
  have hb3_u := (flipWord b3 u).trans hu_b3
  have hb3_a0 := (flipWord b3 a0).trans ha0_b3
  have hb3_a1 := (flipWord b3 a1).trans ha1_b3
  have hb3_b0 := (flipWord b3 b0).trans hb0_b3
  have hb3_b1 := (flipWord b3 b1).trans hb1_b3
  have hb3_b2 := (flipWord b3 b2).trans hb2_b3
  have neb3_b4 := apartOf hb3_b4
  have neb3_b5 := apartOf hb3_b5
  have hb4_j := (flipWord b4 j).trans hj_b4
  have hb4_k := (flipWord b4 k).trans hk_b4
  have hb4_l := (flipWord b4 l).trans hl_b4
  have hb4_u := (flipWord b4 u).trans hu_b4
  have hb4_a0 := (flipWord b4 a0).trans ha0_b4
  have hb4_a1 := (flipWord b4 a1).trans ha1_b4
  have hb4_b0 := (flipWord b4 b0).trans hb0_b4
  have hb4_b1 := (flipWord b4 b1).trans hb1_b4
  have hb4_b2 := (flipWord b4 b2).trans hb2_b4
  have hb4_b3 := (flipWord b4 b3).trans hb3_b4
  have neb4_b5 := apartOf hb4_b5
  have hb5_j := (flipWord b5 j).trans hj_b5
  have hb5_k := (flipWord b5 k).trans hk_b5
  have hb5_l := (flipWord b5 l).trans hl_b5
  have hb5_u := (flipWord b5 u).trans hu_b5
  have hb5_a0 := (flipWord b5 a0).trans ha0_b5
  have hb5_a1 := (flipWord b5 a1).trans ha1_b5
  have hb5_b0 := (flipWord b5 b0).trans hb0_b5
  have hb5_b1 := (flipWord b5 b1).trans hb1_b5
  have hb5_b2 := (flipWord b5 b2).trans hb2_b5
  have hb5_b3 := (flipWord b5 b3).trans hb3_b5
  have hb5_b4 := (flipWord b5 b4).trans hb4_b5
  refine ⟨i,cell2 i j k l u a0 a1 b0 b1 b2 b3 b4 b5,{k,l},{a0,a1},{b0,b1,b2,b3,b4,b5},hist,?_,?_,?_,?_,?_,?_⟩
  · constructor
    · simp [*]
    · intro z; simp [cell2, *]
    · intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl <;> assumption
    · intro x hx y hy hxy; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl <;> (simp only [mem_insert,mem_singleton] at hy; rcases hy with rfl|rfl) <;> first | assumption | exact (hxy rfl).elim
    all_goals intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl
    all_goals simp only [cell2,mul_add,sum_add_distrib,agrPair,selfWord]; norm_num [*]
  · constructor
    · simp [*]
    · intro z; simp [cell2, *]
    · intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl <;> assumption
    · intro x hx y hy hxy; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl <;> (simp only [mem_insert,mem_singleton] at hy; rcases hy with rfl|rfl) <;> first | assumption | exact (hxy rfl).elim
    all_goals intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl
    all_goals simp only [cell2,mul_add,sum_add_distrib,agrPair,selfWord]; norm_num [*]
  · constructor
    · simp [*]
    · intro z; simp [cell2, *]; ring
    · intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    · intro x hx y hy hxy; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> (simp only [mem_insert,mem_singleton] at hy; rcases hy with rfl|rfl|rfl|rfl|rfl|rfl) <;> first | assumption | exact (hxy rfl).elim
    all_goals intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [cell2,mul_add,sum_add_distrib,agrPair,selfWord]; norm_num [*]
  · intro x hx y hy; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl <;> (simp only [mem_insert,mem_singleton] at hy; rcases hy with rfl|rfl) <;> assumption
  · intro x hx y hy; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl <;> (simp only [mem_insert,mem_singleton] at hy; rcases hy with rfl|rfl|rfl|rfl|rfl|rfl) <;> assumption
  · intro x hx y hy; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl <;> (simp only [mem_insert,mem_singleton] at hy; rcases hy with rfl|rfl|rfl|rfl|rfl|rfl) <;> assumption
end A21L45.Energy
