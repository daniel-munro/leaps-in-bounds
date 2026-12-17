import LeapsInBounds.Proofs.A21L45.Cells
namespace A21L45
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem counts2 (i j k l u a0 a1 b0 b1 b2 b3 b4 b5 : Word)
    (hi_j : dist i j = 16)
    (hi_k : dist i k = 16)
    (hi_l : dist i l = 16)
    (hj_u : dist j u = 16)
    (hi_a0 : dist i a0 = 14)
    (hi_a1 : dist i a1 = 14)
    (hj_b0 : dist j b0 = 14)
    (hj_b1 : dist j b1 = 14)
    (hj_b2 : dist j b2 = 14)
    (hj_b3 : dist j b3 = 14)
    (hj_b4 : dist j b4 = 14)
    (hj_b5 : dist j b5 = 14)
    (hi_u : dist i u = 10)
    (hi_b0 : dist i b0 = 10)
    (hi_b1 : dist i b1 = 10)
    (hi_b2 : dist i b2 = 10)
    (hi_b3 : dist i b3 = 10)
    (hi_b4 : dist i b4 = 10)
    (hi_b5 : dist i b5 = 10)
    (hj_k : dist j k = 10)
    (hj_l : dist j l = 10)
    (hj_a0 : dist j a0 = 10)
    (hj_a1 : dist j a1 = 10)
    (hk_l : dist k l = 10)
    (hk_u : dist k u = 10)
    (hk_a0 : dist k a0 = 10)
    (hk_a1 : dist k a1 = 10)
    (hk_b0 : dist k b0 = 10)
    (hk_b1 : dist k b1 = 10)
    (hk_b2 : dist k b2 = 10)
    (hk_b3 : dist k b3 = 10)
    (hk_b4 : dist k b4 = 10)
    (hk_b5 : dist k b5 = 10)
    (hl_u : dist l u = 10)
    (hl_a0 : dist l a0 = 10)
    (hl_a1 : dist l a1 = 10)
    (hl_b0 : dist l b0 = 10)
    (hl_b1 : dist l b1 = 10)
    (hl_b2 : dist l b2 = 10)
    (hl_b3 : dist l b3 = 10)
    (hl_b4 : dist l b4 = 10)
    (hl_b5 : dist l b5 = 10)
    (hu_a0 : dist u a0 = 10)
    (hu_a1 : dist u a1 = 10)
    (hu_b0 : dist u b0 = 10)
    (hu_b1 : dist u b1 = 10)
    (hu_b2 : dist u b2 = 10)
    (hu_b3 : dist u b3 = 10)
    (hu_b4 : dist u b4 = 10)
    (hu_b5 : dist u b5 = 10)
    (ha0_a1 : dist a0 a1 = 10)
    (ha0_b0 : dist a0 b0 = 10)
    (ha0_b1 : dist a0 b1 = 10)
    (ha0_b2 : dist a0 b2 = 10)
    (ha0_b3 : dist a0 b3 = 10)
    (ha0_b4 : dist a0 b4 = 10)
    (ha0_b5 : dist a0 b5 = 10)
    (ha1_b0 : dist a1 b0 = 10)
    (ha1_b1 : dist a1 b1 = 10)
    (ha1_b2 : dist a1 b2 = 10)
    (ha1_b3 : dist a1 b3 = 10)
    (ha1_b4 : dist a1 b4 = 10)
    (ha1_b5 : dist a1 b5 = 10)
    (hb0_b1 : dist b0 b1 = 10)
    (hb0_b2 : dist b0 b2 = 10)
    (hb0_b3 : dist b0 b3 = 10)
    (hb0_b4 : dist b0 b4 = 10)
    (hb0_b5 : dist b0 b5 = 10)
    (hb1_b2 : dist b1 b2 = 10)
    (hb1_b3 : dist b1 b3 = 10)
    (hb1_b4 : dist b1 b4 = 10)
    (hb1_b5 : dist b1 b5 = 10)
    (hb2_b3 : dist b2 b3 = 10)
    (hb2_b4 : dist b2 b4 = 10)
    (hb2_b5 : dist b2 b5 = 10)
    (hb3_b4 : dist b3 b4 = 10)
    (hb3_b5 : dist b3 b5 = 10)
    (hb4_b5 : dist b4 b5 = 10)
    : Counts2 (cell2 i j k l u a0 a1 b0 b1 b2 b3 b4 b5) := by
  have hl_k := (flipWord l k).trans hk_l
  have ha0_u := (flipWord a0 u).trans hu_a0
  have ha1_u := (flipWord a1 u).trans hu_a1
  have ha1_a0 := (flipWord a1 a0).trans ha0_a1
  have hb1_b0 := (flipWord b1 b0).trans hb0_b1
  have hb2_b0 := (flipWord b2 b0).trans hb0_b2
  have hb3_b0 := (flipWord b3 b0).trans hb0_b3
  have hb4_b0 := (flipWord b4 b0).trans hb0_b4
  have hb5_b0 := (flipWord b5 b0).trans hb0_b5
  have hb2_b1 := (flipWord b2 b1).trans hb1_b2
  have hb3_b1 := (flipWord b3 b1).trans hb1_b3
  have hb4_b1 := (flipWord b4 b1).trans hb1_b4
  have hb5_b1 := (flipWord b5 b1).trans hb1_b5
  have hb3_b2 := (flipWord b3 b2).trans hb2_b3
  have hb4_b2 := (flipWord b4 b2).trans hb2_b4
  have hb5_b2 := (flipWord b5 b2).trans hb2_b5
  have hb4_b3 := (flipWord b4 b3).trans hb3_b4
  have hb5_b3 := (flipWord b5 b3).trans hb3_b5
  have hb5_b4 := (flipWord b5 b4).trans hb4_b5
  constructor
  · intro z; simp only [range2,cell2]
    have := agrBit i j z;
    have := agrBit i k z;
    have := agrBit i l z;
    have := agrBit i u z;
    have := agrBit i a0 z;
    have := agrBit i a1 z;
    have := agrBit i b0 z;
    have := agrBit i b1 z;
    have := agrBit i b2 z;
    have := agrBit i b3 z;
    have := agrBit i b4 z;
    have := agrBit i b5 z
    omega
  all_goals simp only [cell2,add_mul,mul_add,sum_add_distrib,agrSize,agrPair,selfWord]; norm_num [*]

theorem existsCounts2 (hp : Pattern2) : ∃ c : Cells, Counts2 c := by
  obtain ⟨i, j, k, l, u, a0, a1, b0, b1, b2, b3, b4, b5, hi_j, hi_k, hi_l, hj_u, hi_a0, hi_a1, hj_b0, hj_b1, hj_b2, hj_b3, hj_b4, hj_b5, hi_u, hi_b0, hi_b1, hi_b2, hi_b3, hi_b4, hi_b5, hj_k, hj_l, hj_a0, hj_a1, hk_l, hk_u, hk_a0, hk_a1, hk_b0, hk_b1, hk_b2, hk_b3, hk_b4, hk_b5, hl_u, hl_a0, hl_a1, hl_b0, hl_b1, hl_b2, hl_b3, hl_b4, hl_b5, hu_a0, hu_a1, hu_b0, hu_b1, hu_b2, hu_b3, hu_b4, hu_b5, ha0_a1, ha0_b0, ha0_b1, ha0_b2, ha0_b3, ha0_b4, ha0_b5, ha1_b0, ha1_b1, ha1_b2, ha1_b3, ha1_b4, ha1_b5, hb0_b1, hb0_b2, hb0_b3, hb0_b4, hb0_b5, hb1_b2, hb1_b3, hb1_b4, hb1_b5, hb2_b3, hb2_b4, hb2_b5, hb3_b4, hb3_b5, hb4_b5, _⟩ := hp
  exact ⟨_, counts2 i j k l u a0 a1 b0 b1 b2 b3 b4 b5 hi_j hi_k hi_l hj_u hi_a0 hi_a1 hj_b0 hj_b1 hj_b2 hj_b3 hj_b4 hj_b5 hi_u hi_b0 hi_b1 hi_b2 hi_b3 hi_b4 hi_b5 hj_k hj_l hj_a0 hj_a1 hk_l hk_u hk_a0 hk_a1 hk_b0 hk_b1 hk_b2 hk_b3 hk_b4 hk_b5 hl_u hl_a0 hl_a1 hl_b0 hl_b1 hl_b2 hl_b3 hl_b4 hl_b5 hu_a0 hu_a1 hu_b0 hu_b1 hu_b2 hu_b3 hu_b4 hu_b5 ha0_a1 ha0_b0 ha0_b1 ha0_b2 ha0_b3 ha0_b4 ha0_b5 ha1_b0 ha1_b1 ha1_b2 ha1_b3 ha1_b4 ha1_b5 hb0_b1 hb0_b2 hb0_b3 hb0_b4 hb0_b5 hb1_b2 hb1_b3 hb1_b4 hb1_b5 hb2_b3 hb2_b4 hb2_b5 hb3_b4 hb3_b5 hb4_b5⟩
end A21L45