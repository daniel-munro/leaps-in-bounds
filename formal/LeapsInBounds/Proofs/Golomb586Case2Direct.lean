/- Complete candidate exclusion of endpoint case 2 in both orientations.
   Exact certificate independently replayed. Lean compilation required. -/
module
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank12
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank13
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank14
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank15
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank16
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank17
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank21
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank23
public import LeapsInBounds.Proofs.Golomb586Case1Direct.Rank24
import Mathlib.Tactic.LinearCombination

public section
namespace LeapsInBounds.Proofs.Golomb586Case2Direct
open LeapsInBounds.Proofs.Golomb586Case1Direct
open Finset
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem singleton_00 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 0 + (1 : ℤ) * x 8 := by
  have ht := h.strict 0 8 (by decide)
  omega

theorem singleton_01 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 0 + (1 : ℤ) * x 9 := by
  have ht := h.strict 0 9 (by decide)
  omega

theorem singleton_02 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 0 + (1 : ℤ) * x 22 := by
  have ht := h.strict 0 22 (by decide)
  omega

theorem singleton_03 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 0 + (1 : ℤ) * x 23 := by
  have ht := h.strict 0 23 (by decide)
  omega

theorem singleton_04 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 0 + (1 : ℤ) * x 24 := by
  have ht := h.strict 0 24 (by decide)
  omega

theorem singleton_05 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 4 + (1 : ℤ) * x 28 := by
  have ht := h.strict 4 28 (by decide)
  omega

theorem singleton_06 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 5 + (1 : ℤ) * x 28 := by
  have ht := h.strict 5 28 (by decide)
  omega

theorem singleton_07 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 6 + (1 : ℤ) * x 28 := by
  have ht := h.strict 6 28 (by decide)
  omega

theorem singleton_08 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 7 + (1 : ℤ) * x 28 := by
  have ht := h.strict 7 28 (by decide)
  omega

theorem singleton_09 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 19 + (1 : ℤ) * x 28 := by
  have ht := h.strict 19 28 (by decide)
  omega

theorem singleton_10 (x : Coord) (h : Valid x) : (1 : ℤ) ≤ (-1 : ℤ) * x 20 + (1 : ℤ) * x 28 := by
  have ht := h.strict 20 28 (by decide)
  omega

theorem cut2_0 (x : Coord) (h : Valid x) : (416135000000 : ℤ) ≤ (-310000000 : ℤ) * x 0 + (-220000000 : ℤ) * x 1 + (-135000000 : ℤ) * x 2 + (-55000000 : ℤ) * x 3 + (10000000 : ℤ) * x 21 + (55000000 : ℤ) * x 25 + (135000000 : ℤ) * x 26 + (220000000 : ℤ) * x 27 + (300000000 : ℤ) * x 28 := by
  have r0 := rank_101 x h
  have r1 := rank_107 x h
  have r2 := rank_113 x h
  have r3 := rank_124 x h
  have r4 := rank_131 x h
  have r5 := rank_142 x h
  have r6 := rank_192 x h
  linear_combination 5000000 * r0 + 5000000 * r1 + 5000000 * r2 + 5000000 * r3 + 10000000 * r4 + 5000000 * r5 + 10000000 * r6

theorem cut2_1 (x : Coord) (h : Valid x) : (279945284998 : ℤ) ≤ (-208235298 : ℤ) * x 0 + (-147058820 : ℤ) * x 1 + (-91764703 : ℤ) * x 2 + (-33529409 : ℤ) * x 3 + (-10000000 : ℤ) * x 21 + (37647056 : ℤ) * x 25 + (91764703 : ℤ) * x 26 + (152941173 : ℤ) * x 27 + (208235298 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_113 x h
  have r3 := rank_128 x h
  have r4 := rank_136 x h
  have r5 := rank_142 x h
  have r6 := rank_185 x h
  have r7 := rank_189 x h
  have r8 := rank_190 x h
  have r9 := singleton_00 x h
  have r10 := singleton_01 x h
  have r11 := singleton_02 x h
  have r12 := singleton_03 x h
  have r13 := singleton_04 x h
  have r14 := singleton_05 x h
  have r15 := singleton_06 x h
  have r16 := singleton_07 x h
  have r17 := singleton_09 x h
  have r18 := singleton_10 x h
  linear_combination 3529412 * r0 + 4117647 * r1 + 1764706 * r2 + 5882353 * r3 + 5294118 * r4 + 2941176 * r5 + 2941176 * r6 + 1176471 * r7 + 2941176 * r8 + 2 * r9 + 1 * r10 + 1 * r11 + 2 * r12 + 2 * r13 + 2 * r14 + 2 * r15 + 1 * r16 + 1 * r17 + 2 * r18

theorem cut2_2 (x : Coord) (h : Valid x) : (275793314407 : ℤ) ≤ (-209999989 : ℤ) * x 0 + (-149999990 : ℤ) * x 1 + (-89999994 : ℤ) * x 2 + (-33333331 : ℤ) * x 3 + (10000000 : ℤ) * x 7 + (-1 : ℤ) * x 21 + (33333331 : ℤ) * x 25 + (89999994 : ℤ) * x 26 + (149999990 : ℤ) * x 27 + (199999990 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_107 x h
  have r2 := rank_113 x h
  have r3 := rank_131 x h
  have r4 := rank_142 x h
  have r5 := rank_173 x h
  have r6 := rank_192 x h
  have r7 := singleton_00 x h
  have r8 := singleton_01 x h
  have r9 := singleton_02 x h
  have r10 := singleton_07 x h
  have r11 := singleton_08 x h
  have r12 := singleton_09 x h
  have r13 := singleton_10 x h
  linear_combination 3333333 * r0 + 3333333 * r1 + 3333333 * r2 + 10000000 * r3 + 3333333 * r4 + 3333333 * r5 + 3333333 * r6 + 1 * r7 + 1 * r8 + 1 * r9 + 1 * r10 + 1 * r11 + 1 * r12 + 1 * r13

theorem cut2_3 (x : Coord) (h : Valid x) : (206117500000 : ℤ) ≤ (-150000000 : ℤ) * x 0 + (-105000000 : ℤ) * x 1 + (-67500000 : ℤ) * x 2 + (-27500000 : ℤ) * x 3 + (-10000000 : ℤ) * x 7 + (10000000 : ℤ) * x 21 + (27500000 : ℤ) * x 25 + (67500000 : ℤ) * x 26 + (105000000 : ℤ) * x 27 + (150000000 : ℤ) * x 28 := by
  have r0 := rank_101 x h
  have r1 := rank_107 x h
  have r2 := rank_113 x h
  have r3 := rank_124 x h
  have r4 := rank_142 x h
  have r5 := rank_192 x h
  linear_combination 2500000 * r0 + 2500000 * r1 + 2500000 * r2 + 7500000 * r3 + 2500000 * r4 + 5000000 * r5

theorem cut2_4 (x : Coord) (h : Valid x) : (240360500000 : ℤ) ≤ (-182000000 : ℤ) * x 0 + (-130000000 : ℤ) * x 1 + (-78000000 : ℤ) * x 2 + (-29500000 : ℤ) * x 3 + (10000000 : ℤ) * x 7 + (-12500000 : ℤ) * x 21 + (32000000 : ℤ) * x 25 + (78000000 : ℤ) * x 26 + (130000000 : ℤ) * x 27 + (182000000 : ℤ) * x 28 := by
  have r0 := rank_097 x h
  have r1 := rank_098 x h
  have r2 := rank_101 x h
  have r3 := rank_113 x h
  have r4 := rank_136 x h
  have r5 := rank_142 x h
  have r6 := rank_185 x h
  have r7 := rank_190 x h
  have r8 := rank_192 x h
  linear_combination 3000000 * r0 + 2500000 * r1 + 1000000 * r2 + 1500000 * r3 + 9500000 * r4 + 2500000 * r5 + 2500000 * r6 + 2500000 * r7 + 1000000 * r8

theorem cut2_5 (x : Coord) (h : Valid x) : (205012500000 : ℤ) ≤ (-150000000 : ℤ) * x 0 + (-105000000 : ℤ) * x 1 + (-67500000 : ℤ) * x 2 + (-25000000 : ℤ) * x 3 + (-10000000 : ℤ) * x 7 + (7500000 : ℤ) * x 21 + (27500000 : ℤ) * x 25 + (67500000 : ℤ) * x 26 + (105000000 : ℤ) * x 27 + (150000000 : ℤ) * x 28 := by
  have r0 := rank_098 x h
  have r1 := rank_107 x h
  have r2 := rank_113 x h
  have r3 := rank_124 x h
  have r4 := rank_142 x h
  have r5 := rank_189 x h
  have r6 := rank_192 x h
  linear_combination 2500000 * r0 + 2500000 * r1 + 2500000 * r2 + 7500000 * r3 + 2500000 * r4 + 2500000 * r5 + 2500000 * r6

theorem exclude_forward (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 4) (h3 : x 3 = 12) (h25 : x 25 = 568) (h26 : x 26 = 578) (h27 : x 27 = 583) (h28 : x 28 = 585) : False := by
  have b0 : (453 : ℤ) ≤ x 21 := by
    have hc := cut2_0 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28] at hc
    omega
  have b1 : x 21 ≤ (454 : ℤ) := by
    have hc := cut2_1 x h
    rw [h0, h1, h2, h3, h25, h26, h27, h28] at hc
    omega
  have hcases : x 21 = 453 ∨ x 21 = 454 := by omega
  rcases hcases with h21 | h21
  · have b2 : (130 : ℤ) ≤ x 7 := by
      have hc := cut2_2 x h
      rw [h0, h1, h2, h3, h25, h26, h27, h28, h21] at hc
      omega
    have b3 : x 7 ≤ (130 : ℤ) := by
      have hc := cut2_3 x h
      rw [h0, h1, h2, h3, h25, h26, h27, h28, h21] at hc
      omega
    have h7 : x 7 = 130 := by omega
    exact clash h h0 h21 h7 h27 (by decide) (by decide) (by decide) (by decide)
  · have b4 : (132 : ℤ) ≤ x 7 := by
      have hc := cut2_4 x h
      rw [h0, h1, h2, h3, h25, h26, h27, h28, h21] at hc
      omega
    have b5 : x 7 ≤ (131 : ℤ) := by
      have hc := cut2_5 x h
      rw [h0, h1, h2, h3, h25, h26, h27, h28, h21] at hc
      omega
    omega

theorem exclude_reverse (x : Coord) (h : Valid x)
    (h0 : x 0 = 0) (h1 : x 1 = 2) (h2 : x 2 = 7) (h3 : x 3 = 17) (h25 : x 25 = 573) (h26 : x 26 = 581) (h27 : x 27 = 584) (h28 : x 28 = 585) : False := by
  apply exclude_forward (mirror x) (mirror_valid x h)
  · change 585 - x 28 = 0
    omega
  · change 585 - x 27 = 1
    omega
  · change 585 - x 26 = 4
    omega
  · change 585 - x 25 = 12
    omega
  · change 585 - x 3 = 568
    omega
  · change 585 - x 2 = 578
    omega
  · change 585 - x 1 = 583
    omega
  · change 585 - x 0 = 585
    omega

theorem exclude_case2_0 {s : Finset ℕ} (hs : s.card = 29) (hg : Golomb.IsGolomb s)
    (ha1 : s.orderEmbOfFin hs 1 - s.orderEmbOfFin hs 0 = 1)
    (ha2 : s.orderEmbOfFin hs 2 - s.orderEmbOfFin hs 0 = 4)
    (ha3 : s.orderEmbOfFin hs 3 - s.orderEmbOfFin hs 0 = 12)
    (ha25 : s.orderEmbOfFin hs 25 - s.orderEmbOfFin hs 0 = 568)
    (ha26 : s.orderEmbOfFin hs 26 - s.orderEmbOfFin hs 0 = 578)
    (ha27 : s.orderEmbOfFin hs 27 - s.orderEmbOfFin hs 0 = 583)
    (ha28 : s.orderEmbOfFin hs 28 - s.orderEmbOfFin hs 0 = 585)
    : False := by
  let a := s.orderEmbOfFin hs
  let x : Coord := fun i => (a i : ℤ) - (a 0 : ℤ)
  have h : Valid x := valid_of_ruler hs hg ha28
  have h0 := h.first
  have h28 := h.last
  have h1 : x 1 = 1 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 1)
    change a 1 - a 0 = 1 at ha1
    dsimp [x]
    omega
  have h2 : x 2 = 4 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 2)
    change a 2 - a 0 = 4 at ha2
    dsimp [x]
    omega
  have h3 : x 3 = 12 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 3)
    change a 3 - a 0 = 12 at ha3
    dsimp [x]
    omega
  have h25 : x 25 = 568 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 25)
    change a 25 - a 0 = 568 at ha25
    dsimp [x]
    omega
  have h26 : x 26 = 578 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 26)
    change a 26 - a 0 = 578 at ha26
    dsimp [x]
    omega
  have h27 : x 27 = 583 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 27)
    change a 27 - a 0 = 583 at ha27
    dsimp [x]
    omega
  exact exclude_forward x h h0 h1 h2 h3 h25 h26 h27 h28

theorem exclude_case2_1 {s : Finset ℕ} (hs : s.card = 29) (hg : Golomb.IsGolomb s)
    (ha1 : s.orderEmbOfFin hs 1 - s.orderEmbOfFin hs 0 = 2)
    (ha2 : s.orderEmbOfFin hs 2 - s.orderEmbOfFin hs 0 = 7)
    (ha3 : s.orderEmbOfFin hs 3 - s.orderEmbOfFin hs 0 = 17)
    (ha25 : s.orderEmbOfFin hs 25 - s.orderEmbOfFin hs 0 = 573)
    (ha26 : s.orderEmbOfFin hs 26 - s.orderEmbOfFin hs 0 = 581)
    (ha27 : s.orderEmbOfFin hs 27 - s.orderEmbOfFin hs 0 = 584)
    (ha28 : s.orderEmbOfFin hs 28 - s.orderEmbOfFin hs 0 = 585)
    : False := by
  let a := s.orderEmbOfFin hs
  let x : Coord := fun i => (a i : ℤ) - (a 0 : ℤ)
  have h : Valid x := valid_of_ruler hs hg ha28
  have h0 := h.first
  have h28 := h.last
  have h1 : x 1 = 2 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 1)
    change a 1 - a 0 = 2 at ha1
    dsimp [x]
    omega
  have h2 : x 2 = 7 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 2)
    change a 2 - a 0 = 7 at ha2
    dsimp [x]
    omega
  have h3 : x 3 = 17 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 3)
    change a 3 - a 0 = 17 at ha3
    dsimp [x]
    omega
  have h25 : x 25 = 573 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 25)
    change a 25 - a 0 = 573 at ha25
    dsimp [x]
    omega
  have h26 : x 26 = 581 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 26)
    change a 26 - a 0 = 581 at ha26
    dsimp [x]
    omega
  have h27 : x 27 = 584 := by
    have ht := a.monotone (by decide : (0 : Fin 29) ≤ 27)
    change a 27 - a 0 = 584 at ha27
    dsimp [x]
    omega
  exact exclude_reverse x h h0 h1 h2 h3 h25 h26 h27 h28

end LeapsInBounds.Proofs.Golomb586Case2Direct

#print axioms LeapsInBounds.Proofs.Golomb586Case2Direct.exclude_case2_0
#print axioms LeapsInBounds.Proofs.Golomb586Case2Direct.exclude_case2_1
