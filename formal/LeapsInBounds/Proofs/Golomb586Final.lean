/- Private final integration candidate for G(29) >= 586.
   All previously compiled proof modules remain unchanged.
   This module requires local Lean compilation and final axiom audit. -/
module
public import LeapsInBounds.Proofs.GolombWindowFive
import LeapsInBounds.Proofs.Golomb585WeightedLocal
import LeapsInBounds.Proofs.Golomb586EndpointBudget
import all LeapsInBounds.Proofs.Golomb586EndpointTable
import LeapsInBounds.Proofs.Golomb586Case0Orientation0
import LeapsInBounds.Proofs.Golomb586Case0Orientation1
import LeapsInBounds.Proofs.Golomb586Case1Direct.Final
import LeapsInBounds.Proofs.Golomb586Case2Direct
import LeapsInBounds.Proofs.Golomb586Case3Direct.Final
import LeapsInBounds.Proofs.Golomb586Case4Direct.Final
import LeapsInBounds.Proofs.Golomb586Case5Direct.Final
import LeapsInBounds.Proofs.Golomb586Case6Direct.Final

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

public section
namespace LeapsInBounds.Proofs.Golomb586Final
open Finset
open LeapsInBounds.Proofs.Golomb586EndpointTable
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

private theorem dist_ne {s : Finset ℕ} (hs : s.card = 29)
    (hg : Golomb.IsGolomb s) (p q : Fin 29 × Fin 29)
    (hp : p.1 < p.2) (hq : q.1 < q.2) (hne : p ≠ q) :
    s.orderEmbOfFin hs p.2 - s.orderEmbOfFin hs p.1 ≠
      s.orderEmbOfFin hs q.2 - s.orderEmbOfFin hs q.1 := by
  let a := s.orderEmbOfFin hs
  intro he
  obtain ⟨h1,h2⟩ := hg _ (s.orderEmbOfFin_mem hs p.1)
    _ (s.orderEmbOfFin_mem hs p.2) _ (s.orderEmbOfFin_mem hs q.1)
    _ (s.orderEmbOfFin_mem hs q.2) (a.strictMono hp) (a.strictMono hq) he
  exact hne (Prod.ext (a.injective h1) (a.injective h2))

-- Every length-585 ruler has one of the 14 ordered endpoint patterns.
private theorem endpoint_pattern {s : Finset ℕ} (hs : s.card = 29)
    (hg : Golomb.IsGolomb s)
    (hL : s.orderEmbOfFin hs 28 - s.orderEmbOfFin hs 0 = 585) :
    let a := s.orderEmbOfFin hs
    (⟨a 1-a 0, a 2-a 1, a 3-a 2, a 28-a 27, a 27-a 26, a 26-a 25⟩ : End6)
      ∈ endpointTable := by
  let a := s.orderEmbOfFin hs
  change (⟨a 1-a 0, a 2-a 1, a 3-a 2, a 28-a 27, a 27-a 26, a 26-a 25⟩ : End6) ∈ endpointTable
  apply endpoint_reduction
  · exact Nat.sub_pos_of_lt (a.strictMono (by decide : ( 0 : Fin 29) < 1))
  · exact Nat.sub_pos_of_lt (a.strictMono (by decide : ( 1 : Fin 29) < 2))
  · exact Nat.sub_pos_of_lt (a.strictMono (by decide : ( 2 : Fin 29) < 3))
  · exact Nat.sub_pos_of_lt (a.strictMono (by decide : ( 27 : Fin 29) < 28))
  · exact Nat.sub_pos_of_lt (a.strictMono (by decide : ( 26 : Fin 29) < 27))
  · exact Nat.sub_pos_of_lt (a.strictMono (by decide : ( 25 : Fin 29) < 26))
  · exact Golomb586EndpointBudget.endpoint_budget hs hg hL
  ·
    have hm0_1 : a 0 < a 1 := a.strictMono (by decide)
    have hm1_2 : a 1 < a 2 := a.strictMono (by decide)
    have hm2_3 : a 2 < a 3 := a.strictMono (by decide)
    have hm25_26 : a 25 < a 26 := a.strictMono (by decide)
    have hm26_27 : a 26 < a 27 := a.strictMono (by decide)
    have hm27_28 : a 27 < a 28 := a.strictMono (by decide)
    have ht0 : (a 1-a 0)+(a 2-a 1) = a 2 - a 0 := by omega
    have ht1 : (a 2-a 1)+(a 3-a 2) = a 3 - a 1 := by omega
    have ht2 : (a 1-a 0)+(a 2-a 1)+(a 3-a 2) = a 3 - a 0 := by omega
    have ht3 : (a 28-a 27)+(a 27-a 26) = a 28 - a 26 := by omega
    have ht4 : (a 27-a 26)+(a 26-a 25) = a 27 - a 25 := by omega
    have ht5 : (a 28-a 27)+(a 27-a 26)+(a 26-a 25) = a 28 - a 25 := by omega
    have hn0 : a 1 - a 0 ≠ a 2 - a 1 := dist_ne hs hg (0, 1) (1, 2) (by decide) (by decide) (by decide)
    have hn1 : a 1 - a 0 ≠ a 3 - a 2 := dist_ne hs hg (0, 1) (2, 3) (by decide) (by decide) (by decide)
    have hn2 : a 1 - a 0 ≠ a 2 - a 0 := dist_ne hs hg (0, 1) (0, 2) (by decide) (by decide) (by decide)
    have hn3 : a 1 - a 0 ≠ a 3 - a 1 := dist_ne hs hg (0, 1) (1, 3) (by decide) (by decide) (by decide)
    have hn4 : a 1 - a 0 ≠ a 3 - a 0 := dist_ne hs hg (0, 1) (0, 3) (by decide) (by decide) (by decide)
    have hn5 : a 1 - a 0 ≠ a 28 - a 27 := dist_ne hs hg (0, 1) (27, 28) (by decide) (by decide) (by decide)
    have hn6 : a 1 - a 0 ≠ a 27 - a 26 := dist_ne hs hg (0, 1) (26, 27) (by decide) (by decide) (by decide)
    have hn7 : a 1 - a 0 ≠ a 26 - a 25 := dist_ne hs hg (0, 1) (25, 26) (by decide) (by decide) (by decide)
    have hn8 : a 1 - a 0 ≠ a 28 - a 26 := dist_ne hs hg (0, 1) (26, 28) (by decide) (by decide) (by decide)
    have hn9 : a 1 - a 0 ≠ a 27 - a 25 := dist_ne hs hg (0, 1) (25, 27) (by decide) (by decide) (by decide)
    have hn10 : a 1 - a 0 ≠ a 28 - a 25 := dist_ne hs hg (0, 1) (25, 28) (by decide) (by decide) (by decide)
    have hn11 : a 2 - a 1 ≠ a 3 - a 2 := dist_ne hs hg (1, 2) (2, 3) (by decide) (by decide) (by decide)
    have hn12 : a 2 - a 1 ≠ a 2 - a 0 := dist_ne hs hg (1, 2) (0, 2) (by decide) (by decide) (by decide)
    have hn13 : a 2 - a 1 ≠ a 3 - a 1 := dist_ne hs hg (1, 2) (1, 3) (by decide) (by decide) (by decide)
    have hn14 : a 2 - a 1 ≠ a 3 - a 0 := dist_ne hs hg (1, 2) (0, 3) (by decide) (by decide) (by decide)
    have hn15 : a 2 - a 1 ≠ a 28 - a 27 := dist_ne hs hg (1, 2) (27, 28) (by decide) (by decide) (by decide)
    have hn16 : a 2 - a 1 ≠ a 27 - a 26 := dist_ne hs hg (1, 2) (26, 27) (by decide) (by decide) (by decide)
    have hn17 : a 2 - a 1 ≠ a 26 - a 25 := dist_ne hs hg (1, 2) (25, 26) (by decide) (by decide) (by decide)
    have hn18 : a 2 - a 1 ≠ a 28 - a 26 := dist_ne hs hg (1, 2) (26, 28) (by decide) (by decide) (by decide)
    have hn19 : a 2 - a 1 ≠ a 27 - a 25 := dist_ne hs hg (1, 2) (25, 27) (by decide) (by decide) (by decide)
    have hn20 : a 2 - a 1 ≠ a 28 - a 25 := dist_ne hs hg (1, 2) (25, 28) (by decide) (by decide) (by decide)
    have hn21 : a 3 - a 2 ≠ a 2 - a 0 := dist_ne hs hg (2, 3) (0, 2) (by decide) (by decide) (by decide)
    have hn22 : a 3 - a 2 ≠ a 3 - a 1 := dist_ne hs hg (2, 3) (1, 3) (by decide) (by decide) (by decide)
    have hn23 : a 3 - a 2 ≠ a 3 - a 0 := dist_ne hs hg (2, 3) (0, 3) (by decide) (by decide) (by decide)
    have hn24 : a 3 - a 2 ≠ a 28 - a 27 := dist_ne hs hg (2, 3) (27, 28) (by decide) (by decide) (by decide)
    have hn25 : a 3 - a 2 ≠ a 27 - a 26 := dist_ne hs hg (2, 3) (26, 27) (by decide) (by decide) (by decide)
    have hn26 : a 3 - a 2 ≠ a 26 - a 25 := dist_ne hs hg (2, 3) (25, 26) (by decide) (by decide) (by decide)
    have hn27 : a 3 - a 2 ≠ a 28 - a 26 := dist_ne hs hg (2, 3) (26, 28) (by decide) (by decide) (by decide)
    have hn28 : a 3 - a 2 ≠ a 27 - a 25 := dist_ne hs hg (2, 3) (25, 27) (by decide) (by decide) (by decide)
    have hn29 : a 3 - a 2 ≠ a 28 - a 25 := dist_ne hs hg (2, 3) (25, 28) (by decide) (by decide) (by decide)
    have hn30 : a 2 - a 0 ≠ a 3 - a 1 := dist_ne hs hg (0, 2) (1, 3) (by decide) (by decide) (by decide)
    have hn31 : a 2 - a 0 ≠ a 3 - a 0 := dist_ne hs hg (0, 2) (0, 3) (by decide) (by decide) (by decide)
    have hn32 : a 2 - a 0 ≠ a 28 - a 27 := dist_ne hs hg (0, 2) (27, 28) (by decide) (by decide) (by decide)
    have hn33 : a 2 - a 0 ≠ a 27 - a 26 := dist_ne hs hg (0, 2) (26, 27) (by decide) (by decide) (by decide)
    have hn34 : a 2 - a 0 ≠ a 26 - a 25 := dist_ne hs hg (0, 2) (25, 26) (by decide) (by decide) (by decide)
    have hn35 : a 2 - a 0 ≠ a 28 - a 26 := dist_ne hs hg (0, 2) (26, 28) (by decide) (by decide) (by decide)
    have hn36 : a 2 - a 0 ≠ a 27 - a 25 := dist_ne hs hg (0, 2) (25, 27) (by decide) (by decide) (by decide)
    have hn37 : a 2 - a 0 ≠ a 28 - a 25 := dist_ne hs hg (0, 2) (25, 28) (by decide) (by decide) (by decide)
    have hn38 : a 3 - a 1 ≠ a 3 - a 0 := dist_ne hs hg (1, 3) (0, 3) (by decide) (by decide) (by decide)
    have hn39 : a 3 - a 1 ≠ a 28 - a 27 := dist_ne hs hg (1, 3) (27, 28) (by decide) (by decide) (by decide)
    have hn40 : a 3 - a 1 ≠ a 27 - a 26 := dist_ne hs hg (1, 3) (26, 27) (by decide) (by decide) (by decide)
    have hn41 : a 3 - a 1 ≠ a 26 - a 25 := dist_ne hs hg (1, 3) (25, 26) (by decide) (by decide) (by decide)
    have hn42 : a 3 - a 1 ≠ a 28 - a 26 := dist_ne hs hg (1, 3) (26, 28) (by decide) (by decide) (by decide)
    have hn43 : a 3 - a 1 ≠ a 27 - a 25 := dist_ne hs hg (1, 3) (25, 27) (by decide) (by decide) (by decide)
    have hn44 : a 3 - a 1 ≠ a 28 - a 25 := dist_ne hs hg (1, 3) (25, 28) (by decide) (by decide) (by decide)
    have hn45 : a 3 - a 0 ≠ a 28 - a 27 := dist_ne hs hg (0, 3) (27, 28) (by decide) (by decide) (by decide)
    have hn46 : a 3 - a 0 ≠ a 27 - a 26 := dist_ne hs hg (0, 3) (26, 27) (by decide) (by decide) (by decide)
    have hn47 : a 3 - a 0 ≠ a 26 - a 25 := dist_ne hs hg (0, 3) (25, 26) (by decide) (by decide) (by decide)
    have hn48 : a 3 - a 0 ≠ a 28 - a 26 := dist_ne hs hg (0, 3) (26, 28) (by decide) (by decide) (by decide)
    have hn49 : a 3 - a 0 ≠ a 27 - a 25 := dist_ne hs hg (0, 3) (25, 27) (by decide) (by decide) (by decide)
    have hn50 : a 3 - a 0 ≠ a 28 - a 25 := dist_ne hs hg (0, 3) (25, 28) (by decide) (by decide) (by decide)
    have hn51 : a 28 - a 27 ≠ a 27 - a 26 := dist_ne hs hg (27, 28) (26, 27) (by decide) (by decide) (by decide)
    have hn52 : a 28 - a 27 ≠ a 26 - a 25 := dist_ne hs hg (27, 28) (25, 26) (by decide) (by decide) (by decide)
    have hn53 : a 28 - a 27 ≠ a 28 - a 26 := dist_ne hs hg (27, 28) (26, 28) (by decide) (by decide) (by decide)
    have hn54 : a 28 - a 27 ≠ a 27 - a 25 := dist_ne hs hg (27, 28) (25, 27) (by decide) (by decide) (by decide)
    have hn55 : a 28 - a 27 ≠ a 28 - a 25 := dist_ne hs hg (27, 28) (25, 28) (by decide) (by decide) (by decide)
    have hn56 : a 27 - a 26 ≠ a 26 - a 25 := dist_ne hs hg (26, 27) (25, 26) (by decide) (by decide) (by decide)
    have hn57 : a 27 - a 26 ≠ a 28 - a 26 := dist_ne hs hg (26, 27) (26, 28) (by decide) (by decide) (by decide)
    have hn58 : a 27 - a 26 ≠ a 27 - a 25 := dist_ne hs hg (26, 27) (25, 27) (by decide) (by decide) (by decide)
    have hn59 : a 27 - a 26 ≠ a 28 - a 25 := dist_ne hs hg (26, 27) (25, 28) (by decide) (by decide) (by decide)
    have hn60 : a 26 - a 25 ≠ a 28 - a 26 := dist_ne hs hg (25, 26) (26, 28) (by decide) (by decide) (by decide)
    have hn61 : a 26 - a 25 ≠ a 27 - a 25 := dist_ne hs hg (25, 26) (25, 27) (by decide) (by decide) (by decide)
    have hn62 : a 26 - a 25 ≠ a 28 - a 25 := dist_ne hs hg (25, 26) (25, 28) (by decide) (by decide) (by decide)
    have hn63 : a 28 - a 26 ≠ a 27 - a 25 := dist_ne hs hg (26, 28) (25, 27) (by decide) (by decide) (by decide)
    have hn64 : a 28 - a 26 ≠ a 28 - a 25 := dist_ne hs hg (26, 28) (25, 28) (by decide) (by decide) (by decide)
    have hn65 : a 27 - a 25 ≠ a 28 - a 25 := dist_ne hs hg (25, 27) (25, 28) (by decide) (by decide) (by decide)
    have hd : [a 1 - a 0, a 2 - a 1, a 3 - a 2, a 2 - a 0, a 3 - a 1, a 3 - a 0, a 28 - a 27, a 27 - a 26, a 26 - a 25, a 28 - a 26, a 27 - a 25, a 28 - a 25].Nodup := by
      simp [List.nodup_cons, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12, hn13, hn14, hn15, hn16, hn17, hn18, hn19, hn20, hn21, hn22, hn23, hn24, hn25, hn26, hn27, hn28, hn29, hn30, hn31, hn32, hn33, hn34, hn35, hn36, hn37, hn38, hn39, hn40, hn41, hn42, hn43, hn44, hn45, hn46, hn47, hn48, hn49, hn50, hn51, hn52, hn53, hn54, hn55, hn56, hn57, hn58, hn59, hn60, hn61, hn62, hn63, hn64, hn65]
    have ht6 : (a 2 - a 0) + (a 3 - a 2) = a 3 - a 0 := by omega
    have ht7 : (a 28 - a 26) + (a 26 - a 25) = a 28 - a 25 := by omega
    simpa [endpointDistances, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7] using hd

-- Every table row is discharged by its own previously compiled exclusion.
private theorem exclude_length_585 {s : Finset ℕ} (hs : s.card = 29)
    (hg : Golomb.IsGolomb s)
    (hL : s.orderEmbOfFin hs 28 - s.orderEmbOfFin hs 0 = 585) : False := by
  let a := s.orderEmbOfFin hs
  have hp := endpoint_pattern hs hg hL
  change (⟨a 1-a 0, a 2-a 1, a 3-a 2, a 28-a 27, a 27-a 26, a 26-a 25⟩ : End6) ∈ endpointTable at hp
  change a 28 - a 0 = 585 at hL
  have hm01 : a 0 ≤ a 1 := a.monotone (by decide)
  have hm12 : a 1 ≤ a 2 := a.monotone (by decide)
  have hm23 : a 2 ≤ a 3 := a.monotone (by decide)
  have hm025 : a 0 ≤ a 25 := a.monotone (by decide)
  have hm2526 : a 25 ≤ a 26 := a.monotone (by decide)
  have hm2627 : a 26 ≤ a 27 := a.monotone (by decide)
  have hm2728 : a 27 ≤ a 28 := a.monotone (by decide)
  simp only [endpointTable, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · -- Golomb586Case5Direct.exclude_case5_0
    have hg0 : a 1-a 0 = 1 := congrArg End6.x1 hp
    have hg1 : a 2-a 1 = 3 := congrArg End6.x2 hp
    have hg2 : a 3-a 2 = 6 := congrArg End6.x3 hp
    have hg3 : a 28-a 27 = 2 := congrArg End6.y1 hp
    have hg4 : a 27-a 26 = 5 := congrArg End6.y2 hp
    have hg5 : a 26-a 25 = 8 := congrArg End6.y3 hp
    have e1 : a 1 - a 0 = 1 := by omega
    have e2 : a 2 - a 0 = 4 := by omega
    have e3 : a 3 - a 0 = 10 := by omega
    have e25 : a 25 - a 0 = 570 := by omega
    have e26 : a 26 - a 0 = 578 := by omega
    have e27 : a 27 - a 0 = 583 := by omega
    exact Golomb586Case5Direct.exclude_case5_0 hs hg e1 e2 e3 e25 e26 e27 hL
  · -- Golomb586Case3Direct.exclude_case3_0
    have hg0 : a 1-a 0 = 1 := congrArg End6.x1 hp
    have hg1 : a 2-a 1 = 3 := congrArg End6.x2 hp
    have hg2 : a 3-a 2 = 6 := congrArg End6.x3 hp
    have hg3 : a 28-a 27 = 2 := congrArg End6.y1 hp
    have hg4 : a 27-a 26 = 5 := congrArg End6.y2 hp
    have hg5 : a 26-a 25 = 11 := congrArg End6.y3 hp
    have e1 : a 1 - a 0 = 1 := by omega
    have e2 : a 2 - a 0 = 4 := by omega
    have e3 : a 3 - a 0 = 10 := by omega
    have e25 : a 25 - a 0 = 567 := by omega
    have e26 : a 26 - a 0 = 578 := by omega
    have e27 : a 27 - a 0 = 583 := by omega
    exact Golomb586Case3Direct.exclude_case3_0 hs hg e1 e2 e3 e25 e26 e27 hL
  · -- Golomb586Case0Orientation0.exclude_case0_0
    have hg0 : a 1-a 0 = 1 := congrArg End6.x1 hp
    have hg1 : a 2-a 1 = 3 := congrArg End6.x2 hp
    have hg2 : a 3-a 2 = 6 := congrArg End6.x3 hp
    have hg3 : a 28-a 27 = 2 := congrArg End6.y1 hp
    have hg4 : a 27-a 26 = 5 := congrArg End6.y2 hp
    have hg5 : a 26-a 25 = 12 := congrArg End6.y3 hp
    have e1 : a 1 - a 0 = 1 := by omega
    have e2 : a 2 - a 0 = 4 := by omega
    have e3 : a 3 - a 0 = 10 := by omega
    have e25 : a 25 - a 0 = 566 := by omega
    have e26 : a 26 - a 0 = 578 := by omega
    have e27 : a 27 - a 0 = 583 := by omega
    exact Golomb586Case0Orientation0.exclude_case0_0 hs hg e1 e2 e3 e25 e26 e27 hL
  · -- Golomb586Case4Direct.exclude_case4_0
    have hg0 : a 1-a 0 = 1 := congrArg End6.x1 hp
    have hg1 : a 2-a 1 = 3 := congrArg End6.x2 hp
    have hg2 : a 3-a 2 = 8 := congrArg End6.x3 hp
    have hg3 : a 28-a 27 = 2 := congrArg End6.y1 hp
    have hg4 : a 27-a 26 = 5 := congrArg End6.y2 hp
    have hg5 : a 26-a 25 = 9 := congrArg End6.y3 hp
    have e1 : a 1 - a 0 = 1 := by omega
    have e2 : a 2 - a 0 = 4 := by omega
    have e3 : a 3 - a 0 = 12 := by omega
    have e25 : a 25 - a 0 = 569 := by omega
    have e26 : a 26 - a 0 = 578 := by omega
    have e27 : a 27 - a 0 = 583 := by omega
    exact Golomb586Case4Direct.exclude_case4_0 hs hg e1 e2 e3 e25 e26 e27 hL
  · -- Golomb586Case2Direct.exclude_case2_0
    have hg0 : a 1-a 0 = 1 := congrArg End6.x1 hp
    have hg1 : a 2-a 1 = 3 := congrArg End6.x2 hp
    have hg2 : a 3-a 2 = 8 := congrArg End6.x3 hp
    have hg3 : a 28-a 27 = 2 := congrArg End6.y1 hp
    have hg4 : a 27-a 26 = 5 := congrArg End6.y2 hp
    have hg5 : a 26-a 25 = 10 := congrArg End6.y3 hp
    have e1 : a 1 - a 0 = 1 := by omega
    have e2 : a 2 - a 0 = 4 := by omega
    have e3 : a 3 - a 0 = 12 := by omega
    have e25 : a 25 - a 0 = 568 := by omega
    have e26 : a 26 - a 0 = 578 := by omega
    have e27 : a 27 - a 0 = 583 := by omega
    exact Golomb586Case2Direct.exclude_case2_0 hs hg e1 e2 e3 e25 e26 e27 hL
  · -- Golomb586Case6Direct.exclude_case6_0
    have hg0 : a 1-a 0 = 1 := congrArg End6.x1 hp
    have hg1 : a 2-a 1 = 3 := congrArg End6.x2 hp
    have hg2 : a 3-a 2 = 12 := congrArg End6.x3 hp
    have hg3 : a 28-a 27 = 2 := congrArg End6.y1 hp
    have hg4 : a 27-a 26 = 5 := congrArg End6.y2 hp
    have hg5 : a 26-a 25 = 6 := congrArg End6.y3 hp
    have e1 : a 1 - a 0 = 1 := by omega
    have e2 : a 2 - a 0 = 4 := by omega
    have e3 : a 3 - a 0 = 16 := by omega
    have e25 : a 25 - a 0 = 572 := by omega
    have e26 : a 26 - a 0 = 578 := by omega
    have e27 : a 27 - a 0 = 583 := by omega
    exact Golomb586Case6Direct.exclude_case6_0 hs hg e1 e2 e3 e25 e26 e27 hL
  · -- Golomb586Case1Direct.exclude_case1_0
    have hg0 : a 1-a 0 = 1 := congrArg End6.x1 hp
    have hg1 : a 2-a 1 = 6 := congrArg End6.x2 hp
    have hg2 : a 3-a 2 = 4 := congrArg End6.x3 hp
    have hg3 : a 28-a 27 = 2 := congrArg End6.y1 hp
    have hg4 : a 27-a 26 = 3 := congrArg End6.y2 hp
    have hg5 : a 26-a 25 = 9 := congrArg End6.y3 hp
    have e1 : a 1 - a 0 = 1 := by omega
    have e2 : a 2 - a 0 = 7 := by omega
    have e3 : a 3 - a 0 = 11 := by omega
    have e25 : a 25 - a 0 = 571 := by omega
    have e26 : a 26 - a 0 = 580 := by omega
    have e27 : a 27 - a 0 = 583 := by omega
    exact Golomb586Case1Direct.exclude_case1_0 hs hg e1 e2 e3 e25 e26 e27 hL
  · -- Golomb586Case1Direct.exclude_case1_1
    have hg0 : a 1-a 0 = 2 := congrArg End6.x1 hp
    have hg1 : a 2-a 1 = 3 := congrArg End6.x2 hp
    have hg2 : a 3-a 2 = 9 := congrArg End6.x3 hp
    have hg3 : a 28-a 27 = 1 := congrArg End6.y1 hp
    have hg4 : a 27-a 26 = 6 := congrArg End6.y2 hp
    have hg5 : a 26-a 25 = 4 := congrArg End6.y3 hp
    have e1 : a 1 - a 0 = 2 := by omega
    have e2 : a 2 - a 0 = 5 := by omega
    have e3 : a 3 - a 0 = 14 := by omega
    have e25 : a 25 - a 0 = 574 := by omega
    have e26 : a 26 - a 0 = 578 := by omega
    have e27 : a 27 - a 0 = 584 := by omega
    exact Golomb586Case1Direct.exclude_case1_1 hs hg e1 e2 e3 e25 e26 e27 hL
  · -- Golomb586Case6Direct.exclude_case6_1
    have hg0 : a 1-a 0 = 2 := congrArg End6.x1 hp
    have hg1 : a 2-a 1 = 5 := congrArg End6.x2 hp
    have hg2 : a 3-a 2 = 6 := congrArg End6.x3 hp
    have hg3 : a 28-a 27 = 1 := congrArg End6.y1 hp
    have hg4 : a 27-a 26 = 3 := congrArg End6.y2 hp
    have hg5 : a 26-a 25 = 12 := congrArg End6.y3 hp
    have e1 : a 1 - a 0 = 2 := by omega
    have e2 : a 2 - a 0 = 7 := by omega
    have e3 : a 3 - a 0 = 13 := by omega
    have e25 : a 25 - a 0 = 569 := by omega
    have e26 : a 26 - a 0 = 581 := by omega
    have e27 : a 27 - a 0 = 584 := by omega
    exact Golomb586Case6Direct.exclude_case6_1 hs hg e1 e2 e3 e25 e26 e27 hL
  · -- Golomb586Case5Direct.exclude_case5_1
    have hg0 : a 1-a 0 = 2 := congrArg End6.x1 hp
    have hg1 : a 2-a 1 = 5 := congrArg End6.x2 hp
    have hg2 : a 3-a 2 = 8 := congrArg End6.x3 hp
    have hg3 : a 28-a 27 = 1 := congrArg End6.y1 hp
    have hg4 : a 27-a 26 = 3 := congrArg End6.y2 hp
    have hg5 : a 26-a 25 = 6 := congrArg End6.y3 hp
    have e1 : a 1 - a 0 = 2 := by omega
    have e2 : a 2 - a 0 = 7 := by omega
    have e3 : a 3 - a 0 = 15 := by omega
    have e25 : a 25 - a 0 = 575 := by omega
    have e26 : a 26 - a 0 = 581 := by omega
    have e27 : a 27 - a 0 = 584 := by omega
    exact Golomb586Case5Direct.exclude_case5_1 hs hg e1 e2 e3 e25 e26 e27 hL
  · -- Golomb586Case4Direct.exclude_case4_1
    have hg0 : a 1-a 0 = 2 := congrArg End6.x1 hp
    have hg1 : a 2-a 1 = 5 := congrArg End6.x2 hp
    have hg2 : a 3-a 2 = 9 := congrArg End6.x3 hp
    have hg3 : a 28-a 27 = 1 := congrArg End6.y1 hp
    have hg4 : a 27-a 26 = 3 := congrArg End6.y2 hp
    have hg5 : a 26-a 25 = 8 := congrArg End6.y3 hp
    have e1 : a 1 - a 0 = 2 := by omega
    have e2 : a 2 - a 0 = 7 := by omega
    have e3 : a 3 - a 0 = 16 := by omega
    have e25 : a 25 - a 0 = 573 := by omega
    have e26 : a 26 - a 0 = 581 := by omega
    have e27 : a 27 - a 0 = 584 := by omega
    exact Golomb586Case4Direct.exclude_case4_1 hs hg e1 e2 e3 e25 e26 e27 hL
  · -- Golomb586Case2Direct.exclude_case2_1
    have hg0 : a 1-a 0 = 2 := congrArg End6.x1 hp
    have hg1 : a 2-a 1 = 5 := congrArg End6.x2 hp
    have hg2 : a 3-a 2 = 10 := congrArg End6.x3 hp
    have hg3 : a 28-a 27 = 1 := congrArg End6.y1 hp
    have hg4 : a 27-a 26 = 3 := congrArg End6.y2 hp
    have hg5 : a 26-a 25 = 8 := congrArg End6.y3 hp
    have e1 : a 1 - a 0 = 2 := by omega
    have e2 : a 2 - a 0 = 7 := by omega
    have e3 : a 3 - a 0 = 17 := by omega
    have e25 : a 25 - a 0 = 573 := by omega
    have e26 : a 26 - a 0 = 581 := by omega
    have e27 : a 27 - a 0 = 584 := by omega
    exact Golomb586Case2Direct.exclude_case2_1 hs hg e1 e2 e3 e25 e26 e27 hL
  · -- Golomb586Case3Direct.exclude_case3_1
    have hg0 : a 1-a 0 = 2 := congrArg End6.x1 hp
    have hg1 : a 2-a 1 = 5 := congrArg End6.x2 hp
    have hg2 : a 3-a 2 = 11 := congrArg End6.x3 hp
    have hg3 : a 28-a 27 = 1 := congrArg End6.y1 hp
    have hg4 : a 27-a 26 = 3 := congrArg End6.y2 hp
    have hg5 : a 26-a 25 = 6 := congrArg End6.y3 hp
    have e1 : a 1 - a 0 = 2 := by omega
    have e2 : a 2 - a 0 = 7 := by omega
    have e3 : a 3 - a 0 = 18 := by omega
    have e25 : a 25 - a 0 = 575 := by omega
    have e26 : a 26 - a 0 = 581 := by omega
    have e27 : a 27 - a 0 = 584 := by omega
    exact Golomb586Case3Direct.exclude_case3_1 hs hg e1 e2 e3 e25 e26 e27 hL
  · -- Golomb586Case0Orientation1.exclude_case0_1
    have hg0 : a 1-a 0 = 2 := congrArg End6.x1 hp
    have hg1 : a 2-a 1 = 5 := congrArg End6.x2 hp
    have hg2 : a 3-a 2 = 12 := congrArg End6.x3 hp
    have hg3 : a 28-a 27 = 1 := congrArg End6.y1 hp
    have hg4 : a 27-a 26 = 3 := congrArg End6.y2 hp
    have hg5 : a 26-a 25 = 6 := congrArg End6.y3 hp
    have e1 : a 1 - a 0 = 2 := by omega
    have e2 : a 2 - a 0 = 7 := by omega
    have e3 : a 3 - a 0 = 19 := by omega
    have e25 : a 25 - a 0 = 575 := by omega
    have e26 : a 26 - a 0 = 581 := by omega
    have e27 : a 27 - a 0 = 584 := by omega
    exact Golomb586Case0Orientation1.exclude_case0_1 hs hg e1 e2 e3 e25 e26 e27 hL

-- Unconditional bound in the project's original statement language.
theorem lower_29 : Golomb.LowerBound 29 586 := by
  intro s hs hg
  let a := s.orderEmbOfFin hs
  have hw : ∃ u ∈ s, ∃ v ∈ s, 585 ≤ v - u :=
    Golomb585WeightedLocal.lower_29 s hs hg
  obtain ⟨u, hu, v, hv, huv⟩ := hw
  have hur : u ∈ Set.range a := by
    change u ∈ Set.range (s.orderEmbOfFin hs)
    rw [Finset.range_orderEmbOfFin]
    exact hu
  have hvr : v ∈ Set.range a := by
    change v ∈ Set.range (s.orderEmbOfFin hs)
    rw [Finset.range_orderEmbOfFin]
    exact hv
  obtain ⟨i, hi⟩ := hur
  obtain ⟨j, hj⟩ := hvr
  have hi0 : (0 : Fin 29) ≤ i := by
    change 0 ≤ i.val
    exact Nat.zero_le _
  have hj28 : j ≤ (28 : Fin 29) := by
    have ht := j.isLt
    change j.val ≤ 28
    omega
  have hmin : a 0 ≤ a i := a.monotone hi0
  have hmax : a j ≤ a 28 := a.monotone hj28
  rw [← hi, ← hj] at huv
  have h585 : 585 ≤ a 28 - a 0 := by omega
  refine ⟨a 0, s.orderEmbOfFin_mem hs 0, a 28, s.orderEmbOfFin_mem hs 28, ?_⟩
  change 586 ≤ a 28 - a 0
  by_contra hn
  have hL : a 28 - a 0 = 585 := by omega
  exact exclude_length_585 hs hg hL

end LeapsInBounds.Proofs.Golomb586Final

#print axioms LeapsInBounds.Proofs.Golomb586Final.lower_29
