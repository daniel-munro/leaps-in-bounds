import LeapsInBounds.Proofs.Fringe.Counts

/-! Local restrictions from the eleven rooted inequalities. -/
namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Fringe38
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

private def n15_15p1 : Price :=
  ⟨⟨36948, 5732, -11086, -1278, 213, 852, 0⟩, ⟨39060, 5646, -5916, -2592, 432, 1302, 0⟩, -426, 0, 0, 0, 0⟩
private def n15_15t1 : List Kind :=
  [(5,3),(5,4),(5,5),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(6,6),(7,0),(7,1),(7,2),(7,3),(7,4),(7,5),(7,6)]
private def n15_15p2 : Price :=
  ⟨⟨6, 1, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩
private def n15_15t2 : List Kind :=
  [(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(6,6),(7,0),(7,1),(7,2),(7,3),(7,4),(7,5),(7,6)]
private def n15_15p3 : Price :=
  ⟨⟨12, 0, -6, -6, 1, 2, 0⟩, ⟨0, 0, -38, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩
private def n15_15t3 : List Kind :=
  [(6,1),(6,2),(6,3),(6,4),(6,5),(6,6),(7,0),(7,1),(7,2),(7,3),(7,4),(7,5)]
private def n15_15p4 : Price :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0⟩, 0, -5, -1, 1, 0⟩
private def n15_15t4 : List Kind :=
  [(6,1),(6,2),(6,3),(6,4),(6,5),(6,6),(7,0),(7,1),(7,2)]
private def n15_15p5 : Price :=
  ⟨⟨12, 0, -2, -6, 1, 0, 0⟩, ⟨0, 0, -42, 0, 0, 4, 0⟩, 4, 24, -16, 0, -4⟩
private def n15_15t5 : List Kind :=
  [(6,1),(6,2),(6,3),(6,4),(6,5),(7,0),(7,1),(7,2)]
private def n15_15p6 : Price :=
  ⟨⟨12, 0, -2, -6, 1, 0, 0⟩, ⟨0, 0, -42, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩
def fifteen : List Kind := [(6,1),(6,2),(6,3),(6,4),(6,5),(7,1),(7,2)]

theorem n15_15 {M : Grid} (H : Candidate M)
    (rh : pop M = 15) (ck : pop (flipBoard M) = 15) :
    Within M fifteen ∧ Within (flipBoard M) fifteen := by
  have a0 := initial H
  have b0 := initial (reverse H)
  have u1 : checks n15_15p1 15 15 allKinds allKinds n15_15t1 = true := by decide +kernel
  have a1 := cut H rh ck a0 b0 _ u1
  have b1 := cut (reverse H) ck rh b0 a0 _ u1
  have u2 : checks n15_15p2 15 15 n15_15t1 n15_15t1 n15_15t2 = true := by decide +kernel
  have a2 := cut H rh ck a1 b1 _ u2
  have b2 := cut (reverse H) ck rh b1 a1 _ u2
  have u3 : checks n15_15p3 15 15 n15_15t2 n15_15t2 n15_15t3 = true := by decide +kernel
  have a3 := cut H rh ck a2 b2 _ u3
  have b3 := cut (reverse H) ck rh b2 a2 _ u3
  have u4 : checks n15_15p4 15 15 n15_15t3 n15_15t3 n15_15t4 = true := by decide +kernel
  have a4 := cut H rh ck a3 b3 _ u4
  have b4 := cut (reverse H) ck rh b3 a3 _ u4
  have u5 : checks n15_15p5 15 15 n15_15t4 n15_15t4 n15_15t5 = true := by decide +kernel
  have a5 := cut H rh ck a4 b4 _ u5
  have b5 := cut (reverse H) ck rh b4 a4 _ u5
  have u6 : checks n15_15p6 15 15 n15_15t5 n15_15t5 fifteen = true := by decide +kernel
  have a6 := cut H rh ck a5 b5 _ u6
  have b6 := cut (reverse H) ck rh b5 a5 _ u6
  exact ⟨a6,b6⟩

private def n16_15p1 : Price :=
  ⟨⟨11310, 1885, -16653, 0, 0, 377, 0⟩, ⟨19032, 2236, 182, -2808, 468, 559, 0⟩, -377, 912, -228, 0, -228⟩
private def n16_15t1 : List Kind :=
  [(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(6,6),(7,0),(7,1),(7,2),(7,3),(7,4),(7,5),(7,6)]
private def n16_15p2 : Price :=
  ⟨⟨0, 0, -42, 0, 0, 2, 0⟩, ⟨12, 0, -2, -6, 1, 0, 0⟩, -2, 0, 0, 0, 0⟩

theorem n16_15 {M : Grid} (H : Candidate M)
    (rh : pop M = 16) (ck : pop (flipBoard M) = 15) :
    False := by
  have a0 := initial H
  have b0 := initial (reverse H)
  have u1 : checks n16_15p1 16 15 allKinds allKinds n16_15t1 = true := by decide +kernel
  have a1 := cut H rh ck a0 b0 _ u1
  have u2 : checks n16_15p2 16 15 n16_15t1 allKinds [] = true := by decide +kernel
  have a2 := cut H rh ck a1 b0 _ u2
  exact List.not_mem_nil (a2 0)

private def n16_16p1 : Price :=
  ⟨⟨12732, 1948, -10148, -522, 87, 261, 0⟩, ⟨15912, 2052, -2880, -1800, 300, 513, 0⟩, -87, 348, -87, 0, -87⟩
private def n16_16t1 : List Kind :=
  [(5,4),(5,5),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(6,6),(7,0),(7,1),(7,2),(7,3),(7,4),(7,5)]
private def n16_16p2 : Price :=
  ⟨⟨60, 8, 2, -6, 1, 2, 0⟩, ⟨0, 0, -38, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩
private def n16_16t2 : List Kind :=
  [(5,4),(5,5),(6,3),(6,4),(7,2),(7,3)]
private def n16_16p3 : Price :=
  ⟨⟨708, 0, 0, -354, 59, 0, 0⟩, ⟨23580, 3872, 0, -174, 29, 786, 0⟩, 118, 3930, -2182, 0, -786⟩
def sixteen : List Kind := [(5,4),(6,3),(6,4),(7,2),(7,3)]

theorem n16_16 {M : Grid} (H : Candidate M)
    (rh : pop M = 16) (ck : pop (flipBoard M) = 16) :
    Within M sixteen ∧ Within (flipBoard M) sixteen := by
  have a0 := initial H
  have b0 := initial (reverse H)
  have u1 : checks n16_16p1 16 16 allKinds allKinds n16_16t1 = true := by decide +kernel
  have a1 := cut H rh ck a0 b0 _ u1
  have b1 := cut (reverse H) ck rh b0 a0 _ u1
  have u2 : checks n16_16p2 16 16 n16_16t1 n16_16t1 n16_16t2 = true := by decide +kernel
  have a2 := cut H rh ck a1 b1 _ u2
  have b2 := cut (reverse H) ck rh b1 a1 _ u2
  have u3 : checks n16_16p3 16 16 n16_16t2 n16_16t2 sixteen = true := by decide +kernel
  have a3 := cut H rh ck a2 b2 _ u3
  have b3 := cut (reverse H) ck rh b2 a2 _ u3
  exact ⟨a3,b3⟩

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Fringe38
