import LeapsInBounds.Proofs.Rim.Counts

/-! Twenty further inequalities constrain individual lines. -/
namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Rim37
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

private def n11_11p1 : Price :=
  ⟨⟨17538, 2740, -7820, -732, 183, 366, 0⟩, ⟨18144, 2646, -3624, -1512, 378, 756, 0⟩, 0, 0, 0, 0, 0⟩
private def n11_11t1 : List Kind :=
  [(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(7,0),(7,1),(7,2),(7,3),(7,4)]
private def n11_11p2 : Price :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0⟩, 0, -5, -1, 1, 0⟩
private def n11_11t2 : List Kind :=
  [(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(7,0),(7,1)]
private def n11_11p3 : Price :=
  ⟨⟨6, 0, -2, -4, 1, 0, 0⟩, ⟨0, 0, -28, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩
def eleven : List Kind := [(6,1),(6,2),(6,3),(6,4),(7,1)]

theorem n11_11 {M : Grid} (H : Candidate M)
    (rh : pop M = 11) (ck : pop (flipBoard M) = 11) :
    Within M eleven ∧ Within (flipBoard M) eleven := by
  have a0 := initial H
  have b0 := initial (reverse H)
  have u1 : checks n11_11p1 11 11 allKinds allKinds n11_11t1 = true := by decide +kernel
  have a1 := cut H rh ck a0 b0 _ u1
  have b1 := cut (reverse H) ck rh b0 a0 _ u1
  have u2 : checks n11_11p2 11 11 n11_11t1 n11_11t1 n11_11t2 = true := by decide +kernel
  have a2 := cut H rh ck a1 b1 _ u2
  have b2 := cut (reverse H) ck rh b1 a1 _ u2
  have u3 : checks n11_11p3 11 11 n11_11t2 n11_11t2 eleven = true := by decide +kernel
  have a3 := cut H rh ck a2 b2 _ u3
  have b3 := cut (reverse H) ck rh b2 a2 _ u3
  exact ⟨a3,b3⟩

private def n12_11p1 : Price :=
  ⟨⟨36312, 5413, -36456, -2556, 639, 1513, 0⟩, ⟨71748, 10455, -11936, -6012, 1503, 2771, 0⟩, -235, 5244, -1748, 0, -1748⟩
private def n12_11t1 : List Kind :=
  [(5,2),(5,3),(6,0),(6,1),(6,2),(6,3),(6,4),(7,0),(7,1),(7,2)]
private def n12_11p2 : Price :=
  ⟨⟨1098, 183, -1984, 0, 0, 61, 0⟩, ⟨2424, 323, 60, -324, 81, 101, 0⟩, -61, 0, 0, 0, 0⟩

theorem n12_11 {M : Grid} (H : Candidate M)
    (rh : pop M = 12) (ck : pop (flipBoard M) = 11) :
    False := by
  have a0 := initial H
  have b0 := initial (reverse H)
  have u1 : checks n12_11p1 12 11 allKinds allKinds n12_11t1 = true := by decide +kernel
  have a1 := cut H rh ck a0 b0 _ u1
  have u2 : checks n12_11p2 12 11 n12_11t1 allKinds [] = true := by decide +kernel
  have a2 := cut H rh ck a1 b0 _ u2
  exact List.not_mem_nil (a2 0)

private def n12_12p1 : Price :=
  ⟨⟨36312, 5413, -36456, -2556, 639, 1513, 0⟩, ⟨71748, 10455, -11936, -6012, 1503, 2771, 0⟩, -235, 5244, -1748, 0, -1748⟩
private def n12_12t1 : List Kind :=
  [(5,1),(5,2),(5,3),(5,4),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(7,0),(7,1),(7,2),(7,3)]
private def n12_12p2 : Price :=
  ⟨⟨468, 68, 0, -40, 10, 22, 0⟩, ⟨6, 0, -262, -4, 1, 0, 0⟩, -2, 0, 0, 0, 0⟩
def twelve : List Kind := [(5,3),(5,4),(6,2),(6,3),(7,1),(7,2)]

theorem n12_12 {M : Grid} (H : Candidate M)
    (rh : pop M = 12) (ck : pop (flipBoard M) = 12) :
    Within M twelve ∧ Within (flipBoard M) twelve := by
  have a0 := initial H
  have b0 := initial (reverse H)
  have u1 : checks n12_12p1 12 12 allKinds allKinds n12_12t1 = true := by decide +kernel
  have a1 := cut H rh ck a0 b0 _ u1
  have b1 := cut (reverse H) ck rh b0 a0 _ u1
  have u2 : checks n12_12p2 12 12 n12_12t1 n12_12t1 twelve = true := by decide +kernel
  have a2 := cut H rh ck a1 b1 _ u2
  have b2 := cut (reverse H) ck rh b1 a1 _ u2
  exact ⟨a2,b2⟩

private def n13_12p1 : Price :=
  ⟨⟨66840, 9191, -56460, -7796, 1949, 2785, 0⟩, ⟨146958, 22225, -38634, -9072, 2268, 5649, 0⟩, 1113, 11382, -3794, 0, -3794⟩
private def n13_12t1 : List Kind :=
  [(5,2),(6,0),(6,1),(6,2),(6,3),(6,4),(7,0),(7,1),(7,2)]
private def n13_12p2 : Price :=
  ⟨⟨30, 4, 0, -4, 1, 2, 0⟩, ⟨0, 0, -26, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩

theorem n13_12 {M : Grid} (H : Candidate M)
    (rh : pop M = 13) (ck : pop (flipBoard M) = 12) :
    False := by
  have a0 := initial H
  have b0 := initial (reverse H)
  have u1 : checks n13_12p1 13 12 allKinds allKinds n13_12t1 = true := by decide +kernel
  have a1 := cut H rh ck a0 b0 _ u1
  have u2 : checks n13_12p2 13 12 n13_12t1 allKinds [] = true := by decide +kernel
  have a2 := cut H rh ck a1 b0 _ u2
  exact List.not_mem_nil (a2 0)

private def n13_13p1 : Price :=
  ⟨⟨36312, 5413, -36456, -2556, 639, 1513, 0⟩, ⟨71748, 10455, -11936, -6012, 1503, 2771, 0⟩, -235, 5244, -1748, 0, -1748⟩
private def n13_13t1 : List Kind :=
  [(5,0),(5,1),(5,2),(5,3),(5,4),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(7,0),(7,1),(7,2),(7,3)]
private def n13_13p2 : Price :=
  ⟨⟨0, 0, -26, 0, 0, 0, 0⟩, ⟨42, 6, 2, -4, 1, 2, 0⟩, 0, 8, -4, 0, -2⟩
private def n13_13t2 : List Kind :=
  [(5,0),(5,1),(5,2),(5,3),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(7,0),(7,1),(7,2),(7,3)]
private def n13_13p3 : Price :=
  ⟨⟨960, 138, 0, -66, 11, 46, 0⟩, ⟨6, 0, -420, -4, 1, 0, 0⟩, -2, 0, 0, 0, 0⟩
private def n13_13t3 : List Kind :=
  [(5,3),(6,3),(6,4),(7,1),(7,2)]
private def n13_13p4 : Price :=
  ⟨⟨12, 0, -384, -6, 1, 0, 0⟩, ⟨660, 96, 0, -58, 15, 32, 0⟩, 4, 96, -32, 0, -32⟩
private def n13_13t4 : List Kind :=
  [(6,3),(6,4),(7,1),(7,2)]
private def n13_13p5 : Price :=
  ⟨⟨12, 0, -10, -6, 1, 4, 0⟩, ⟨0, 0, -38, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩

theorem n13_13 {M : Grid} (H : Candidate M)
    (rh : pop M = 13) (ck : pop (flipBoard M) = 13) :
    False := by
  have a0 := initial H
  have b0 := initial (reverse H)
  have u1 : checks n13_13p1 13 13 allKinds allKinds n13_13t1 = true := by decide +kernel
  have a1 := cut H rh ck a0 b0 _ u1
  have b1 := cut (reverse H) ck rh b0 a0 _ u1
  have u2 : checks n13_13p2 13 13 n13_13t1 n13_13t1 n13_13t2 = true := by decide +kernel
  have a2 := cut H rh ck a1 b1 _ u2
  have b2 := cut (reverse H) ck rh b1 a1 _ u2
  have u3 : checks n13_13p3 13 13 n13_13t2 n13_13t2 n13_13t3 = true := by decide +kernel
  have a3 := cut H rh ck a2 b2 _ u3
  have b3 := cut (reverse H) ck rh b2 a2 _ u3
  have u4 : checks n13_13p4 13 13 n13_13t3 n13_13t3 n13_13t4 = true := by decide +kernel
  have a4 := cut H rh ck a3 b3 _ u4
  have b4 := cut (reverse H) ck rh b3 a3 _ u4
  have u5 : checks n13_13p5 13 13 n13_13t4 n13_13t4 [] = true := by decide +kernel
  have a5 := cut H rh ck a4 b4 _ u5
  have b5 := cut (reverse H) ck rh b4 a4 _ u5
  exact List.not_mem_nil (a5 0)

private def n14_13p1 : Price :=
  ⟨⟨164688, 24268, -139044, -12720, 3180, 6862, 0⟩, ⟨327288, 48204, -61472, -23254, 5283, 12186, 0⟩, -502, 22092, -7364, 0, -7364⟩
private def n14_13t1 : List Kind :=
  [(5,1),(5,2),(5,3),(5,4),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(7,0),(7,1),(7,2),(7,3)]
private def n14_13p2 : Price :=
  ⟨⟨8106, 1158, -8560, -772, 193, 386, 0⟩, ⟨18900, 2772, -3884, -1386, 315, 756, 0⟩, 0, 2520, -1260, 0, -630⟩
private def n14_13t2 : List Kind :=
  [(5,1),(5,2),(5,3),(6,0),(6,1),(6,2),(6,3),(6,4),(7,0),(7,1),(7,2),(7,3)]
private def n14_13p3 : Price :=
  ⟨⟨72, 12, -30, 0, 0, 4, 0⟩, ⟨12, 0, -6, -6, 1, 0, 0⟩, -4, 0, 0, 0, 0⟩

theorem n14_13 {M : Grid} (H : Candidate M)
    (rh : pop M = 14) (ck : pop (flipBoard M) = 13) :
    False := by
  have a0 := initial H
  have b0 := initial (reverse H)
  have u1 : checks n14_13p1 14 13 allKinds allKinds n14_13t1 = true := by decide +kernel
  have a1 := cut H rh ck a0 b0 _ u1
  have u2 : checks n14_13p2 14 13 n14_13t1 allKinds n14_13t2 = true := by decide +kernel
  have a2 := cut H rh ck a1 b0 _ u2
  have u3 : checks n14_13p3 14 13 n14_13t2 allKinds [] = true := by decide +kernel
  have a3 := cut H rh ck a2 b0 _ u3
  exact List.not_mem_nil (a3 0)

private def n14_14p1 : Price :=
  ⟨⟨295020, 41154, -181098, -24654, 4311, 10440, 0⟩, ⟨514254, 78464, -112654, -28980, 7245, 20082, 0⟩, 5592, 32286, -10762, 0, -10762⟩
private def n14_14t1 : List Kind :=
  [(5,1),(5,2),(5,3),(5,4),(5,5),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(6,6),(7,0),(7,1),(7,2),(7,3),(7,4)]
private def n14_14p2 : Price :=
  ⟨⟨0, 0, -26, 0, 0, 0, 0⟩, ⟨42, 6, 2, -4, 1, 2, 0⟩, 0, 8, -4, 0, -2⟩
private def n14_14t2 : List Kind :=
  [(5,1),(5,2),(5,3),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(7,0),(7,1),(7,2),(7,3),(7,4)]
private def n14_14p3 : Price :=
  ⟨⟨1596, 228, 0, -114, 19, 76, 0⟩, ⟨84, 12, -720, -6, 1, 4, 0⟩, 0, 0, 0, 0, 0⟩

theorem n14_14 {M : Grid} (H : Candidate M)
    (rh : pop M = 14) (ck : pop (flipBoard M) = 14) :
    False := by
  have a0 := initial H
  have b0 := initial (reverse H)
  have u1 : checks n14_14p1 14 14 allKinds allKinds n14_14t1 = true := by decide +kernel
  have a1 := cut H rh ck a0 b0 _ u1
  have b1 := cut (reverse H) ck rh b0 a0 _ u1
  have u2 : checks n14_14p2 14 14 n14_14t1 n14_14t1 n14_14t2 = true := by decide +kernel
  have a2 := cut H rh ck a1 b1 _ u2
  have b2 := cut (reverse H) ck rh b1 a1 _ u2
  have u3 : checks n14_14p3 14 14 n14_14t2 n14_14t2 [] = true := by decide +kernel
  have a3 := cut H rh ck a2 b2 _ u3
  have b3 := cut (reverse H) ck rh b2 a2 _ u3
  exact List.not_mem_nil (a3 0)

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Rim37
