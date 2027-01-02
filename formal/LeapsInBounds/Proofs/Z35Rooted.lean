import LeapsInBounds.Proofs.Z35Cut

/-! Rooted prices rule out line types. After each successful step,
every line on the tested side has a type in the shorter displayed list.
For an equal number of heavy lines, apply the same step in both directions. -/
namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Exact35
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def six : List Kind := [(5,3),(6,1),(6,2),(7,0)]
def nine : List Kind := [(5,3),(6,2),(7,0),(7,1)]

private def n6_6p1 : Price :=
  ⟨⟨1550, 250, -196, -50, 25, 38, 62⟩, ⟨1488, 240, -196, -48, 24, 60, 36⟩, 12, 0, 0, 0, 0⟩
private def n6_6t1 : List Kind :=
  [(5,3),(5,4),(6,1),(6,2),(7,0),(7,1)]

private def n6_6p2 : Price :=
  ⟨⟨276, 42, 0, -24, 12, 22, 0⟩, ⟨62, 10, -182, -2, 1, 4, 0⟩, 2, 0, 0, 0, 0⟩
private def n6_6t2 : List Kind :=
  [(5,3),(6,1),(6,2),(7,0),(7,1)]

private def n6_6p3 : Price :=
  ⟨⟨54, 9, 8, 0, 0, 3, 0⟩, ⟨18, 3, 0, 0, 0, 1, 0⟩, 1, 0, 0, 0, 0⟩

theorem casen6_6 {M : Grid} (H : Candidate M)
    (rh : pop M = 6) (ck : pop (flipBoard M) = 6) :
    Within M six ∧ Within (flipBoard M) six := by
  have a0 := initial H
  have b0 := initial (reverse H)
  have u1 : checks n6_6p1 6 6 allKinds allKinds n6_6t1 = true := by decide +kernel
  have a1 := cut H rh ck a0 b0 _ u1
  have b1 := cut (reverse H) ck rh b0 a0 _ u1
  have u2 : checks n6_6p2 6 6 n6_6t1 n6_6t1 n6_6t2 = true := by decide +kernel
  have a2 := cut H rh ck a1 b1 _ u2
  have b2 := cut (reverse H) ck rh b1 a1 _ u2
  have u3 : checks n6_6p3 6 6 n6_6t2 n6_6t2 six = true := by decide +kernel
  have a3 := cut H rh ck a2 b2 _ u3
  have b3 := cut (reverse H) ck rh b2 a2 _ u3
  exact ⟨a3,b3⟩

private def n7_7p1 : Price :=
  ⟨⟨372, 60, -189, -12, 6, 15, 9⟩, ⟨552, 87, -42, -30, 15, 27, 12⟩, -3, 20, -15, 0, -5⟩
private def n7_7t1 : List Kind :=
  [(5,1),(5,2),(5,3),(5,4),(6,0),(6,1),(6,2),(6,3),(7,0),(7,1),(7,2)]

private def n7_7p2 : Price :=
  ⟨⟨26, 4, -126, -2, 1, 2, 0⟩, ⟨208, 32, 0, -16, 8, 16, 0⟩, 0, 0, 0, 0, 0⟩

theorem casen7_7 {M : Grid} (H : Candidate M)
    (rh : pop M = 7) (ck : pop (flipBoard M) = 7) :
    False := by
  have a0 := initial H
  have b0 := initial (reverse H)
  have u1 : checks n7_7p1 7 7 allKinds allKinds n7_7t1 = true := by decide +kernel
  have a1 := cut H rh ck a0 b0 _ u1
  have b1 := cut (reverse H) ck rh b0 a0 _ u1
  have u2 : checks n7_7p2 7 7 n7_7t1 n7_7t1 [] = true := by decide +kernel
  have a2 := cut H rh ck a1 b1 _ u2
  exact List.not_mem_nil (a2 0)

private def n8_8p1 : Price :=
  ⟨⟨3888, 612, -420, -216, 108, 216, 36⟩, ⟨7878, 1296, -534, -102, 51, 102, 17⟩, 0, -5035, 0, 1007, 0⟩
private def n8_8t1 : List Kind :=
  [(0,0),(1,0),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3),(4,4),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(6,6),(7,0),(7,1),(7,2),(7,3),(7,4),(7,5),(7,6)]

private def n8_8p2 : Price :=
  ⟨⟨220, 36, -203, -4, 2, 9, 3⟩, ⟨480, 75, 8, -30, 15, 25, 10⟩, -5, 100, -75, 0, -25⟩
private def n8_8t2 : List Kind :=
  [(3,0),(4,0),(4,1),(4,2),(5,0),(5,1),(5,2),(5,3),(5,4),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(7,0),(7,1),(7,2),(7,3),(7,4)]

private def n8_8p3 : Price :=
  ⟨⟨208, 32, 0, -16, 8, 16, 0⟩, ⟨26, 4, -126, -2, 1, 2, 0⟩, 0, 0, 0, 0, 0⟩

theorem casen8_8 {M : Grid} (H : Candidate M)
    (rh : pop M = 8) (ck : pop (flipBoard M) = 8) :
    False := by
  have a0 := initial H
  have b0 := initial (reverse H)
  have u1 : checks n8_8p1 8 8 allKinds allKinds n8_8t1 = true := by decide +kernel
  have a1 := cut H rh ck a0 b0 _ u1
  have b1 := cut (reverse H) ck rh b0 a0 _ u1
  have u2 : checks n8_8p2 8 8 n8_8t1 n8_8t1 n8_8t2 = true := by decide +kernel
  have a2 := cut H rh ck a1 b1 _ u2
  have b2 := cut (reverse H) ck rh b1 a1 _ u2
  have u3 : checks n8_8p3 8 8 n8_8t2 n8_8t2 [] = true := by decide +kernel
  have a3 := cut H rh ck a2 b2 _ u3
  exact List.not_mem_nil (a3 0)

private def n9_8p1 : Price :=
  ⟨⟨6600, 1045, -7657, -330, 165, 385, 0⟩, ⟨15456, 2300, -1646, -1104, 276, 644, 0⟩, -55, -3864, 147, 552, 552⟩
private def n9_8t1 : List Kind :=
  [(0,0),(1,0),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3),(4,4),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(6,6),(7,0),(7,1),(7,2),(7,3),(7,4),(7,5)]

private def n9_8p2 : Price :=
  ⟨⟨196, 32, 0, -4, 2, 8, 3⟩, ⟨6, 0, -42, -4, 1, 0, 0⟩, -4, 0, 0, 0, 0⟩
private def n9_8t2 : List Kind :=
  [(3,2),(3,3),(4,1),(4,2),(4,3),(4,4),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(6,6),(7,0),(7,1),(7,2),(7,3),(7,4),(7,5)]

private def n9_8p3 : Price :=
  ⟨⟨124, 20, -63, -4, 2, 5, 3⟩, ⟨184, 29, -14, -10, 5, 9, 4⟩, -1, 36, -27, 0, -9⟩
private def n9_8t3 : List Kind :=
  [(4,1),(4,2),(4,3),(5,0),(5,1),(5,2),(5,3),(5,4),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(7,0),(7,1),(7,2),(7,3),(7,4)]

private def n9_8p4 : Price :=
  ⟨⟨3906, 630, -3220, -126, 63, 210, 42⟩, ⟨7536, 1176, -396, -476, 236, 392, 156⟩, -84, 1568, -1176, 0, -392⟩
private def n9_8t4 : List Kind :=
  [(4,1),(4,2),(5,0),(5,1),(5,2),(5,3),(5,4),(6,0),(6,1),(6,2),(6,3),(6,4),(7,0),(7,1),(7,2),(7,3),(7,4)]

private def n9_8p5 : Price :=
  ⟨⟨26, 4, 2, -2, 1, 2, 0⟩, ⟨0, 0, -16, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩
private def n9_8t5 : List Kind :=
  [(4,2),(5,2),(5,3),(6,1),(6,2),(7,0),(7,1)]

private def n9_8p6 : Price :=
  ⟨⟨1408, 224, -976, -56, 24, 56, 32⟩, ⟨1846, 284, -306, -142, 71, 142, 0⟩, 0, 156, -104, 0, -52⟩
private def n9_8t6 : List Kind :=
  [(5,0),(5,1),(5,2),(5,3),(6,0),(6,1),(6,2),(6,3),(6,4),(7,0),(7,1),(7,2)]

private def n9_8p7 : Price :=
  ⟨⟨0, 0, -32, 0, 0, 0, 0⟩, ⟨78, 12, 6, -4, 1, 4, 0⟩, 0, 0, 0, 0, 0⟩

theorem casen9_8 {M : Grid} (H : Candidate M)
    (rh : pop M = 9) (ck : pop (flipBoard M) = 8) :
    False := by
  have a0 := initial H
  have b0 := initial (reverse H)
  have u1 : checks n9_8p1 9 8 allKinds allKinds n9_8t1 = true := by decide +kernel
  have a1 := cut H rh ck a0 b0 _ u1
  have u2 : checks n9_8p2 9 8 n9_8t1 allKinds n9_8t2 = true := by decide +kernel
  have a2 := cut H rh ck a1 b0 _ u2
  have u3 : checks n9_8p3 9 8 n9_8t2 allKinds n9_8t3 = true := by decide +kernel
  have a3 := cut H rh ck a2 b0 _ u3
  have u4 : checks n9_8p4 9 8 n9_8t3 allKinds n9_8t4 = true := by decide +kernel
  have a4 := cut H rh ck a3 b0 _ u4
  have u5 : checks n9_8p5 9 8 n9_8t4 allKinds n9_8t5 = true := by decide +kernel
  have a5 := cut H rh ck a4 b0 _ u5
  have u6 : checks n9_8p6 8 9 allKinds n9_8t5 n9_8t6 = true := by decide +kernel
  have b6 := cut (reverse H) ck rh b0 a5 _ u6
  have u7 : checks n9_8p7 9 8 n9_8t5 n9_8t6 [] = true := by decide +kernel
  have a7 := cut H rh ck a5 b6 _ u7
  exact List.not_mem_nil (a7 0)

private def n9_9p1 : Price :=
  ⟨⟨52680, 8341, -59771, -2634, 1317, 3073, 0⟩, ⟨122640, 18250, -14142, -8760, 2190, 5110, 0⟩, -1391, -30660, 2121, 4380, 4380⟩
private def n9_9t1 : List Kind :=
  [(0,0),(1,0),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3),(4,4),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(6,6),(7,0),(7,1),(7,2),(7,3),(7,4),(7,5),(7,6)]

private def n9_9p2 : Price :=
  ⟨⟨1400, 228, 0, -29, 13, 57, 18⟩, ⟨42, 0, -302, -28, 7, 0, 0⟩, -28, 0, 0, 0, 0⟩
private def n9_9t2 : List Kind :=
  [(3,3),(4,2),(4,3),(4,4),(5,1),(5,2),(5,3),(5,4),(5,5),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(7,0),(7,1),(7,2),(7,3),(7,4)]

private def n9_9p3 : Price :=
  ⟨⟨0, 0, -48, 0, 0, 0, 0⟩, ⟨108, 17, 11, -6, 3, 6, 1⟩, 0, 24, -18, 0, -6⟩
private def n9_9t3 : List Kind :=
  [(4,2),(4,3),(5,1),(5,2),(5,3),(5,4),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(7,0),(7,1),(7,2),(7,3),(7,4)]

private def n9_9p4 : Price :=
  ⟨⟨898, 142, -338, -36, 13, 50, 0⟩, ⟨742, 112, -260, -56, 21, 42, 0⟩, -14, 126, -84, 0, -42⟩
private def n9_9t4 : List Kind :=
  [(5,1),(5,2),(5,3),(5,4),(6,0),(6,1),(6,2),(6,3),(6,4),(7,0),(7,1),(7,2),(7,3)]

private def n9_9p5 : Price :=
  ⟨⟨26, 4, -126, -2, 1, 2, 0⟩, ⟨208, 32, 0, -16, 8, 16, 0⟩, 0, 48, -32, 0, -16⟩
private def n9_9t5 : List Kind :=
  [(5,1),(5,2),(5,3),(6,0),(6,1),(6,2),(6,3),(6,4),(7,0),(7,1),(7,2)]

private def n9_9p6 : Price :=
  ⟨⟨840, 132, 0, -32, 8, 44, 0⟩, ⟨18, 0, -286, -12, 3, 0, 0⟩, -12, 0, 0, 0, 0⟩
private def n9_9t6 : List Kind :=
  [(5,3),(6,2),(6,3),(7,0),(7,1)]

private def n9_9p7 : Price :=
  ⟨⟨0, 0, 0, -1, 1, 1, 0⟩, ⟨0, 0, -8, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩

theorem casen9_9 {M : Grid} (H : Candidate M)
    (rh : pop M = 9) (ck : pop (flipBoard M) = 9) :
    Within M nine ∧ Within (flipBoard M) nine := by
  have a0 := initial H
  have b0 := initial (reverse H)
  have u1 : checks n9_9p1 9 9 allKinds allKinds n9_9t1 = true := by decide +kernel
  have a1 := cut H rh ck a0 b0 _ u1
  have b1 := cut (reverse H) ck rh b0 a0 _ u1
  have u2 : checks n9_9p2 9 9 n9_9t1 n9_9t1 n9_9t2 = true := by decide +kernel
  have a2 := cut H rh ck a1 b1 _ u2
  have b2 := cut (reverse H) ck rh b1 a1 _ u2
  have u3 : checks n9_9p3 9 9 n9_9t2 n9_9t2 n9_9t3 = true := by decide +kernel
  have a3 := cut H rh ck a2 b2 _ u3
  have b3 := cut (reverse H) ck rh b2 a2 _ u3
  have u4 : checks n9_9p4 9 9 n9_9t3 n9_9t3 n9_9t4 = true := by decide +kernel
  have a4 := cut H rh ck a3 b3 _ u4
  have b4 := cut (reverse H) ck rh b3 a3 _ u4
  have u5 : checks n9_9p5 9 9 n9_9t4 n9_9t4 n9_9t5 = true := by decide +kernel
  have a5 := cut H rh ck a4 b4 _ u5
  have b5 := cut (reverse H) ck rh b4 a4 _ u5
  have u6 : checks n9_9p6 9 9 n9_9t5 n9_9t5 n9_9t6 = true := by decide +kernel
  have a6 := cut H rh ck a5 b5 _ u6
  have b6 := cut (reverse H) ck rh b5 a5 _ u6
  have u7 : checks n9_9p7 9 9 n9_9t6 n9_9t6 nine = true := by decide +kernel
  have a7 := cut H rh ck a6 b6 _ u7
  have b7 := cut (reverse H) ck rh b6 a6 _ u7
  exact ⟨a7,b7⟩

private def n10_8p1 : Price :=
  ⟨⟨50400, 7980, -50380, -2520, 1260, 2940, 0⟩, ⟨116052, 17504, -11548, -7352, 1838, 4376, 919⟩, -420, 4480, -3360, 0, -1120⟩
private def n10_8t1 : List Kind :=
  [(5,0),(5,1),(5,2),(5,3),(6,0),(6,1),(6,2),(6,3),(7,0),(7,1),(7,2)]

private def n10_8p2 : Price :=
  ⟨⟨6526, 1004, -6302, -502, 251, 502, 0⟩, ⟨19440, 3024, -2180, -864, 216, 756, 108⟩, 0, 0, 0, 0, 0⟩

theorem casen10_8 {M : Grid} (H : Candidate M)
    (rh : pop M = 10) (ck : pop (flipBoard M) = 8) :
    False := by
  have a0 := initial H
  have b0 := initial (reverse H)
  have u1 : checks n10_8p1 10 8 allKinds allKinds n10_8t1 = true := by decide +kernel
  have a1 := cut H rh ck a0 b0 _ u1
  have u2 : checks n10_8p2 10 8 n10_8t1 allKinds [] = true := by decide +kernel
  have a2 := cut H rh ck a1 b0 _ u2
  exact List.not_mem_nil (a2 0)

private def n10_9p1 : Price :=
  ⟨⟨12480, 1976, -20154, -624, 312, 728, 0⟩, ⟨30996, 4428, -3620, -2952, 738, 1107, 369⟩, -369, -9102, 246, 1230, 1476⟩
private def n10_9t1 : List Kind :=
  [(0,0),(1,0),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3),(4,4),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(7,0),(7,1),(7,2),(7,3),(7,4),(7,5)]

private def n10_9p2 : Price :=
  ⟨⟨61000, 10065, -84554, -610, 305, 2745, 0⟩, ⟨109032, 14955, -5782, -12868, 3217, 4543, 0⟩, -2745, 3416, -2562, 0, -854⟩
private def n10_9t2 : List Kind :=
  [(4,2),(4,3),(4,4),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(7,0),(7,1),(7,2),(7,3),(7,4),(7,5)]

private def n10_9p3 : Price :=
  ⟨⟨1952, 305, -4973, -122, 61, 122, 0⟩, ⟨5712, 772, -924, -720, 180, 238, 0⟩, -122, -720, 720, 0, 360⟩
private def n10_9t3 : List Kind :=
  [(4,2),(4,3),(4,4),(5,1),(5,2),(5,3),(5,4),(5,5),(6,1),(6,2),(6,3),(6,4),(6,5),(7,0),(7,1),(7,2),(7,3),(7,4),(7,5)]

private def n10_9p4 : Price :=
  ⟨⟨96, 15, -107, -6, 3, 6, 0⟩, ⟨240, 36, -36, -16, 4, 10, 0⟩, -6, 40, -28, 0, -10⟩
private def n10_9t4 : List Kind :=
  [(4,2),(4,3),(5,1),(5,2),(5,3),(5,4),(6,1),(6,2),(6,3),(6,4),(7,0),(7,1),(7,2),(7,3),(7,4)]

private def n10_9p5 : Price :=
  ⟨⟨5246, 854, -11531, -122, 61, 305, 0⟩, ⟨12984, 1741, -1110, -1692, 423, 541, 0⟩, -305, 0, 0, 0, 0⟩

theorem casen10_9 {M : Grid} (H : Candidate M)
    (rh : pop M = 10) (ck : pop (flipBoard M) = 9) :
    False := by
  have a0 := initial H
  have b0 := initial (reverse H)
  have u1 : checks n10_9p1 10 9 allKinds allKinds n10_9t1 = true := by decide +kernel
  have a1 := cut H rh ck a0 b0 _ u1
  have u2 : checks n10_9p2 10 9 n10_9t1 allKinds n10_9t2 = true := by decide +kernel
  have a2 := cut H rh ck a1 b0 _ u2
  have u3 : checks n10_9p3 10 9 n10_9t2 allKinds n10_9t3 = true := by decide +kernel
  have a3 := cut H rh ck a2 b0 _ u3
  have u4 : checks n10_9p4 10 9 n10_9t3 allKinds n10_9t4 = true := by decide +kernel
  have a4 := cut H rh ck a3 b0 _ u4
  have u5 : checks n10_9p5 10 9 n10_9t4 allKinds [] = true := by decide +kernel
  have a5 := cut H rh ck a4 b0 _ u5
  exact List.not_mem_nil (a5 0)

private def n10_10p1 : Price :=
  ⟨⟨720, 114, -178, -24, 6, 30, 0⟩, ⟨384, 55, -195, -36, 9, 16, 0⟩, -18, 64, -48, 0, -16⟩
private def n10_10t1 : List Kind :=
  [(5,0),(5,1),(5,2),(5,3),(5,4),(5,5),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(7,0),(7,1),(7,2),(7,3),(7,4),(8,0),(8,1),(8,2),(8,3),(9,0),(9,1),(9,2),(9,3),(10,0),(10,1),(10,2),(11,0),(11,1),(11,2),(12,0),(12,1),(12,2),(13,0),(13,1),(13,2),(14,0),(14,1),(14,2),(15,0),(15,1),(15,2),(16,0),(16,1),(16,2)]

private def n10_10p2 : Price :=
  ⟨⟨2646, 378, -654, -252, 63, 126, 0⟩, ⟨1092, 156, -1838, -104, 26, 52, 0⟩, 0, 0, 0, 0, 0⟩

theorem casen10_10 {M : Grid} (H : Candidate M)
    (rh : pop M = 10) (ck : pop (flipBoard M) = 10) :
    False := by
  have a0 := initial H
  have b0 := initial (reverse H)
  have u1 : checks n10_10p1 10 10 allKinds allKinds n10_10t1 = true := by decide +kernel
  have a1 := cut H rh ck a0 b0 _ u1
  have b1 := cut (reverse H) ck rh b0 a0 _ u1
  have u2 : checks n10_10p2 10 10 n10_10t1 n10_10t1 [] = true := by decide +kernel
  have a2 := cut H rh ck a1 b1 _ u2
  exact List.not_mem_nil (a2 0)
end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Exact35
