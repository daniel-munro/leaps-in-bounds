import LeapsInBounds.Proofs.ZThreeStep
import LeapsInBounds.Proofs.ZarankiewiczProjectionTree

/- Adapted from the MIT-licensed Leaps in Bounds projection proofs
by Aze-Sh, including the eleven-point encoding and witness tables.
The new packing bound covers 24 and 25 blocks. -/
namespace LeapsInBounds.Proofs.ZarankiewiczProjection.Z.Tighter
open Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
theorem stage12 : ∀ s ∈ lv12, Strong s := by simp [lv12]
def t11_0 : Tree := (.leaf [])
theorem path11_0 : Strong [1606, 1577, 1413, 1330, 1240, 906, 849, 692, 364, 227, 31] := by
  exact extend _ lv12 wnode11_0 t11_0 stage12 (by decide +kernel) (Or.inr ⟨by decide, by decide +kernel⟩)
theorem stage11 : ∀ s ∈ lv11, Strong s := by
  intro s h
  simp only [lv11,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact path11_0
def t10_0 : Tree := (.leaf [[582,1094,1542,1602,1604]])
theorem path10_0 : Strong [1577, 1413, 1330, 1240, 906, 849, 692, 364, 227, 31] := by
  exact extend _ lv11 wnode10_0 t10_0 stage11 (by decide +kernel) (Or.inr ⟨by decide, by decide +kernel⟩)
theorem stage10 : ∀ s ∈ lv10, Strong s := by
  intro s h
  simp only [lv10,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact path10_0
def t9_0 : Tree := (.leaf [[553,1065,1545,1569,1576],[582,1094,1542,1602,1604],[1539],[1548],[1632]])
theorem path9_0 : Strong [1413, 1330, 1240, 906, 849, 692, 364, 227, 31] := by
  exact extend _ lv10 wnode9_0 t9_0 stage10 (by decide +kernel) (Or.inr ⟨by decide, by decide +kernel⟩)
theorem stage9 : ∀ s ∈ lv9, Strong s := by
  intro s h
  simp only [lv9,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact path9_0
def t8_0 : Tree := (.leaf [[389,1409,1412,1157,1285],[553,1065,1576,1545,1569],[582,1094,1602,1542,1604],[1158],[1289],[1632],[1061,1093,1541],[1539,1665],[1548,1796]])
theorem path8_0 : Strong [1330, 1240, 906, 849, 692, 364, 227, 31] := by
  exact extend _ lv9 wnode8_0 t8_0 stage9 (by decide +kernel) (Or.inr ⟨by decide, by decide +kernel⟩)
def t8_1 : Tree := (.leaf [[393,389,1409],[586,582,1602],[1093,1094,1604],[390,774,898],[1666,1542,1158],[1796,1920,1412],[778,650,394,904],[1157,1285]])
theorem path8_1 : Strong [1577, 1330, 1240, 849, 692, 364, 227, 31] := by
  exact extend _ lv9 wnode8_1 t8_1 stage9 (by decide +kernel) (Or.inr ⟨by decide, by decide +kernel⟩)
def t8_2 : Tree := (.leaf [[649,904],[1073,1328],[774,582],[1346,1094],[1604],[306,1298,402],[394,898]])
theorem path8_2 : Strong [1578, 1413, 1240, 849, 692, 364, 227, 31] := by
  exact extend _ lv9 wnode8_2 t8_2 stage9 (by decide +kernel) (Or.inr ⟨by decide, by decide +kernel⟩)
theorem stage8 : ∀ s ∈ lv8, Strong s := by
  intro s h
  simp only [lv8,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact path8_0
  · exact path8_1
  · exact path8_2
def t7_0 : Tree := (.leaf [[306,1074,1298,1328,1314],[389,1409,1412,1157,1285],[553,1065,1545,1576,1569],[582,1094,1602,1604,1542],[1066,1062,1570],[1073,1061,1313],[1093,1541],[1158,1286],[1289,1283],[1300,1796],[1346],[1440,1824],[1548],[1554,1539],[1632],[1665]])
theorem path7_0 : Strong [1240, 906, 849, 692, 364, 227, 31] := by
  exact extend _ lv8 wnode7_0 t7_0 stage8 (by decide +kernel) (Or.inr ⟨by decide, by decide +kernel⟩)
def t7_1 : Tree := (.leaf [[1632,1569,1576],[389,1409,1412,1157,1285],[394,393,904],[553,554],[582,586,1602],[1061,1093,1541],[1158,1094,1542],[1289,1065,1545],[1539,1666,1546],[1548,1604,1796],[1920,1800],[649,1665],[774,390,898],[650,778]])
theorem path7_1 : Strong [1330, 1240, 849, 692, 364, 227, 31] := by
  exact extend _ lv8 wnode7_1 t7_1 stage8 (by decide +kernel) (Or.inr ⟨by decide, by decide +kernel⟩)
def t7_2 : Tree := (.leaf [[402,306,1298],[649,553,1545],[1073,1328,1074],[582,774,1542],[1062,1066,1314,1570],[1346,1094,1602],[1548,1800,1576,1546],[1632,1604],[554,586,650,778],[1539,1554,1666,1794],[394,898,904],[1065,1569],[802,1824],[1290]])
theorem path7_2 : Strong [1413, 1240, 849, 692, 364, 227, 31] := by
  exact extend _ lv8 wnode7_2 t7_2 stage8 (by decide +kernel) (Or.inr ⟨by decide, by decide +kernel⟩)
def t7_3 : Tree := (.leaf [[306,802],[393,1289],[582,586,1602],[1093,1061,1541],[1554,1539,1546,1570],[1665,649,1545],[553,554,1576],[650,904,778],[1066,1074],[1073,1328,1313],[1548,1800],[1632,1604],[1824,1569],[1065]])
theorem path7_3 : Strong [1414, 1240, 849, 692, 364, 227, 31] := by
  exact extend _ lv8 wnode7_3 t7_3 stage8 (by decide +kernel) (Or.inr ⟨by decide, by decide +kernel⟩)
def t7_4 : Tree := (.leaf [[402,306],[586,554,650],[1093,1157,1061],[1632,1576,1569],[389,1409,393],[1440,1328,1313],[904,394],[1066,1074],[1289,1545,1065],[1665,649],[553],[1073]])
theorem path7_4 : Strong [1798, 1240, 849, 692, 364, 227, 31] := by
  exact extend _ lv8 wnode7_4 t7_4 stage8 (by decide +kernel) (Or.inr ⟨by decide, by decide +kernel⟩)
def t7_5 : Tree := (.leaf [[402,306],[582,1094,1604],[1632,1569],[393,389,1409],[553,649],[1300,1328],[1062,1074],[1440,1412],[1665,1541,1157],[1073,1065,1313,1061],[1093,1285],[390,1158]])
theorem path7_5 : Strong [1802, 1240, 849, 692, 364, 227, 31] := by
  exact extend _ lv8 wnode7_5 t7_5 stage8 (by decide +kernel) (Or.inr ⟨by decide, by decide +kernel⟩)
def t7_6 : Tree := (.leaf [[306,1328],[582,1604],[904,393,649],[1061,1313,1073],[1106,1108,1136,1112,1232],[1097,1289,1161],[1169,1665],[1304,408,1176],[1728,712,1224],[216],[1541,1093]])
theorem path7_6 : Strong [1578, 1414, 849, 692, 364, 227, 31] := by
  exact extend _ lv8 wnode7_6 t7_6 stage8 (by decide +kernel) (Or.inr ⟨by decide, by decide +kernel⟩)
def t7_7 : Tree := (.leaf [[802,1824],[216,408,1176],[553,649],[904,393],[1093,1108],[1192,1161,1065],[1074,306,1328],[1169,1232],[1289,1304],[1541,1665,1569],[1136,1080,1073],[1313,1061]])
theorem path7_7 : Strong [1610, 1414, 849, 692, 364, 227, 31] := by
  exact extend _ lv8 wnode7_7 t7_7 stage8 (by decide +kernel) (Or.inr ⟨by decide, by decide +kernel⟩)
def t7_8 : Tree := (.leaf [[582],[1169,1073],[393,408],[778,554,802],[306,1328,1074],[553,1065,1569],[1093,1061,1541],[1106,1108,1136],[1304,1289],[1539,1554,1570],[1066,1080],[1824,1313]])
theorem path7_8 : Strong [1736, 1414, 849, 692, 364, 227, 31] := by
  exact extend _ lv8 wnode7_8 t7_8 stage8 (by decide +kernel) (Or.inr ⟨by decide, by decide +kernel⟩)
def t7_9 : Tree := (.leaf [[216,600,1112],[338,402,786],[389,390],[394,393,408],[582,594],[593,581,585],[649,777],[771,774,773],[792],[1097,1093],[1108,1106,1094],[1164,1161,1176],[1170,1158],[1286],[1541,1157]])
theorem path7_9 : Strong [1984, 1578, 1329, 692, 364, 227, 31] := by
  exact extend _ lv8 wnode7_9 t7_9 stage8 (by decide +kernel) (Or.inr ⟨by decide, by decide +kernel⟩)
def t7_10 : Tree := (.leaf [[1066,554],[1157,389],[390,402],[553,585],[1097,1112],[1170,1232],[773,771,833],[802,786],[216,464],[338,848],[593,600]])
theorem path7_10 : Strong [1928, 1606, 1329, 692, 364, 227, 31] := by
  exact extend _ lv8 wnode7_10 t7_10 stage8 (by decide +kernel) (Or.inr ⟨by decide, by decide +kernel⟩)
def t7_11 : Tree := (.leaf [[216,464],[402,390],[553,554],[1066,1062],[1097,585],[389,1157],[802,771,774],[1220,1093],[833,581,773],[1286,1158],[1541]])
theorem path7_11 : Strong [1928, 1618, 1329, 692, 364, 227, 31] := by
  exact extend _ lv8 wnode7_11 t7_11 stage8 (by decide +kernel) (Or.inr ⟨by decide, by decide +kernel⟩)
def t7_12 : Tree := (.leaf [[389],[581],[801],[960],[1061],[1220],[1440],[1632],[216,408],[306,402],[394],[554,586],[594,600],[792],[1080,1074,1066],[1098],[1170]])
theorem path7_12 : Strong [1798, 1673, 1361, 692, 364, 227, 31] := by
  exact extend _ lv8 wnode7_12 t7_12 stage8 (by decide +kernel) (Or.inr ⟨by decide, by decide +kernel⟩)
def t7_13 : Tree := (.leaf [[960],[1061],[1080],[216,600],[773,389],[792,408],[1098,1094],[1170,402],[394,390],[594,586,582],[1220,1412,1158],[581,1604]])
theorem path7_13 : Strong [1826, 1673, 1361, 692, 364, 227, 31] := by
  exact extend _ lv8 wnode7_13 t7_13 stage8 (by decide +kernel) (Or.inr ⟨by decide, by decide +kernel⟩)
def t7_14 : Tree := (.leaf [[338],[390,394],[582,581],[960,833],[553,1065],[1061,1093,1541],[1192,1162,1164],[650,649,904],[773,777],[1220,1158,1094]])
theorem path7_14 : Strong [1826, 1624, 1425, 692, 364, 227, 31] := by
  exact extend _ lv8 wnode7_14 t7_14 stage8 (by decide +kernel) (Or.inr ⟨by decide, by decide +kernel⟩)
theorem stage7 : ∀ s ∈ lv7, Strong s := by
  intro s h
  simp only [lv7,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact path7_0
  · exact path7_1
  · exact path7_2
  · exact path7_3
  · exact path7_4
  · exact path7_5
  · exact path7_6
  · exact path7_7
  · exact path7_8
  · exact path7_9
  · exact path7_10
  · exact path7_11
  · exact path7_12
  · exact path7_13
  · exact path7_14
def t6_0 : Tree := (.leaf [])
theorem path6_0 : Strong [906, 849, 692, 364, 227, 31] := by
  exact extend _ lv7 wnode6_0 t6_0 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_1 : Tree := (.leaf [])
theorem path6_1 : Strong [1240, 849, 692, 364, 227, 31] := by
  exact extend _ lv7 wnode6_1 t6_1 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_2 : Tree := (.leaf [])
theorem path6_2 : Strong [1414, 849, 692, 364, 227, 31] := by
  exact extend _ lv7 wnode6_2 t6_2 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_3 : Tree := (.leaf [])
theorem path6_3 : Strong [1418, 849, 692, 364, 227, 31] := by
  exact extend _ lv7 wnode6_3 t6_3 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_4 : Tree := (.leaf [])
theorem path6_4 : Strong [1795, 1240, 692, 364, 227, 31] := by
  exact extend _ lv7 wnode6_4 t6_4 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_5 : Tree := (.leaf [])
theorem path6_5 : Strong [1797, 1240, 692, 364, 227, 31] := by
  exact extend _ lv7 wnode6_5 t6_5 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_6 : Tree := (.leaf [])
theorem path6_6 : Strong [1578, 1329, 692, 364, 227, 31] := by
  exact extend _ lv7 wnode6_6 t6_6 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_7 : Tree := (.leaf [])
theorem path6_7 : Strong [1605, 1329, 692, 364, 227, 31] := by
  exact extend _ lv7 wnode6_7 t6_7 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_8 : Tree := (.leaf [])
theorem path6_8 : Strong [1606, 1329, 692, 364, 227, 31] := by
  exact extend _ lv7 wnode6_8 t6_8 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_9 : Tree := (.leaf [])
theorem path6_9 : Strong [1610, 1329, 692, 364, 227, 31] := by
  exact extend _ lv7 wnode6_9 t6_9 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_10 : Tree := (.leaf [])
theorem path6_10 : Strong [1618, 1329, 692, 364, 227, 31] := by
  exact extend _ lv7 wnode6_10 t6_10 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_11 : Tree := (.leaf [])
theorem path6_11 : Strong [1674, 1329, 692, 364, 227, 31] := by
  exact extend _ lv7 wnode6_11 t6_11 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_12 : Tree := (.leaf [])
theorem path6_12 : Strong [1736, 1329, 692, 364, 227, 31] := by
  exact extend _ lv7 wnode6_12 t6_12 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_13 : Tree := (.leaf [])
theorem path6_13 : Strong [1922, 1329, 692, 364, 227, 31] := by
  exact extend _ lv7 wnode6_13 t6_13 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_14 : Tree := (.leaf [])
theorem path6_14 : Strong [1984, 1329, 692, 364, 227, 31] := by
  exact extend _ lv7 wnode6_14 t6_14 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_15 : Tree := (.leaf [])
theorem path6_15 : Strong [1673, 1361, 692, 364, 227, 31] := by
  exact extend _ lv7 wnode6_15 t6_15 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_16 : Tree := (.leaf [])
theorem path6_16 : Strong [1674, 1361, 692, 364, 227, 31] := by
  exact extend _ lv7 wnode6_16 t6_16 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_17 : Tree := (.leaf [])
theorem path6_17 : Strong [1736, 1361, 692, 364, 227, 31] := by
  exact extend _ lv7 wnode6_17 t6_17 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_18 : Tree := (.leaf [])
theorem path6_18 : Strong [1922, 1361, 692, 364, 227, 31] := by
  exact extend _ lv7 wnode6_18 t6_18 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_19 : Tree := (.leaf [])
theorem path6_19 : Strong [1609, 1425, 692, 364, 227, 31] := by
  exact extend _ lv7 wnode6_19 t6_19 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_20 : Tree := (.leaf [])
theorem path6_20 : Strong [1610, 1425, 692, 364, 227, 31] := by
  exact extend _ lv7 wnode6_20 t6_20 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_21 : Tree := (.leaf [])
theorem path6_21 : Strong [1624, 1425, 692, 364, 227, 31] := by
  exact extend _ lv7 wnode6_21 t6_21 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_22 : Tree := (.leaf [])
theorem path6_22 : Strong [1798, 1425, 692, 364, 227, 31] := by
  exact extend _ lv7 wnode6_22 t6_22 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_23 : Tree := (.leaf [])
theorem path6_23 : Strong [1802, 1425, 692, 364, 227, 31] := by
  exact extend _ lv7 wnode6_23 t6_23 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_24 : Tree := (.leaf [])
theorem path6_24 : Strong [1795, 1432, 692, 364, 227, 31] := by
  exact extend _ lv7 wnode6_24 t6_24 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_25 : Tree := (.leaf [])
theorem path6_25 : Strong [1857, 1432, 692, 364, 227, 31] := by
  exact extend _ lv7 wnode6_25 t6_25 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_26 : Tree := (.leaf [])
theorem path6_26 : Strong [1736, 1588, 913, 364, 227, 31] := by
  exact extend _ lv7 wnode6_26 t6_26 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_27 : Tree := (.leaf [])
theorem path6_27 : Strong [1858, 1588, 913, 364, 227, 31] := by
  exact extend _ lv7 wnode6_27 t6_27 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_28 : Tree := (.leaf [])
theorem path6_28 : Strong [1676, 1648, 913, 364, 227, 31] := by
  exact extend _ lv7 wnode6_28 t6_28 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_29 : Tree := (.leaf [])
theorem path6_29 : Strong [1798, 1648, 913, 364, 227, 31] := by
  exact extend _ lv7 wnode6_29 t6_29 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_30 : Tree := (.leaf [])
theorem path6_30 : Strong [1795, 1676, 1648, 364, 227, 31] := by
  exact extend _ lv7 wnode6_30 t6_30 stage7 (by decide +kernel) (Or.inl (by decide))
def t6_31 : Tree := (.leaf [])
theorem path6_31 : Strong [1676, 1648, 1354, 805, 227, 31] := by
  exact extend _ lv7 wnode6_31 t6_31 stage7 (by decide +kernel) (Or.inl (by decide))
theorem stage6 : ∀ s ∈ lv6, Strong s := by
  intro s h
  simp only [lv6,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact path6_0
  · exact path6_1
  · exact path6_2
  · exact path6_3
  · exact path6_4
  · exact path6_5
  · exact path6_6
  · exact path6_7
  · exact path6_8
  · exact path6_9
  · exact path6_10
  · exact path6_11
  · exact path6_12
  · exact path6_13
  · exact path6_14
  · exact path6_15
  · exact path6_16
  · exact path6_17
  · exact path6_18
  · exact path6_19
  · exact path6_20
  · exact path6_21
  · exact path6_22
  · exact path6_23
  · exact path6_24
  · exact path6_25
  · exact path6_26
  · exact path6_27
  · exact path6_28
  · exact path6_29
  · exact path6_30
  · exact path6_31
def t5_0 : Tree := (.leaf [])
theorem path5_0 : Strong [849, 692, 364, 227, 31] := by
  exact extend _ lv6 wnode5_0 t5_0 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_1 : Tree := (.leaf [])
theorem path5_1 : Strong [1240, 692, 364, 227, 31] := by
  exact extend _ lv6 wnode5_1 t5_1 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_2 : Tree := (.leaf [])
theorem path5_2 : Strong [1329, 692, 364, 227, 31] := by
  exact extend _ lv6 wnode5_2 t5_2 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_3 : Tree := (.leaf [])
theorem path5_3 : Strong [1361, 692, 364, 227, 31] := by
  exact extend _ lv6 wnode5_3 t5_3 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_4 : Tree := (.leaf [])
theorem path5_4 : Strong [1425, 692, 364, 227, 31] := by
  exact extend _ lv6 wnode5_4 t5_4 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_5 : Tree := (.leaf [])
theorem path5_5 : Strong [1432, 692, 364, 227, 31] := by
  exact extend _ lv6 wnode5_5 t5_5 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_6 : Tree := (.leaf [])
theorem path5_6 : Strong [1795, 692, 364, 227, 31] := by
  exact extend _ lv6 wnode5_6 t5_6 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_7 : Tree := (.leaf [])
theorem path5_7 : Strong [1797, 692, 364, 227, 31] := by
  exact extend _ lv6 wnode5_7 t5_7 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_8 : Tree := (.leaf [])
theorem path5_8 : Strong [1801, 692, 364, 227, 31] := by
  exact extend _ lv6 wnode5_8 t5_8 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_9 : Tree := (.leaf [])
theorem path5_9 : Strong [1816, 692, 364, 227, 31] := by
  exact extend _ lv6 wnode5_9 t5_9 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_10 : Tree := (.leaf [])
theorem path5_10 : Strong [1872, 692, 364, 227, 31] := by
  exact extend _ lv6 wnode5_10 t5_10 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_11 : Tree := (.leaf [])
theorem path5_11 : Strong [1573, 913, 364, 227, 31] := by
  exact extend _ lv6 wnode5_11 t5_11 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_12 : Tree := (.leaf [])
theorem path5_12 : Strong [1574, 913, 364, 227, 31] := by
  exact extend _ lv6 wnode5_12 t5_12 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_13 : Tree := (.leaf [])
theorem path5_13 : Strong [1586, 913, 364, 227, 31] := by
  exact extend _ lv6 wnode5_13 t5_13 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_14 : Tree := (.leaf [])
theorem path5_14 : Strong [1588, 913, 364, 227, 31] := by
  exact extend _ lv6 wnode5_14 t5_14 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_15 : Tree := (.leaf [])
theorem path5_15 : Strong [1648, 913, 364, 227, 31] := by
  exact extend _ lv6 wnode5_15 t5_15 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_16 : Tree := (.leaf [])
theorem path5_16 : Strong [1798, 913, 364, 227, 31] := by
  exact extend _ lv6 wnode5_16 t5_16 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_17 : Tree := (.leaf [])
theorem path5_17 : Strong [1936, 1573, 364, 227, 31] := by
  exact extend _ lv6 wnode5_17 t5_17 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_18 : Tree := (.leaf [])
theorem path5_18 : Strong [1858, 1585, 364, 227, 31] := by
  exact extend _ lv6 wnode5_18 t5_18 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_19 : Tree := (.leaf [])
theorem path5_19 : Strong [1922, 1585, 364, 227, 31] := by
  exact extend _ lv6 wnode5_19 t5_19 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_20 : Tree := (.leaf [])
theorem path5_20 : Strong [1924, 1585, 364, 227, 31] := by
  exact extend _ lv6 wnode5_20 t5_20 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_21 : Tree := (.leaf [])
theorem path5_21 : Strong [1984, 1585, 364, 227, 31] := by
  exact extend _ lv6 wnode5_21 t5_21 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_22 : Tree := (.leaf [])
theorem path5_22 : Strong [1676, 1648, 364, 227, 31] := by
  exact extend _ lv6 wnode5_22 t5_22 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_23 : Tree := (.leaf [])
theorem path5_23 : Strong [1921, 1648, 364, 227, 31] := by
  exact extend _ lv6 wnode5_23 t5_23 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_24 : Tree := (.leaf [])
theorem path5_24 : Strong [1681, 1353, 805, 227, 31] := by
  exact extend _ lv6 wnode5_24 t5_24 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_25 : Tree := (.leaf [])
theorem path5_25 : Strong [1682, 1353, 805, 227, 31] := by
  exact extend _ lv6 wnode5_25 t5_25 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_26 : Tree := (.leaf [])
theorem path5_26 : Strong [1648, 1354, 805, 227, 31] := by
  exact extend _ lv6 wnode5_26 t5_26 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_27 : Tree := (.leaf [])
theorem path5_27 : Strong [1684, 1354, 805, 227, 31] := by
  exact extend _ lv6 wnode5_27 t5_27 stage6 (by decide +kernel) (Or.inl (by decide))
def t5_28 : Tree := (.leaf [])
theorem path5_28 : Strong [1936, 1354, 805, 227, 31] := by
  exact extend _ lv6 wnode5_28 t5_28 stage6 (by decide +kernel) (Or.inl (by decide))
theorem stage5 : ∀ s ∈ lv5, Strong s := by
  intro s h
  simp only [lv5,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact path5_0
  · exact path5_1
  · exact path5_2
  · exact path5_3
  · exact path5_4
  · exact path5_5
  · exact path5_6
  · exact path5_7
  · exact path5_8
  · exact path5_9
  · exact path5_10
  · exact path5_11
  · exact path5_12
  · exact path5_13
  · exact path5_14
  · exact path5_15
  · exact path5_16
  · exact path5_17
  · exact path5_18
  · exact path5_19
  · exact path5_20
  · exact path5_21
  · exact path5_22
  · exact path5_23
  · exact path5_24
  · exact path5_25
  · exact path5_26
  · exact path5_27
  · exact path5_28
def t4_0 : Tree := (.leaf [])
theorem path4_0 : Strong [692, 364, 227, 31] := by
  exact extend _ lv5 wnode4_0 t4_0 stage5 (by decide +kernel) (Or.inl (by decide))
def t4_1 : Tree := (.leaf [])
theorem path4_1 : Strong [913, 364, 227, 31] := by
  exact extend _ lv5 wnode4_1 t4_1 stage5 (by decide +kernel) (Or.inl (by decide))
def t4_2 : Tree := (.leaf [])
theorem path4_2 : Strong [1573, 364, 227, 31] := by
  exact extend _ lv5 wnode4_2 t4_2 stage5 (by decide +kernel) (Or.inl (by decide))
def t4_3 : Tree := (.leaf [])
theorem path4_3 : Strong [1585, 364, 227, 31] := by
  exact extend _ lv5 wnode4_3 t4_3 stage5 (by decide +kernel) (Or.inl (by decide))
def t4_4 : Tree := (.leaf [])
theorem path4_4 : Strong [1648, 364, 227, 31] := by
  exact extend _ lv5 wnode4_4 t4_4 stage5 (by decide +kernel) (Or.inl (by decide))
def t4_5 : Tree := (.leaf [])
theorem path4_5 : Strong [1681, 364, 227, 31] := by
  exact extend _ lv5 wnode4_5 t4_5 stage5 (by decide +kernel) (Or.inl (by decide))
def t4_6 : Tree := (.leaf [])
theorem path4_6 : Strong [1684, 364, 227, 31] := by
  exact extend _ lv5 wnode4_6 t4_6 stage5 (by decide +kernel) (Or.inl (by decide))
def t4_7 : Tree := (.leaf [])
theorem path4_7 : Strong [1936, 364, 227, 31] := by
  exact extend _ lv5 wnode4_7 t4_7 stage5 (by decide +kernel) (Or.inl (by decide))
def t4_8 : Tree := (.leaf [])
theorem path4_8 : Strong [1353, 805, 227, 31] := by
  exact extend _ lv5 wnode4_8 t4_8 stage5 (by decide +kernel) (Or.inl (by decide))
def t4_9 : Tree := (.leaf [])
theorem path4_9 : Strong [1354, 805, 227, 31] := by
  exact extend _ lv5 wnode4_9 t4_9 stage5 (by decide +kernel) (Or.inl (by decide))
def t4_10 : Tree := (.leaf [])
theorem path4_10 : Strong [1368, 805, 227, 31] := by
  exact extend _ lv5 wnode4_10 t4_10 stage5 (by decide +kernel) (Or.inl (by decide))
def t4_11 : Tree := (.leaf [])
theorem path4_11 : Strong [976, 812, 227, 31] := by
  exact extend _ lv5 wnode4_11 t4_11 stage5 (by decide +kernel) (Or.inl (by decide))
def t4_12 : Tree := (.leaf [])
theorem path4_12 : Strong [1392, 812, 227, 31] := by
  exact extend _ lv5 wnode4_12 t4_12 stage5 (by decide +kernel) (Or.inl (by decide))
def t4_13 : Tree := (.leaf [])
theorem path4_13 : Strong [1488, 812, 227, 31] := by
  exact extend _ lv5 wnode4_13 t4_13 stage5 (by decide +kernel) (Or.inl (by decide))
def t4_14 : Tree := (.leaf [])
theorem path4_14 : Strong [1984, 812, 227, 31] := by
  exact extend _ lv5 wnode4_14 t4_14 stage5 (by decide +kernel) (Or.inl (by decide))
theorem stage4 : ∀ s ∈ lv4, Strong s := by
  intro s h
  simp only [lv4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact path4_0
  · exact path4_1
  · exact path4_2
  · exact path4_3
  · exact path4_4
  · exact path4_5
  · exact path4_6
  · exact path4_7
  · exact path4_8
  · exact path4_9
  · exact path4_10
  · exact path4_11
  · exact path4_12
  · exact path4_13
  · exact path4_14
def t3_0 : Tree := (.leaf [])
theorem path3_0 : Strong [364, 227, 31] := by
  exact extend _ lv4 wnode3_0 t3_0 stage4 (by decide +kernel) (Or.inl (by decide))
def t3_1 : Tree := (.leaf [])
theorem path3_1 : Strong [805, 227, 31] := by
  exact extend _ lv4 wnode3_1 t3_1 stage4 (by decide +kernel) (Or.inl (by decide))
def t3_2 : Tree := (.leaf [])
theorem path3_2 : Strong [812, 227, 31] := by
  exact extend _ lv4 wnode3_2 t3_2 stage4 (by decide +kernel) (Or.inl (by decide))
def t3_3 : Tree := (.leaf [])
theorem path3_3 : Strong [1795, 227, 31] := by
  exact extend _ lv4 wnode3_3 t3_3 stage4 (by decide +kernel) (Or.inl (by decide))
def t3_4 : Tree := (.leaf [])
theorem path3_4 : Strong [1797, 227, 31] := by
  exact extend _ lv4 wnode3_4 t3_4 stage4 (by decide +kernel) (Or.inl (by decide))
def t3_5 : Tree := (.leaf [])
theorem path3_5 : Strong [1804, 227, 31] := by
  exact extend _ lv4 wnode3_5 t3_5 stage4 (by decide +kernel) (Or.inl (by decide))
def t3_6 : Tree := (.leaf [])
theorem path3_6 : Strong [1828, 227, 31] := by
  exact extend _ lv4 wnode3_6 t3_6 stage4 (by decide +kernel) (Or.inl (by decide))
theorem stage3 : ∀ s ∈ lv3, Strong s := by
  intro s h
  simp only [lv3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact path3_0
  · exact path3_1
  · exact path3_2
  · exact path3_3
  · exact path3_4
  · exact path3_5
  · exact path3_6
def t2_0 : Tree := (.leaf [])
theorem path2_0 : Strong [227, 31] := by
  exact extend _ lv3 wnode2_0 t2_0 stage3 (by decide +kernel) (Or.inl (by decide))
def t2_1 : Tree := (.leaf [])
theorem path2_1 : Strong [481, 31] := by
  exact extend _ lv3 wnode2_1 t2_1 stage3 (by decide +kernel) (Or.inl (by decide))
def t2_2 : Tree := (.leaf [])
theorem path2_2 : Strong [992, 31] := by
  exact extend _ lv3 wnode2_2 t2_2 stage3 (by decide +kernel) (Or.inl (by decide))
theorem stage2 : ∀ s ∈ lv2, Strong s := by
  intro s h
  simp only [lv2,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact path2_0
  · exact path2_1
  · exact path2_2
def t1_0 : Tree := (.leaf [])
theorem path1_0 : Strong [31] := by
  exact extend _ lv2 wnode1_0 t1_0 stage2 (by decide +kernel) (Or.inl (by decide))
theorem stage1 : ∀ s ∈ lv1, Strong s := by
  intro s h
  simp only [lv1,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact path1_0
def t0_0 : Tree := (.leaf [])
theorem path0_0 : Strong [] := by
  exact extend _ lv1 wnode0_0 t0_0 stage1 (by decide +kernel) (Or.inl (by decide))

end LeapsInBounds.Proofs.ZarankiewiczProjection.Z.Tighter
