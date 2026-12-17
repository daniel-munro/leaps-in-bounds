import LeapsInBounds.Proofs.A21L45.Witness
namespace A21L45.Energy.C20
open Finset
set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

def vs : List Cell := [⟨0,0,1,1,4⟩,⟨0,0,2,0,5⟩,⟨0,0,2,1,3⟩,⟨0,1,0,0,5⟩,⟨0,1,0,1,3⟩,⟨0,1,1,0,4⟩,⟨0,1,1,0,5⟩,⟨0,1,1,1,2⟩,⟨0,1,1,1,3⟩,⟨1,0,0,0,1⟩,⟨1,0,0,0,2⟩,⟨1,0,1,0,1⟩]
def ms : List ℤ := [4,1,1,2,4,1,1,1,1,2,1,2]
theorem distinct : vs.Nodup := by decide +kernel

theorem mult {c : Cells} (h : Hist2 c 0) : vs.map (freq c) = ms := by
  unfold Hist2 at h
  simp only [vs,ms,List.map_cons,List.map_nil,List.cons.injEq, and_true]
  omega
def kQ0 : List ℤ := [0,0,0,0,3,1,1,0,0,0,0,0]
def kQ1 : List ℤ := [0,0,0,1,2,1,0,0,1,0,0,0]
def kQ2 : List ℤ := [0,0,0,1,2,0,1,1,0,0,0,0]
def kQ3 : List ℤ := [0,0,0,2,1,0,0,1,1,0,0,0]
def aQ0 : List ℤ := [2,1,1,0,0,1,0,0,1,0,0,1]
def aQ1 : List ℤ := [2,1,1,0,0,0,1,1,0,0,0,1]
def bQ0 : List ℤ := [4,0,0,2,1,1,1,1,0,0,0,1]
def bQ1 : List ℤ := [3,1,0,2,2,0,1,1,0,0,0,1]
def bQ2 : List ℤ := [3,1,0,1,2,1,1,1,0,0,1,0]
def bQ3 : List ℤ := [3,1,0,1,3,1,1,0,0,0,0,1]
def bQ4 : List ℤ := [3,0,1,2,1,1,1,1,0,0,1,0]
def bQ5 : List ℤ := [3,0,1,2,2,1,1,0,0,0,0,1]
def bQ6 : List ℤ := [2,1,1,2,2,0,1,1,0,0,1,0]
def bQ7 : List ℤ := [2,1,1,2,3,0,1,0,0,0,0,1]
def bQ8 : List ℤ := [2,1,1,1,3,1,1,0,0,0,1,0]
def bQ9 : List ℤ := [3,1,0,2,1,1,0,1,1,0,1,0]
def bQ10 : List ℤ := [3,1,0,2,2,1,0,0,1,0,0,1]
def bQ11 : List ℤ := [2,1,1,2,2,1,0,0,1,0,1,0]
def bQ12 : List ℤ := [4,0,0,2,0,1,1,1,1,1,0,0]
def bQ13 : List ℤ := [3,1,0,2,1,0,1,1,1,1,0,0]
def bQ14 : List ℤ := [3,1,0,1,2,1,1,0,1,1,0,0]
def bQ15 : List ℤ := [3,0,1,2,1,1,1,0,1,1,0,0]
def bQ16 : List ℤ := [2,1,1,2,2,0,1,0,1,1,0,0]

/-- Signed integer-energy obstruction, with row profiles in cell order. -/
theorem cut0 {c : Cells} {i k b0 : Word} (hm : vs.map (freq c) = ms)
    (hi_k : dist i k = 16)
    (hi_b0 : dist i b0 = 10)
    (hk_b0 : dist k b0 = 10)
    (pk : profileOf c vs i k = kQ0)
    (pb0 : profileOf c vs i b0 = bQ8)
    : False := by
  apply contradictionOfScore i [(1,k),(1,b0)] [0,1,1,0,1,2,2,0,0,0,1,0] distinct hm
  simp only [evalParts,evalNil,energy,mixed,hi_k,hi_b0,hk_b0,pk,pb0]
  decide +kernel

/-- Signed integer-energy obstruction, with row profiles in cell order. -/
theorem cut1 {c : Cells} {i k b0 : Word} (hm : vs.map (freq c) = ms)
    (hi_k : dist i k = 16)
    (hi_b0 : dist i b0 = 10)
    (hk_b0 : dist k b0 = 10)
    (pk : profileOf c vs i k = kQ0)
    (pb0 : profileOf c vs i b0 = bQ3)
    : False := by
  apply contradictionOfScore i [(1,k),(1,b0)] [0,1,0,0,1,2,2,0,0,0,0,0] distinct hm
  simp only [evalParts,evalNil,energy,mixed,hi_k,hi_b0,hk_b0,pk,pb0]
  decide +kernel

/-- Signed integer-energy obstruction, with row profiles in cell order. -/
theorem cut2 {c : Cells} {i k b0 : Word} (hm : vs.map (freq c) = ms)
    (hi_k : dist i k = 16)
    (hi_b0 : dist i b0 = 10)
    (hk_b0 : dist k b0 = 10)
    (pk : profileOf c vs i k = kQ0)
    (pb0 : profileOf c vs i b0 = bQ9)
    : False := by
  apply contradictionOfScore i [(1,k),(-1,b0)] [-1,-1,0,-1,0,0,1,-1,-1,0,-1,0] distinct hm
  simp only [evalParts,evalNil,energy,mixed,hi_k,hi_b0,hk_b0,pk,pb0]
  decide +kernel

/-- Signed integer-energy obstruction, with row profiles in cell order. -/
theorem cut3 {c : Cells} {i k b0 : Word} (hm : vs.map (freq c) = ms)
    (hi_k : dist i k = 16)
    (hi_b0 : dist i b0 = 10)
    (hk_b0 : dist k b0 = 10)
    (pk : profileOf c vs i k = kQ0)
    (pb0 : profileOf c vs i b0 = bQ13)
    : False := by
  apply contradictionOfScore i [(1,k),(-1,b0)] [-1,-1,0,-1,0,1,0,-1,-1,-1,0,0] distinct hm
  simp only [evalParts,evalNil,energy,mixed,hi_k,hi_b0,hk_b0,pk,pb0]
  decide +kernel

/-- Signed integer-energy obstruction, with row profiles in cell order. -/
theorem cut4 {c : Cells} {i k b0 : Word} (hm : vs.map (freq c) = ms)
    (hi_k : dist i k = 16)
    (hi_b0 : dist i b0 = 10)
    (hk_b0 : dist k b0 = 10)
    (pk : profileOf c vs i k = kQ0)
    (pb0 : profileOf c vs i b0 = bQ12)
    : False := by
  apply contradictionOfScore i [(1,k),(-1,b0)] [-1,0,0,-1,0,0,0,-1,-1,-1,0,0] distinct hm
  simp only [evalParts,evalNil,energy,mixed,hi_k,hi_b0,hk_b0,pk,pb0]
  decide +kernel

/-- Signed integer-energy obstruction, with row profiles in cell order. -/
theorem cut5 {c : Cells} {i k a0 b0 b1 : Word} (hm : vs.map (freq c) = ms)
    (hi_k : dist i k = 16)
    (hi_a0 : dist i a0 = 14)
    (hi_b0 : dist i b0 = 10)
    (hi_b1 : dist i b1 = 10)
    (hk_a0 : dist k a0 = 10)
    (hk_b0 : dist k b0 = 10)
    (hk_b1 : dist k b1 = 10)
    (ha0_b0 : dist a0 b0 = 10)
    (ha0_b1 : dist a0 b1 = 10)
    (hb0_b1 : dist b0 b1 = 10)
    (pk : profileOf c vs i k = kQ0)
    (pa0 : profileOf c vs i a0 = aQ0)
    (pb0 : profileOf c vs i b0 = bQ6)
    (pb1 : profileOf c vs i b1 = bQ14)
    : False := by
  apply contradictionOfScore i [(1,k),(1,a0),(-1,b0),(1,b1)] [0,1,0,-1,0,3,1,-1,2,0,-1,0] distinct hm
  simp only [evalParts,evalNil,energy,mixed,hi_k,hi_a0,hi_b0,hi_b1,hk_a0,hk_b0,hk_b1,ha0_b0,ha0_b1,hb0_b1,pk,pa0,pb0,pb1]
  decide +kernel

/-- Signed integer-energy obstruction, with row profiles in cell order. -/
theorem cut6 {c : Cells} {i k a0 b0 b1 : Word} (hm : vs.map (freq c) = ms)
    (hi_k : dist i k = 16)
    (hi_a0 : dist i a0 = 14)
    (hi_b0 : dist i b0 = 10)
    (hi_b1 : dist i b1 = 10)
    (hk_a0 : dist k a0 = 10)
    (hk_b0 : dist k b0 = 10)
    (hk_b1 : dist k b1 = 10)
    (ha0_b0 : dist a0 b0 = 10)
    (ha0_b1 : dist a0 b1 = 10)
    (hb0_b1 : dist b0 b1 = 10)
    (pk : profileOf c vs i k = kQ0)
    (pa0 : profileOf c vs i a0 = aQ0)
    (pb0 : profileOf c vs i b0 = bQ11)
    (pb1 : profileOf c vs i b1 = bQ16)
    : False := by
  apply contradictionOfScore i [(1,k),(-1,a0),(-1,b0),(-1,b1)] [-2,-3,-3,-2,-1,-1,0,0,-3,-1,-1,-1] distinct hm
  simp only [evalParts,evalNil,energy,mixed,hi_k,hi_a0,hi_b0,hi_b1,hk_a0,hk_b0,hk_b1,ha0_b0,ha0_b1,hb0_b1,pk,pa0,pb0,pb1]
  decide +kernel

/-- Signed integer-energy obstruction, with row profiles in cell order. -/
theorem cut7 {c : Cells} {i a0 b0 b1 : Word} (hm : vs.map (freq c) = ms)
    (hi_a0 : dist i a0 = 14)
    (hi_b0 : dist i b0 = 10)
    (hi_b1 : dist i b1 = 10)
    (ha0_b0 : dist a0 b0 = 10)
    (ha0_b1 : dist a0 b1 = 10)
    (hb0_b1 : dist b0 b1 = 10)
    (pa0 : profileOf c vs i a0 = aQ0)
    (pb0 : profileOf c vs i b0 = bQ1)
    (pb1 : profileOf c vs i b1 = bQ7)
    : False := by
  apply contradictionOfScore i [(1,a0),(-1,b0),(-1,b1)] [-1,-1,0,-2,-2,1,-2,-1,1,0,0,-1] distinct hm
  simp only [evalParts,evalNil,energy,mixed,hi_a0,hi_b0,hi_b1,ha0_b0,ha0_b1,hb0_b1,pa0,pb0,pb1]
  decide +kernel

/-- Signed integer-energy obstruction, with row profiles in cell order. -/
theorem cut8 {c : Cells} {i b0 b1 : Word} (hm : vs.map (freq c) = ms)
    (hi_b0 : dist i b0 = 10)
    (hi_b1 : dist i b1 = 10)
    (hb0_b1 : dist b0 b1 = 10)
    (pb0 : profileOf c vs i b0 = bQ2)
    (pb1 : profileOf c vs i b1 = bQ2)
    : False := by
  apply contradictionOfScore i [(1,b0),(1,b1)] [1,2,0,1,1,2,2,2,0,0,2,0] distinct hm
  simp only [evalParts,evalNil,energy,mixed,hi_b0,hi_b1,hb0_b1,pb0,pb1]
  decide +kernel

/-- Signed integer-energy obstruction, with row profiles in cell order. -/
theorem cut9 {c : Cells} {i b0 b1 : Word} (hm : vs.map (freq c) = ms)
    (hi_b0 : dist i b0 = 10)
    (hi_b1 : dist i b1 = 10)
    (hb0_b1 : dist b0 b1 = 10)
    (pb0 : profileOf c vs i b0 = bQ2)
    (pb1 : profileOf c vs i b1 = bQ4)
    : False := by
  apply contradictionOfScore i [(1,b0),(1,b1)] [1,1,1,1,0,2,2,2,0,0,2,0] distinct hm
  simp only [evalParts,evalNil,energy,mixed,hi_b0,hi_b1,hb0_b1,pb0,pb1]
  decide +kernel

/-- Signed integer-energy obstruction, with row profiles in cell order. -/
theorem cut10 {c : Cells} {i k a0 b0 : Word} (hm : vs.map (freq c) = ms)
    (hi_k : dist i k = 16)
    (hi_a0 : dist i a0 = 14)
    (hi_b0 : dist i b0 = 10)
    (hk_a0 : dist k a0 = 10)
    (hk_b0 : dist k b0 = 10)
    (ha0_b0 : dist a0 b0 = 10)
    (pk : profileOf c vs i k = kQ1)
    (pa0 : profileOf c vs i a0 = aQ0)
    (pb0 : profileOf c vs i b0 = bQ11)
    : False := by
  apply contradictionOfScore i [(1,k),(1,a0),(1,b0)] [1,2,2,1,1,3,0,0,3,0,1,0] distinct hm
  simp only [evalParts,evalNil,energy,mixed,hi_k,hi_a0,hi_b0,hk_a0,hk_b0,ha0_b0,pk,pa0,pb0]
  decide +kernel

/-- Signed integer-energy obstruction, with row profiles in cell order. -/
theorem cut11 {c : Cells} {i k a0 b0 : Word} (hm : vs.map (freq c) = ms)
    (hi_k : dist i k = 16)
    (hi_a0 : dist i a0 = 14)
    (hi_b0 : dist i b0 = 10)
    (hk_a0 : dist k a0 = 10)
    (hk_b0 : dist k b0 = 10)
    (ha0_b0 : dist a0 b0 = 10)
    (pk : profileOf c vs i k = kQ1)
    (pa0 : profileOf c vs i a0 = aQ0)
    (pb0 : profileOf c vs i b0 = bQ10)
    : False := by
  apply contradictionOfScore i [(1,k),(1,a0),(1,b0)] [1,2,1,1,1,3,0,0,3,0,0,1] distinct hm
  simp only [evalParts,evalNil,energy,mixed,hi_k,hi_a0,hi_b0,hk_a0,hk_b0,ha0_b0,pk,pa0,pb0]
  decide +kernel

/-- Signed integer-energy obstruction, with row profiles in cell order. -/
theorem cut12 {c : Cells} {i k a0 b0 : Word} (hm : vs.map (freq c) = ms)
    (hi_k : dist i k = 16)
    (hi_a0 : dist i a0 = 14)
    (hi_b0 : dist i b0 = 10)
    (hk_a0 : dist k a0 = 10)
    (hk_b0 : dist k b0 = 10)
    (ha0_b0 : dist a0 b0 = 10)
    (pk : profileOf c vs i k = kQ1)
    (pa0 : profileOf c vs i a0 = aQ0)
    (pb0 : profileOf c vs i b0 = bQ9)
    : False := by
  apply contradictionOfScore i [(1,k),(1,a0),(1,b0)] [1,2,1,1,0,3,0,1,3,0,1,0] distinct hm
  simp only [evalParts,evalNil,energy,mixed,hi_k,hi_a0,hi_b0,hk_a0,hk_b0,ha0_b0,pk,pa0,pb0]
  decide +kernel
end A21L45.Energy.C20
