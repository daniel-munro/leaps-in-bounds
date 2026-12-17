import LeapsInBounds.Proofs.A21L45.Witness
namespace A21L45.Energy.C30
open Finset
set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

def vs : List Cell := [⟨0,0,2,0,5⟩,⟨0,0,2,1,3⟩,⟨0,1,0,1,2⟩,⟨0,1,0,1,3⟩,⟨0,1,1,0,3⟩,⟨0,1,1,0,4⟩,⟨0,1,1,1,2⟩,⟨1,0,0,0,2⟩,⟨1,0,1,0,0⟩,⟨1,0,1,0,1⟩]
def ms : List ℤ := [1,5,1,3,1,3,2,2,2,1]
theorem distinct : vs.Nodup := by decide +kernel

theorem mult {c : Cells} (h : Hist3 c 0) : vs.map (freq c) = ms := by
  unfold Hist3 at h
  simp only [vs,ms,List.map_cons,List.map_nil,List.cons.injEq, and_true]
  omega
def kQ0 : List ℤ := [0,0,1,1,0,2,1,0,0,0]
def kQ1 : List ℤ := [0,0,0,2,1,1,1,0,0,0]
def aQ0 : List ℤ := [0,4,0,0,0,2,0,0,1,0]
def aQ1 : List ℤ := [1,3,0,0,0,1,1,0,1,0]
def aQ2 : List ℤ := [0,4,0,0,1,1,0,0,0,1]
def aQ3 : List ℤ := [1,3,0,0,1,0,1,0,0,1]
def bQ0 : List ℤ := [1,3,0,2,1,2,1,1,0,0]
def bQ1 : List ℤ := [1,3,1,1,0,3,1,1,0,0]
def bQ2 : List ℤ := [1,3,0,3,1,2,0,0,0,1]
def bQ3 : List ℤ := [1,3,1,2,0,3,0,0,0,1]

/-- Signed integer-energy obstruction, with row profiles in cell order. -/
theorem cut0 {c : Cells} {i k b0 b1 : Word} (hm : vs.map (freq c) = ms)
    (hi_k : dist i k = 16)
    (hi_b0 : dist i b0 = 10)
    (hi_b1 : dist i b1 = 10)
    (hk_b0 : dist k b0 = 10)
    (hk_b1 : dist k b1 = 10)
    (hb0_b1 : dist b0 b1 = 10)
    (pk : profileOf c vs i k = kQ0)
    (pb0 : profileOf c vs i b0 = bQ1)
    (pb1 : profileOf c vs i b1 = bQ3)
    : False := by
  apply contradictionOfScore i [(1,k),(1,b0),(1,b1)] [2,1,3,1,0,2,1,0,0,1] distinct hm
  simp only [evalParts,evalNil,energy,mixed,hi_k,hi_b0,hi_b1,hk_b0,hk_b1,hb0_b1,pk,pb0,pb1]
  decide +kernel

/-- Signed integer-energy obstruction, with row profiles in cell order. -/
theorem cut1 {c : Cells} {i k a2 b0 b1 : Word} (hm : vs.map (freq c) = ms)
    (hi_k : dist i k = 16)
    (hi_a2 : dist i a2 = 14)
    (hi_b0 : dist i b0 = 10)
    (hi_b1 : dist i b1 = 10)
    (hk_a2 : dist k a2 = 10)
    (hk_b0 : dist k b0 = 10)
    (hk_b1 : dist k b1 = 10)
    (ha2_b0 : dist a2 b0 = 10)
    (ha2_b1 : dist a2 b1 = 10)
    (hb0_b1 : dist b0 b1 = 10)
    (pk : profileOf c vs i k = kQ0)
    (pa2 : profileOf c vs i a2 = aQ3)
    (pb0 : profileOf c vs i b0 = bQ0)
    (pb1 : profileOf c vs i b1 = bQ2)
    : False := by
  apply contradictionOfScore i [(1,k),(-1,a2),(-1,b0),(-1,b1)] [-3,-2,1,-2,-3,-1,-1,-1,0,-2] distinct hm
  simp only [evalParts,evalNil,energy,mixed,hi_k,hi_a2,hi_b0,hi_b1,hk_a2,hk_b0,hk_b1,ha2_b0,ha2_b1,hb0_b1,pk,pa2,pb0,pb1]
  decide +kernel

/-- Signed integer-energy obstruction, with row profiles in cell order. -/
theorem cut2 {c : Cells} {i k a2 b0 : Word} (hm : vs.map (freq c) = ms)
    (hi_k : dist i k = 16)
    (hi_a2 : dist i a2 = 14)
    (hi_b0 : dist i b0 = 10)
    (hk_a2 : dist k a2 = 10)
    (hk_b0 : dist k b0 = 10)
    (ha2_b0 : dist a2 b0 = 10)
    (pk : profileOf c vs i k = kQ0)
    (pa2 : profileOf c vs i a2 = aQ2)
    (pb0 : profileOf c vs i b0 = bQ2)
    : False := by
  apply contradictionOfScore i [(1,k),(-1,a2),(-1,b0)] [-1,-2,1,-1,-2,-1,0,0,0,-2] distinct hm
  simp only [evalParts,evalNil,energy,mixed,hi_k,hi_a2,hi_b0,hk_a2,hk_b0,ha2_b0,pk,pa2,pb0]
  decide +kernel

/-- Signed integer-energy obstruction, with row profiles in cell order. -/
theorem cut3 {c : Cells} {i k b0 b1 : Word} (hm : vs.map (freq c) = ms)
    (hi_k : dist i k = 16)
    (hi_b0 : dist i b0 = 10)
    (hi_b1 : dist i b1 = 10)
    (hk_b0 : dist k b0 = 10)
    (hk_b1 : dist k b1 = 10)
    (hb0_b1 : dist b0 b1 = 10)
    (pk : profileOf c vs i k = kQ0)
    (pb0 : profileOf c vs i b0 = bQ1)
    (pb1 : profileOf c vs i b1 = bQ3)
    : False := by
  apply contradictionOfScore i [(1,k),(1,b0),(1,b1)] [2,1,3,1,0,2,1,0,0,1] distinct hm
  simp only [evalParts,evalNil,energy,mixed,hi_k,hi_b0,hi_b1,hk_b0,hk_b1,hb0_b1,pk,pb0,pb1]
  decide +kernel
end A21L45.Energy.C30
