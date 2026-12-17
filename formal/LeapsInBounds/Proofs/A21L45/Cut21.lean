import LeapsInBounds.Proofs.A21L45.Witness
namespace A21L45.Energy.C21
open Finset
set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

def vs : List Cell := [⟨0,0,1,0,6⟩,⟨0,0,1,1,4⟩,⟨0,0,2,1,3⟩,⟨0,1,0,0,5⟩,⟨0,1,0,1,3⟩,⟨0,1,1,0,4⟩,⟨0,1,1,0,5⟩,⟨0,1,1,1,3⟩,⟨1,0,0,0,1⟩,⟨1,0,0,0,2⟩,⟨1,0,1,0,1⟩]
def ms : List ℤ := [1,3,2,1,5,2,1,1,2,1,2]
theorem distinct : vs.Nodup := by decide +kernel

theorem mult {c : Cells} (h : Hist2 c 1) : vs.map (freq c) = ms := by
  unfold Hist2 at h
  simp only [vs,ms,List.map_cons,List.map_nil,List.cons.injEq, and_true]
  omega
def kQ0 : List ℤ := [0,0,0,0,3,1,1,0,0,0,0]
def kQ1 : List ℤ := [0,0,0,1,2,1,0,1,0,0,0]
def aQ0 : List ℤ := [0,2,2,0,0,1,1,0,0,0,1]
def aQ1 : List ℤ := [1,1,2,0,0,1,0,1,0,0,1]
def bQ0 : List ℤ := [1,3,0,0,3,2,1,0,0,0,1]
def bQ1 : List ℤ := [1,2,1,0,3,2,1,0,0,1,0]
def bQ2 : List ℤ := [1,2,1,1,3,1,1,0,0,0,1]
def bQ3 : List ℤ := [1,1,2,1,3,1,1,0,0,1,0]
def bQ4 : List ℤ := [1,3,0,0,2,2,1,1,1,0,0]
def bQ5 : List ℤ := [1,3,0,1,2,2,0,1,0,0,1]
def bQ6 : List ℤ := [1,2,1,1,2,2,0,1,0,1,0]
def bQ7 : List ℤ := [1,2,1,1,2,1,1,1,1,0,0]

/-- Signed integer-energy obstruction, with row profiles in cell order. -/
theorem cut0 {c : Cells} {i b0 b1 : Word} (hm : vs.map (freq c) = ms)
    (hi_b0 : dist i b0 = 10)
    (hi_b1 : dist i b1 = 10)
    (hb0_b1 : dist b0 b1 = 10)
    (pb0 : profileOf c vs i b0 = bQ3)
    (pb1 : profileOf c vs i b1 = bQ3)
    : False := by
  apply contradictionOfScore i [(1,b0),(1,b1)] [2,0,2,2,1,1,2,0,0,2,0] distinct hm
  simp only [evalParts,evalNil,energy,mixed,hi_b0,hi_b1,hb0_b1,pb0,pb1]
  decide +kernel

/-- Signed integer-energy obstruction, with row profiles in cell order. -/
theorem cut1 {c : Cells} {i k a0 b0 b1 : Word} (hm : vs.map (freq c) = ms)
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
    (pb0 : profileOf c vs i b0 = bQ0)
    (pb1 : profileOf c vs i b1 = bQ2)
    : False := by
  apply contradictionOfScore i [(1,k),(1,a0),(1,b0),(1,b1)] [2,2,1,1,1,2,4,0,0,0,1] distinct hm
  simp only [evalParts,evalNil,energy,mixed,hi_k,hi_a0,hi_b0,hi_b1,hk_a0,hk_b0,hk_b1,ha0_b0,ha0_b1,hb0_b1,pk,pa0,pb0,pb1]
  decide +kernel

/-- Signed integer-energy obstruction, with row profiles in cell order. -/
theorem cut2 {c : Cells} {i k a0 b0 b1 : Word} (hm : vs.map (freq c) = ms)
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
    (pb0 : profileOf c vs i b0 = bQ1)
    (pb1 : profileOf c vs i b1 = bQ3)
    : False := by
  apply contradictionOfScore i [(1,k),(1,a0),(1,b0),(1,b1)] [2,1,2,1,1,2,4,0,0,2,0] distinct hm
  simp only [evalParts,evalNil,energy,mixed,hi_k,hi_a0,hi_b0,hi_b1,hk_a0,hk_b0,hk_b1,ha0_b0,ha0_b1,hb0_b1,pk,pa0,pb0,pb1]
  decide +kernel

/-- Signed integer-energy obstruction, with row profiles in cell order. -/
theorem cut3 {c : Cells} {i k a0 b0 b1 b2 : Word} (hm : vs.map (freq c) = ms)
    (hi_k : dist i k = 16)
    (hi_a0 : dist i a0 = 14)
    (hi_b0 : dist i b0 = 10)
    (hi_b1 : dist i b1 = 10)
    (hi_b2 : dist i b2 = 10)
    (hk_a0 : dist k a0 = 10)
    (hk_b0 : dist k b0 = 10)
    (hk_b1 : dist k b1 = 10)
    (hk_b2 : dist k b2 = 10)
    (ha0_b0 : dist a0 b0 = 10)
    (ha0_b1 : dist a0 b1 = 10)
    (ha0_b2 : dist a0 b2 = 10)
    (hb0_b1 : dist b0 b1 = 10)
    (hb0_b2 : dist b0 b2 = 10)
    (hb1_b2 : dist b1 b2 = 10)
    (pk : profileOf c vs i k = kQ0)
    (pa0 : profileOf c vs i a0 = aQ0)
    (pb0 : profileOf c vs i b0 = bQ1)
    (pb1 : profileOf c vs i b1 = bQ2)
    (pb2 : profileOf c vs i b2 = bQ2)
    : False := by
  apply contradictionOfScore i [(1,k),(1,a0),(1,b0),(1,b1),(1,b2)] [3,2,2,2,2,3,5,0,0,1,1] distinct hm
  simp only [evalParts,evalNil,energy,mixed,hi_k,hi_a0,hi_b0,hi_b1,hi_b2,hk_a0,hk_b0,hk_b1,hk_b2,ha0_b0,ha0_b1,ha0_b2,hb0_b1,hb0_b2,hb1_b2,pk,pa0,pb0,pb1,pb2]
  decide +kernel

/-- Signed integer-energy obstruction, with row profiles in cell order. -/
theorem cut4 {c : Cells} {i k a0 b0 b1 b2 : Word} (hm : vs.map (freq c) = ms)
    (hi_k : dist i k = 16)
    (hi_a0 : dist i a0 = 14)
    (hi_b0 : dist i b0 = 10)
    (hi_b1 : dist i b1 = 10)
    (hi_b2 : dist i b2 = 10)
    (hk_a0 : dist k a0 = 10)
    (hk_b0 : dist k b0 = 10)
    (hk_b1 : dist k b1 = 10)
    (hk_b2 : dist k b2 = 10)
    (ha0_b0 : dist a0 b0 = 10)
    (ha0_b1 : dist a0 b1 = 10)
    (ha0_b2 : dist a0 b2 = 10)
    (hb0_b1 : dist b0 b1 = 10)
    (hb0_b2 : dist b0 b2 = 10)
    (hb1_b2 : dist b1 b2 = 10)
    (pk : profileOf c vs i k = kQ0)
    (pa0 : profileOf c vs i a0 = aQ0)
    (pb0 : profileOf c vs i b0 = bQ2)
    (pb1 : profileOf c vs i b1 = bQ2)
    (pb2 : profileOf c vs i b2 = bQ3)
    : False := by
  apply contradictionOfScore i [(1,k),(1,a0),(1,b0),(1,b1),(1,b2)] [3,2,3,3,2,2,5,0,0,1,1] distinct hm
  simp only [evalParts,evalNil,energy,mixed,hi_k,hi_a0,hi_b0,hi_b1,hi_b2,hk_a0,hk_b0,hk_b1,hk_b2,ha0_b0,ha0_b1,ha0_b2,hb0_b1,hb0_b2,hb1_b2,pk,pa0,pb0,pb1,pb2]
  decide +kernel
end A21L45.Energy.C21
