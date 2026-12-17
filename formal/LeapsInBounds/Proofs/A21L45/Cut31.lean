import LeapsInBounds.Proofs.A21L45.Witness
namespace A21L45.Energy.C31
open Finset
set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

def vs : List Cell := [⟨0,0,2,0,5⟩,⟨0,0,2,1,3⟩,⟨0,1,0,1,3⟩,⟨0,1,1,0,3⟩,⟨0,1,1,0,4⟩,⟨0,1,1,1,1⟩,⟨0,1,1,1,2⟩,⟨1,0,0,0,1⟩,⟨1,0,0,0,2⟩,⟨1,0,1,0,0⟩,⟨1,0,1,0,1⟩]
def ms : List ℤ := [1,5,4,1,3,1,1,1,1,1,2]
theorem distinct : vs.Nodup := by decide +kernel

theorem mult {c : Cells} (h : Hist3 c 1) : vs.map (freq c) = ms := by
  unfold Hist3 at h
  simp only [vs,ms,List.map_cons,List.map_nil,List.cons.injEq, and_true]
  omega
def kQ0 : List ℤ := [0,0,2,0,2,1,0,0,0,0,0]
def kQ1 : List ℤ := [0,0,2,1,1,0,1,0,0,0,0]
def aQ0 : List ℤ := [1,3,0,1,0,0,1,0,0,0,1]
def aQ1 : List ℤ := [0,4,0,1,1,0,0,0,0,0,1]
def aQ2 : List ℤ := [1,3,0,0,1,1,0,0,0,0,1]
def aQ3 : List ℤ := [1,3,0,0,1,0,1,0,0,1,0]
def aQ4 : List ℤ := [0,4,0,0,2,0,0,0,0,1,0]
def bQ0 : List ℤ := [1,3,2,1,2,0,1,0,1,0,0]
def bQ1 : List ℤ := [1,3,3,1,2,0,0,0,0,0,1]
def bQ2 : List ℤ := [1,3,2,0,3,1,0,0,1,0,0]
def bQ3 : List ℤ := [1,3,2,0,3,0,1,1,0,0,0]

/-- Signed integer-energy obstruction, with row profiles in cell order. -/
theorem cut0 {c : Cells} {i k a1 a2 : Word} (hm : vs.map (freq c) = ms)
    (hi_k : dist i k = 16)
    (hi_a1 : dist i a1 = 14)
    (hi_a2 : dist i a2 = 14)
    (hk_a1 : dist k a1 = 10)
    (hk_a2 : dist k a2 = 10)
    (ha1_a2 : dist a1 a2 = 10)
    (pk : profileOf c vs i k = kQ0)
    (pa1 : profileOf c vs i a1 = aQ2)
    (pa2 : profileOf c vs i a2 = aQ4)
    : False := by
  apply contradictionOfScore i [(1,k),(1,a1),(1,a2)] [1,1,0,0,1,2,0,0,0,1,0] distinct hm
  simp only [evalParts,evalNil,energy,mixed,hi_k,hi_a1,hi_a2,hk_a1,hk_a2,ha1_a2,pk,pa1,pa2]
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
    (pa0 : profileOf c vs i a0 = aQ1)
    (pb0 : profileOf c vs i b0 = bQ2)
    (pb1 : profileOf c vs i b1 = bQ3)
    : False := by
  apply contradictionOfScore i [(1,k),(-1,a0),(1,b0),(1,b1)] [2,0,1,-1,2,2,1,1,1,0,-1] distinct hm
  simp only [evalParts,evalNil,energy,mixed,hi_k,hi_a0,hi_b0,hi_b1,hk_a0,hk_b0,hk_b1,ha0_b0,ha0_b1,hb0_b1,pk,pa0,pb0,pb1]
  decide +kernel
end A21L45.Energy.C31
