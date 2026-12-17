import LeapsInBounds.Proofs.A21L45.Count2
import LeapsInBounds.Proofs.A21L45.Count3
namespace A21L45
open Finset
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

def hit (t y : Cell) : ℤ := if t = y then 1 else 0
def freq (c : Cells) (y : Cell) := ∑ z, hit (c z) y

theorem nonnegFreq (c : Cells) (y : Cell) : 0 ≤ freq c y := by
  apply sum_nonneg; intro z _; unfold hit; split <;> decide

/-- Histogram in the order of types2. Its free parameter is 0 or 1. -/
def Hist2 (c : Cells) (t : ℤ) : Prop :=
    freq c ⟨0,0,1,0,6⟩ = 0 + t ∧
    freq c ⟨0,0,1,1,4⟩ = 4 - t ∧
    freq c ⟨0,0,2,0,5⟩ = 1 - t ∧
    freq c ⟨0,0,2,1,3⟩ = 1 + t ∧
    freq c ⟨0,1,0,0,5⟩ = 2 - t ∧
    freq c ⟨0,1,0,1,3⟩ = 4 + t ∧
    freq c ⟨0,1,1,0,4⟩ = 1 + t ∧
    freq c ⟨0,1,1,0,5⟩ = 1 ∧
    freq c ⟨0,1,1,1,2⟩ = 1 - t ∧
    freq c ⟨0,1,1,1,3⟩ = 1 ∧
    freq c ⟨1,0,0,0,1⟩ = 2 ∧
    freq c ⟨1,0,0,0,2⟩ = 1 ∧
    freq c ⟨1,0,1,0,1⟩ = 2

theorem hist2 {c : Cells} (h : Counts2 c) : Hist2 c 0 ∨ Hist2 c 1 := by
  have h1 : freq c ⟨0,0,1,1,4⟩ = 4 + (-1)*freq c ⟨0,0,1,0,6⟩ := by
    have e (q : Cell) (hq : q ∈ types2) : 1*hit q ⟨0,0,1,1,4⟩ = (0:ℤ) + 2*1 - 2*q.s - 2*q.v - 1*q.a + 1*(q.s*q.a) + 1*(q.v*q.a) - 1*hit q ⟨0,0,1,0,6⟩ := by
      simp only [types2,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have m := sum_congr (s₁ := univ) rfl (fun z _ => e (c z) (support2 h z))
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,h.hs,h.hv,h.ha,h.hsa,h.hva] at m
    unfold freq; omega
  have h2 : freq c ⟨0,0,2,0,5⟩ = 1 + (-1)*freq c ⟨0,0,1,0,6⟩ := by
    have e (q : Cell) (hq : q ∈ types2) : 1*hit q ⟨0,0,2,0,5⟩ = (0:ℤ) + 1*1 - 1*q.s - 1*q.v - 1*q.w + 1*(q.v*q.w) - 1*hit q ⟨0,0,1,0,6⟩ := by
      simp only [types2,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have m := sum_congr (s₁ := univ) rfl (fun z _ => e (c z) (support2 h z))
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,h.hs,h.hv,h.hw,h.hvw] at m
    unfold freq; omega
  have h3 : freq c ⟨0,0,2,1,3⟩ = 1 + (1)*freq c ⟨0,0,1,0,6⟩ := by
    have e (q : Cell) (hq : q ∈ types2) : 1*hit q ⟨0,0,2,1,3⟩ = (0:ℤ) - 2*1 + 2*q.s + 2*q.v + 1*q.a + 1*q.w - 1*(q.s*q.a) - 1*(q.v*q.a) - 1*(q.v*q.w) + 1*hit q ⟨0,0,1,0,6⟩ := by
      simp only [types2,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have m := sum_congr (s₁ := univ) rfl (fun z _ => e (c z) (support2 h z))
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,h.hs,h.hv,h.ha,h.hw,h.hsa,h.hva,h.hvw] at m
    unfold freq; omega
  have h4 : freq c ⟨0,1,0,0,5⟩ = 2 + (-1)*freq c ⟨0,0,1,0,6⟩ := by
    have e (q : Cell) (hq : q ∈ types2) : 1*hit q ⟨0,1,0,0,5⟩ = (0:ℤ) + 2*1 - 2*q.s - 1*q.v - 1*q.a - 2*q.w + 1*(q.s*q.a) + 1*(q.v*q.w) + 1*(q.a*q.w) - 1*hit q ⟨0,0,1,0,6⟩ := by
      simp only [types2,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have m := sum_congr (s₁ := univ) rfl (fun z _ => e (c z) (support2 h z))
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,h.hs,h.hv,h.ha,h.hw,h.hsa,h.hvw,h.haw] at m
    unfold freq; omega
  have h5 : freq c ⟨0,1,0,1,3⟩ = 4 + (1)*freq c ⟨0,0,1,0,6⟩ := by
    have e (q : Cell) (hq : q ∈ types2) : 1*hit q ⟨0,1,0,1,3⟩ = (0:ℤ) - 2*1 + 2*q.s + 2*q.v + 1*q.a + 2*q.w - 1*(q.s*q.a) - 1*(q.v*q.a) - 1*(q.v*q.w) - 1*(q.a*q.w) + 1*hit q ⟨0,0,1,0,6⟩ := by
      simp only [types2,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have m := sum_congr (s₁ := univ) rfl (fun z _ => e (c z) (support2 h z))
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,h.hs,h.hv,h.ha,h.hw,h.hsa,h.hva,h.hvw,h.haw] at m
    unfold freq; omega
  have h6 : freq c ⟨0,1,1,0,4⟩ = 1 + (1)*freq c ⟨0,0,1,0,6⟩ := by
    have e (q : Cell) (hq : q ∈ types2) : 1*hit q ⟨0,1,1,0,4⟩ = (0:ℤ) + 5*1 - 5*q.s - 5*q.w - 1*q.b + 1*(q.s*q.b) + 1*(q.w*q.b) + 1*hit q ⟨0,0,1,0,6⟩ := by
      simp only [types2,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have m := sum_congr (s₁ := univ) rfl (fun z _ => e (c z) (support2 h z))
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,h.hs,h.hw,h.hb,h.hsb,h.hwb] at m
    unfold freq; omega
  have h7 : freq c ⟨0,1,1,0,5⟩ = 1 + (0)*freq c ⟨0,0,1,0,6⟩ := by
    have e (q : Cell) (hq : q ∈ types2) : 1*hit q ⟨0,1,1,0,5⟩ = (0:ℤ) - 7*1 + 7*q.s + 2*q.v + 1*q.a + 7*q.w + 1*q.b - 1*(q.s*q.a) - 1*(q.s*q.b) - 2*(q.v*q.w) - 1*(q.a*q.w) - 1*(q.w*q.b) - 0*hit q ⟨0,0,1,0,6⟩ := by
      simp only [types2,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have m := sum_congr (s₁ := univ) rfl (fun z _ => e (c z) (support2 h z))
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,h.hs,h.hv,h.ha,h.hw,h.hb,h.hsa,h.hsb,h.hvw,h.haw,h.hwb] at m
    unfold freq; omega
  have h8 : freq c ⟨0,1,1,1,2⟩ = 1 + (-1)*freq c ⟨0,0,1,0,6⟩ := by
    have e (q : Cell) (hq : q ∈ types2) : 1*hit q ⟨0,1,1,1,2⟩ = (0:ℤ) + 2*1 - 2*q.s - 2*q.v - 1*q.a + 3*q.w + 1*(q.s*q.a) + 1*(q.v*q.a) - 1*(q.w*q.b) - 1*hit q ⟨0,0,1,0,6⟩ := by
      simp only [types2,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have m := sum_congr (s₁ := univ) rfl (fun z _ => e (c z) (support2 h z))
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,h.hs,h.hv,h.ha,h.hw,h.hsa,h.hva,h.hwb] at m
    unfold freq; omega
  have h9 : freq c ⟨0,1,1,1,3⟩ = 1 + (0)*freq c ⟨0,0,1,0,6⟩ := by
    have e (q : Cell) (hq : q ∈ types2) : 1*hit q ⟨0,1,1,1,3⟩ = (0:ℤ) - 5*q.w + 2*(q.v*q.w) + 1*(q.a*q.w) + 1*(q.w*q.b) - 0*hit q ⟨0,0,1,0,6⟩ := by
      simp only [types2,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have m := sum_congr (s₁ := univ) rfl (fun z _ => e (c z) (support2 h z))
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,h.hw,h.hvw,h.haw,h.hwb] at m
    unfold freq; omega
  have h10 : freq c ⟨1,0,0,0,1⟩ = 2 + (0)*freq c ⟨0,0,1,0,6⟩ := by
    have e (q : Cell) (hq : q ∈ types2) : 1*hit q ⟨1,0,0,0,1⟩ = (0:ℤ) + 2*q.s - 1*(q.s*q.a) - 1*(q.s*q.b) - 0*hit q ⟨0,0,1,0,6⟩ := by
      simp only [types2,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have m := sum_congr (s₁ := univ) rfl (fun z _ => e (c z) (support2 h z))
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,h.hs,h.hsa,h.hsb] at m
    unfold freq; omega
  have h11 : freq c ⟨1,0,0,0,2⟩ = 1 + (0)*freq c ⟨0,0,1,0,6⟩ := by
    have e (q : Cell) (hq : q ∈ types2) : 1*hit q ⟨1,0,0,0,2⟩ = (0:ℤ) - 1*q.s + 1*(q.s*q.b) - 0*hit q ⟨0,0,1,0,6⟩ := by
      simp only [types2,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have m := sum_congr (s₁ := univ) rfl (fun z _ => e (c z) (support2 h z))
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,h.hs,h.hsb] at m
    unfold freq; omega
  have h12 : freq c ⟨1,0,1,0,1⟩ = 2 + (0)*freq c ⟨0,0,1,0,6⟩ := by
    have e (q : Cell) (hq : q ∈ types2) : 1*hit q ⟨1,0,1,0,1⟩ = (0:ℤ) + 1*(q.s*q.a) - 0*hit q ⟨0,0,1,0,6⟩ := by
      simp only [types2,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have m := sum_congr (s₁ := univ) rfl (fun z _ => e (c z) (support2 h z))
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,h.hsa] at m
    unfold freq; omega
  have nn := nonnegFreq c ⟨0,0,1,0,6⟩
  have mm := nonnegFreq c ⟨0,0,2,0,5⟩
  rcases (show freq c ⟨0,0,1,0,6⟩ = 0 ∨ freq c ⟨0,0,1,0,6⟩ = 1 by omega) with hz|hz
  · left; unfold Hist2; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  · right; unfold Hist2; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

/-- Histogram in the order of types3. Its free parameter is 0 or 1. -/
def Hist3 (c : Cells) (t : ℤ) : Prop :=
    freq c ⟨0,0,2,0,5⟩ = 1 ∧
    freq c ⟨0,0,2,1,3⟩ = 5 ∧
    freq c ⟨0,1,0,1,2⟩ = 1 - t ∧
    freq c ⟨0,1,0,1,3⟩ = 3 + t ∧
    freq c ⟨0,1,1,0,3⟩ = 1 ∧
    freq c ⟨0,1,1,0,4⟩ = 3 ∧
    freq c ⟨0,1,1,1,1⟩ = 0 + t ∧
    freq c ⟨0,1,1,1,2⟩ = 2 - t ∧
    freq c ⟨1,0,0,0,1⟩ = 0 + t ∧
    freq c ⟨1,0,0,0,2⟩ = 2 - t ∧
    freq c ⟨1,0,1,0,0⟩ = 2 - t ∧
    freq c ⟨1,0,1,0,1⟩ = 1 + t

theorem hist3 {c : Cells} (h : Counts3 c) : Hist3 c 0 ∨ Hist3 c 1 := by
  have h0 : freq c ⟨0,0,2,0,5⟩ = 1 + (0)*freq c ⟨0,1,1,1,1⟩ := by
    have e (q : Cell) (hq : q ∈ types3) : 1*hit q ⟨0,0,2,0,5⟩ = (0:ℤ) + 1*1 - 1*q.s - 1*q.v - 1*q.w + 1*(q.v*q.w) - 0*hit q ⟨0,1,1,1,1⟩ := by
      simp only [types3,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have m := sum_congr (s₁ := univ) rfl (fun z _ => e (c z) (support3 h z))
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,h.hs,h.hv,h.hw,h.hvw] at m
    unfold freq; omega
  have h1 : freq c ⟨0,0,2,1,3⟩ = 5 + (0)*freq c ⟨0,1,1,1,1⟩ := by
    have e (q : Cell) (hq : q ∈ types3) : 1*hit q ⟨0,0,2,1,3⟩ = (0:ℤ) + 1*q.w - 1*(q.v*q.w) - 0*hit q ⟨0,1,1,1,1⟩ := by
      simp only [types3,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have m := sum_congr (s₁ := univ) rfl (fun z _ => e (c z) (support3 h z))
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,h.hw,h.hvw] at m
    unfold freq; omega
  have h2 : freq c ⟨0,1,0,1,2⟩ = 1 + (-1)*freq c ⟨0,1,1,1,1⟩ := by
    have e (q : Cell) (hq : q ∈ types3) : 1*hit q ⟨0,1,0,1,2⟩ = (0:ℤ) + 2*1 - 2*q.s - 1*q.v - 1*q.a + 3*q.w + 1*(q.s*q.a) - 1*(q.v*q.w) - 1*(q.w*q.b) - 1*hit q ⟨0,1,1,1,1⟩ := by
      simp only [types3,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have m := sum_congr (s₁ := univ) rfl (fun z _ => e (c z) (support3 h z))
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,h.hs,h.hv,h.ha,h.hw,h.hsa,h.hvw,h.hwb] at m
    unfold freq; omega
  have h3 : freq c ⟨0,1,0,1,3⟩ = 3 + (1)*freq c ⟨0,1,1,1,1⟩ := by
    have e (q : Cell) (hq : q ∈ types3) : 1*hit q ⟨0,1,0,1,3⟩ = (0:ℤ) - 3*q.w + 1*(q.v*q.w) + 1*(q.w*q.b) + 1*hit q ⟨0,1,1,1,1⟩ := by
      simp only [types3,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have m := sum_congr (s₁ := univ) rfl (fun z _ => e (c z) (support3 h z))
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,h.hw,h.hvw,h.hwb] at m
    unfold freq; omega
  have h4 : freq c ⟨0,1,1,0,3⟩ = 1 + (0)*freq c ⟨0,1,1,1,1⟩ := by
    have e (q : Cell) (hq : q ∈ types3) : 1*hit q ⟨0,1,1,0,3⟩ = (0:ℤ) + 5*1 - 5*q.s - 1*q.v - 5*q.w - 1*q.b + 1*(q.s*q.b) + 1*(q.v*q.w) + 1*(q.w*q.b) - 0*hit q ⟨0,1,1,1,1⟩ := by
      simp only [types3,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have m := sum_congr (s₁ := univ) rfl (fun z _ => e (c z) (support3 h z))
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,h.hs,h.hv,h.hw,h.hb,h.hsb,h.hvw,h.hwb] at m
    unfold freq; omega
  have h5 : freq c ⟨0,1,1,0,4⟩ = 3 + (0)*freq c ⟨0,1,1,1,1⟩ := by
    have e (q : Cell) (hq : q ∈ types3) : 1*hit q ⟨0,1,1,0,4⟩ = (0:ℤ) - 5*1 + 5*q.s + 2*q.v + 5*q.w + 1*q.b - 1*(q.s*q.b) - 2*(q.v*q.w) - 1*(q.w*q.b) - 0*hit q ⟨0,1,1,1,1⟩ := by
      simp only [types3,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have m := sum_congr (s₁ := univ) rfl (fun z _ => e (c z) (support3 h z))
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,h.hs,h.hv,h.hw,h.hb,h.hsb,h.hvw,h.hwb] at m
    unfold freq; omega
  have h7 : freq c ⟨0,1,1,1,2⟩ = 2 + (-1)*freq c ⟨0,1,1,1,1⟩ := by
    have e (q : Cell) (hq : q ∈ types3) : 1*hit q ⟨0,1,1,1,2⟩ = (0:ℤ) - 2*1 + 2*q.s + 1*q.v + 1*q.a - 1*(q.s*q.a) + 1*(q.v*q.w) - 1*hit q ⟨0,1,1,1,1⟩ := by
      simp only [types3,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have m := sum_congr (s₁ := univ) rfl (fun z _ => e (c z) (support3 h z))
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,h.hs,h.hv,h.ha,h.hsa,h.hvw] at m
    unfold freq; omega
  have h8 : freq c ⟨1,0,0,0,1⟩ = 0 + (1)*freq c ⟨0,1,1,1,1⟩ := by
    have e (q : Cell) (hq : q ∈ types3) : 1*hit q ⟨1,0,0,0,1⟩ = (0:ℤ) - 1*1 + 3*q.s + 3*q.v - 2*q.a - 1*q.w - 1*q.b - 1*(q.v*q.w) + 1*(q.a*q.b) + 1*(q.w*q.b) + 1*hit q ⟨0,1,1,1,1⟩ := by
      simp only [types3,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have m := sum_congr (s₁ := univ) rfl (fun z _ => e (c z) (support3 h z))
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,h.hs,h.hv,h.ha,h.hw,h.hb,h.hvw,h.hab,h.hwb] at m
    unfold freq; omega
  have h9 : freq c ⟨1,0,0,0,2⟩ = 2 + (-1)*freq c ⟨0,1,1,1,1⟩ := by
    have e (q : Cell) (hq : q ∈ types3) : 1*hit q ⟨1,0,0,0,2⟩ = (0:ℤ) + 1*1 - 2*q.s - 3*q.v + 2*q.a + 1*q.w + 1*q.b - 1*(q.s*q.a) + 1*(q.v*q.w) - 1*(q.a*q.b) - 1*(q.w*q.b) - 1*hit q ⟨0,1,1,1,1⟩ := by
      simp only [types3,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have m := sum_congr (s₁ := univ) rfl (fun z _ => e (c z) (support3 h z))
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,h.hs,h.hv,h.ha,h.hw,h.hb,h.hsa,h.hvw,h.hab,h.hwb] at m
    unfold freq; omega
  have h10 : freq c ⟨1,0,1,0,0⟩ = 2 + (-1)*freq c ⟨0,1,1,1,1⟩ := by
    have e (q : Cell) (hq : q ∈ types3) : 1*hit q ⟨1,0,1,0,0⟩ = (0:ℤ) + 1*1 - 1*q.s - 3*q.v + 2*q.a + 1*q.w + 1*q.b - 1*(q.s*q.a) - 1*(q.s*q.b) + 1*(q.v*q.w) - 1*(q.a*q.b) - 1*(q.w*q.b) - 1*hit q ⟨0,1,1,1,1⟩ := by
      simp only [types3,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have m := sum_congr (s₁ := univ) rfl (fun z _ => e (c z) (support3 h z))
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,h.hs,h.hv,h.ha,h.hw,h.hb,h.hsa,h.hsb,h.hvw,h.hab,h.hwb] at m
    unfold freq; omega
  have h11 : freq c ⟨1,0,1,0,1⟩ = 1 + (1)*freq c ⟨0,1,1,1,1⟩ := by
    have e (q : Cell) (hq : q ∈ types3) : 1*hit q ⟨1,0,1,0,1⟩ = (0:ℤ) - 1*1 + 1*q.s + 3*q.v - 2*q.a - 1*q.w - 1*q.b + 2*(q.s*q.a) + 1*(q.s*q.b) - 1*(q.v*q.w) + 1*(q.a*q.b) + 1*(q.w*q.b) + 1*hit q ⟨0,1,1,1,1⟩ := by
      simp only [types3,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have m := sum_congr (s₁ := univ) rfl (fun z _ => e (c z) (support3 h z))
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,h.hs,h.hv,h.ha,h.hw,h.hb,h.hsa,h.hsb,h.hvw,h.hab,h.hwb] at m
    unfold freq; omega
  have nn := nonnegFreq c ⟨0,1,1,1,1⟩
  have mm := nonnegFreq c ⟨0,1,0,1,2⟩
  rcases (show freq c ⟨0,1,1,1,1⟩ = 0 ∨ freq c ⟨0,1,1,1,1⟩ = 1 by omega) with hz|hz
  · left; unfold Hist3; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  · right; unfold Hist3; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
end A21L45
