import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.Assemble
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.RootQ0
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.RootQ1
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.RootQ2
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.RootQ3
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.RootQ4
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.RootQ5
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.RootD0
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.RootD1
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.QE
namespace LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10
open LeapsInBounds.Proofs.KissingNumber10Upper552.Cover LeapsInBounds.Proofs.KissingNumber10Upper552.Data
theorem hR : ∀ i < 22, RQ i = true := by
  intro i hi; interval_cases i
  exacts [rq0, rq1, rq2, rq3, rq4, rq5, rq6, rq7, rq8, rq9, rq10, rq11, rq12, rq13, rq14, rq15, rq16, rq17, rq18, rq19, rq20, rq21]
theorem hRD : ∀ i < 22, RD i = true := by
  intro i hi; interval_cases i
  exacts [rd0, rd1, rd2, rd3, rd4, rd5, rd6, rd7, rd8, rd9, rd10, rd11, rd12, rd13, rd14, rd15, rd16, rd17, rd18, rd19, rd20, rd21]
theorem hs10 : shapeOK Q10S P10.L.m0 P10.L.m1 P10.L.m2 = true := by decide +kernel
theorem hDs10 : shapeOK DETpoly P10.L.m0 P10.L.m1 P10.L.m2 = true := by decide +kernel
theorem hX10 : allB (fun i => slabOK Q10S P10.L.B P10.L.m0 P10.L.m1 P10.L.m2 P10.EX P10.NX P10.KX i) (P10.L.m0 + 1) = true :=
  allB_of_forall _ _ fun i hi => (slab_parts (hR i hi)).2
theorem hD10 : allB (fun i => slabOK DETpoly P10.L.B P10.L.m0 P10.L.m1 P10.L.m2 P10.ED P10.ND P10.KD i) (P10.L.m0 + 1) = true :=
  allB_of_forall _ _ fun i hi => (slab_parts (hRD i hi)).2
theorem eX10 : rootX Q10S P10.L.V P10.L.m0 P10.L.m1 P10.L.m2 P10.EX P10.NX P10.KX = S10.X := by
  rw [← (show prow W10 (sl S10.X) 0 (P10.L.m0 + 1) = S10.X by decide +kernel)]
  exact prow_congr0 _ _ _ _ fun i hi => (slab_parts (hR i hi)).1
theorem eD10 : rootX DETpoly P10.L.V P10.L.m0 P10.L.m1 P10.L.m2 P10.ED P10.ND P10.KD = S10.D := by
  rw [← (show prow W10 (sl S10.D) 0 (P10.L.m0 + 1) = S10.D by decide +kernel)]
  exact prow_congr0 _ _ _ _ fun i hi => (slab_parts (hRD i hi)).1
theorem S10_eq : S10 = rootSt P10 Q10S := by
  unfold rootSt
  rw [eX10, eD10]
  rfl
end LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10
