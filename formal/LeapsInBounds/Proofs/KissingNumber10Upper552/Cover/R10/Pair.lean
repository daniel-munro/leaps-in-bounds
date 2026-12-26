import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.Assemble
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.Fast
import LeapsInBounds.Proofs.KissingNumber10Upper552.Data.DataQ
namespace LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10
open LeapsInBounds.Proofs.KissingNumber10Upper552.Cover LeapsInBounds.Proofs.KissingNumber10Upper552.Data
def P1 : Par := ⟨⟨136, 89, 42, 0, 0⟩, 88, 43, 0, 191, 0, 0⟩
noncomputable def q10L : IPoly1 := lit1% q10
theorem q10L_eq : q10L = q10 := by decide +kernel
def s1X : ℕ := lit% (fr (lift1 q10) P1.L.V P1.L.m0 P1.L.m1 P1.L.m2 P1.EX P1.NX P1.KX)
theorem r1 : (rootX (lift1 q10L) P1.L.V P1.L.m0 P1.L.m1 P1.L.m2 P1.EX P1.NX P1.KX == s1X &&
    allB (fun i => slabOK (lift1 q10L) P1.L.B P1.L.m0 P1.L.m1 P1.L.m2 P1.EX P1.NX P1.KX i) (P1.L.m0 + 1)) = true := by decide +kernel
theorem hs1 : shapeOK (lift1 q10L) P1.L.m0 P1.L.m1 P1.L.m2 = true := by decide +kernel
theorem hP1 : P1.ok = true := by decide +kernel
def t1 : Tr1 := (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd (.nd .la .la) .la) .la) (.nd .la .la)) (.nd .la (.nd .la .la))) .la) (.nd .la .la)) (.nd (.nd .la .la) .la)) (.nd .la .la)) (.nd (.nd (.nd .la .la) (.nd (.nd (.nd .la .la) .la) (.nd (.nd .la (.nd .la (.nd .la .la))) (.nd .la (.nd .la .la))))) .sk))
theorem k1 : chk1 P1 ⟨s1X, 0, 0⟩ t1 = true := by decide +kernel
theorem pair_cover10 : ∀ x : ℝ, 0 ≤ x → x ≤ 3 / 4 → eval1 q10 x ≤ 0 := by
  rw [← q10L_eq]; exact
    cover1_of_good P1 q10L _ (by unfold root1; rw [(slab_parts r1).1]) hs1 (slab_parts r1).2 (chk1_sound P1 hP1 q10L t1 _ k1)
end LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10
