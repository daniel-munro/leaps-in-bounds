import LeapsInBounds.Proofs.KissingNumber10Upper552.Data.DataQ

/-! Kernel checks: the fast packed values agree with the verified list pipeline, and the
pair polynomial, objective and sign facts. -/

namespace LeapsInBounds.Proofs.KissingNumber10Upper552.Data

set_option maxHeartbeats 0
set_option Elab.async false

theorem cY : (List.range 22).all (fun k => pp2.isZero (subO pp2 (CPY k) (Yk k))) = true := by decide +kernel
theorem cA : pp3.isZero (subO pp3 CPF (Fh CPY alF)) = true := by decide +kernel
theorem cB : pp3.isZero (subO pp3 CPFx (shX CPF)) = true := by decide +kernel
theorem cC : pp3.isZero (subO pp3 CPFxy (shY CPFx)) = true := by decide +kernel
theorem cD : pp3.isZero (subO pp3 CPFxyz (shZ CPFxy)) = true := by decide +kernel

theorem alpha_check :
    (List.range 22).all (fun k => Nat.beq (alF k * yd k * zc k) fd) = true := by decide +kernel

/-- `Σ_{l < 43} a_l P_l(u)` over `ℚ` -/
def Aq : List ℚ := rsum qops1 (fun l => mapL (fun c => c * a10q.getD l 0) (Prec l)) 43

/-- `Q10(x, x, 1)` -/
def dgQ : List Int := diag2 intOps (mapL (mapL sumI) Q10)

def pairCheck : Bool :=
  qops1.isZero (subO qops1 (mapL (fun n : Int => (n : ℚ) * (1 / (den1 : ℚ))) q10)
    (addL ratOps [1 + 2 * b01q - 2 * b11q]
      (addL ratOps (shiftL ratOps Aq) (mapL (fun n : Int => (n : ℚ) * (3 / (den10 : ℚ))) dgQ))))

theorem pairCheck_ok : pairCheck = true := by decide +kernel

def objQ : ℚ :=
  1 + rsum ratOps (fun l => a10q.getD l 0) 43 + b00q + ((sumI (mapL sumI (YC 0)) : ℚ) / (yd 0 : ℚ))

theorem objQ_lt : decide (objQ < 553) = true := by decide +kernel
theorem a_check : a10q.all (fun q => decide (0 ≤ q)) = true := by decide +kernel
theorem b_check : decide (0 ≤ b00q ∧ 0 ≤ b11q ∧ b01q ^ 2 ≤ b00q * b11q) = true := by decide +kernel
theorem den_pos : 0 < den10 ∧ 0 < den1 ∧ 0 < fd := by decide +kernel

end LeapsInBounds.Proofs.KissingNumber10Upper552.Data
