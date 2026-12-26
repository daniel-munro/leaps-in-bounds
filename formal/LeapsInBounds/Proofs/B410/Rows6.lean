import LeapsInBounds.Proofs.B410.Lifts60
import LeapsInBounds.Proofs.B410.Lifts62
import LeapsInBounds.Proofs.B410.Range60

namespace LeapsInBounds.Proofs.B410.Balance

theorem last6_eq : prefix2 6 (b6.rules 6) 2 2 = last6 := by decide +kernel

def lifts6 := liftRows60 ++ liftRows62
def proved6 := (lifts6.flatMap Subtype.val).map (liftProfile 6)

lemma covers6 : (pending 6).all (fun m => decide (m ∈ proved6)) = true := by
  simp only [pending,batchOf,pricesOf,Nat.reduceEqDiff,↓reduceIte]
  rw [Prices.rows,rows_split b6 6 (by decide) (by decide),before6_eq,last6_eq]
  decide +kernel
