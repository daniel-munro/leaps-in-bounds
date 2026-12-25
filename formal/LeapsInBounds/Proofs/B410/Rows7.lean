import LeapsInBounds.Proofs.B410.Lifts70
import LeapsInBounds.Proofs.B410.Lifts72
import LeapsInBounds.Proofs.B410.Lifts74
import LeapsInBounds.Proofs.B410.Range70

namespace LeapsInBounds.Proofs.B410.Balance

theorem last7_eq : prefix2 7 (b7.rules 7) 2 2 = last7 := by decide +kernel

def lifts7 := liftRows70 ++ liftRows72 ++ liftRows74
def proved7 := (lifts7.flatMap Subtype.val).map (liftProfile 7)

lemma covers7 : (pending 7).all (fun m => decide (m ∈ proved7)) = true := by
  simp only [pending,batchOf,pricesOf,Nat.reduceEqDiff,↓reduceIte]
  rw [Prices.rows,rows_split b7 7 (by decide) (by decide),before7_eq,last7_eq]
  decide +kernel
