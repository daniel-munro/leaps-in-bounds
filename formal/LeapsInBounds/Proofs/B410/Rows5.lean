import LeapsInBounds.Proofs.B410.Cases0
import LeapsInBounds.Proofs.B410.Cases5
import LeapsInBounds.Proofs.B410.Cases8
import LeapsInBounds.Proofs.B410.Rows3_1
import LeapsInBounds.Proofs.B410.Rows4_1
import LeapsInBounds.Proofs.B410.Rows7_0
import LeapsInBounds.Proofs.B410.Lifts50
import LeapsInBounds.Proofs.B410.Lifts52
import LeapsInBounds.Proofs.B410.Lifts54
import LeapsInBounds.Proofs.B410.Lifts56
import LeapsInBounds.Proofs.B410.Lifts58
import LeapsInBounds.Proofs.B410.Tests

namespace LeapsInBounds.Proofs.B410.Balance

theorem all5_eq : b5.rows 5 = all5 := by decide +kernel

def lifts5 := liftRows50 ++ liftRows52 ++ liftRows54 ++ liftRows56 ++ liftRows58

open Trace

def last5 : List {i // Denied 5 i} := [
  ⟨_,deny0⟩,⟨_,deny1⟩,⟨_,deny2⟩,⟨_,deny3⟩,⟨_,deny4⟩,⟨_,deny5⟩,⟨_,deny6⟩,
  ⟨_,deny7⟩,⟨_,deny8⟩,⟨_,deny9⟩,⟨_,deny10⟩,⟨_,deny11⟩,⟨_,deny12⟩,⟨_,deny13⟩]

def proved5 := (lifts5.flatMap Subtype.val).map (liftProfile 5) ++ last5.map Subtype.val

lemma covers5 : (pending 5).all (fun m => decide (m ∈ proved5)) = true := by
  simp only [pending,batchOf,pricesOf,↓reduceIte]
  rw [Prices.rows,all5_eq]
  decide +kernel
