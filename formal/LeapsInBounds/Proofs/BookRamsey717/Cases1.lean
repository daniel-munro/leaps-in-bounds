module
public import LeapsInBounds.Proofs.BookRamsey717.Check1_4
public import LeapsInBounds.Proofs.BookRamseyClasses.Sym
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey717
open LeapsInBounds.Proofs.BookRamseyClasses LeapsInBounds.Proofs.BookRamseyRooted
set_option maxRecDepth 100000
theorem ex1 (C : Case) (h : C ∈ b1) (neg : cb C.k (C.M : ℤ) 5 (fun i => C.bnd.getD i 0) < 0) : Excluded 5 C :=
  excluded_of_packed (z := 5) (by decide) (by decide) moves5 reps5 full5 116 49 shift5 (by decide) b1 (by decide) ok1 109 5 (fun k hk => by
    match k, hk with
    | 0, _ => exact w1_0
    | 1, _ => exact w1_1
    | 2, _ => exact w1_2
    | 3, _ => exact w1_3
    | 4, _ => exact w1_4
    | k + 5, h => exact absurd h (by omega)) (by decide +kernel) C h neg
theorem xu21_3 : Excluded 5 cu21_3 := ex1 _ (show cu21_3 ∈ b1 from .head _) (by decide +kernel)
theorem xu21_5 : Excluded 5 cu21_5 := ex1 _ (show cu21_5 ∈ b1 from .tail _ (.head _)) (by decide +kernel)
theorem xu21_7_47 : Excluded 5 cu21_7_47 := ex1 _ (show cu21_7_47 ∈ b1 from .tail _ (.tail _ (.head _))) (by decide +kernel)
theorem vu21_7_47 : ∀ H ∈ reps5, valueQ 5 cu21_7_47 H ≤ cu21_7_47.bnd.getD (redsL 5 H) 0 :=
  values_of_packed (z := 5) (B := 116) (M := 49) (by decide) shift5 (by decide) b1 (by decide) ok1 reps5 109 5 (by decide +kernel) (fun k hk => by
    match k, hk with
    | 0, _ => exact w1_0
    | 1, _ => exact w1_1
    | 2, _ => exact w1_2
    | 3, _ => exact w1_3
    | 4, _ => exact w1_4
    | k + 5, h => exact absurd h (by omega)) cu21_7_47 (show cu21_7_47 ∈ b1 from .tail _ (.tail _ (.head _)))
theorem nsu21_7_47 : ∀ t < 4, noSize i33 t = true := by
  intro t ht
  match t, ht with
  | 0, _ => exact (by decide +kernel : noSize i33 0 = true)
  | 1, _ => exact (by decide +kernel : noSize i33 1 = true)
  | 2, _ => exact (by decide +kernel : noSize i33 2 = true)
  | 3, _ => exact (by decide +kernel : noSize i33 3 = true)
  | k + 4, h => exact absurd h (by omega)
theorem fu21_7_47 (w : ℕ) (neg : cb w 49 5 (fun i => cu21_7_47.bnd.getD i 0) < 0) :
    Excluded 5 (mkCase ⟨7,17,49,w,20,20,21,21,false⟩ i33 cu21_7_47.bnd cu21_7_47.salt) :=
  excluded_any (z := 5) (by decide) moves5 reps5 full5 ⟨7,17,49,27,20,20,21,21,false⟩ i33 cu21_7_47.bnd cu21_7_47.salt w nsu21_7_47 vu21_7_47 neg
end LeapsInBounds.Proofs.BookRamsey717
