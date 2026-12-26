module
public import LeapsInBounds.Proofs.BookRamsey717.Check0_4
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey717
open LeapsInBounds.Proofs.BookRamseyClasses LeapsInBounds.Proofs.BookRamseyRooted
set_option maxRecDepth 100000
theorem ex0 (C : Case) (h : C ∈ b0) (neg : cb C.k (C.M : ℤ) 5 (fun i => C.bnd.getD i 0) < 0) : Excluded 5 C :=
  excluded_of_packed (z := 5) (by decide) (by decide) moves5 reps5 full5 95 48 shift5 (by decide) b0 (by decide) ok0 109 5 (fun k hk => by
    match k, hk with
    | 0, _ => exact w0_0
    | 1, _ => exact w0_1
    | 2, _ => exact w0_2
    | 3, _ => exact w0_3
    | 4, _ => exact w0_4
    | k + 5, h => exact absurd h (by omega)) (by decide +kernel) C h neg
theorem xmax_16 : Excluded 5 cmax_16 := ex0 _ (show cmax_16 ∈ b0 from .head _) (by decide +kernel)
theorem xmax_17 : Excluded 5 cmax_17 := ex0 _ (show cmax_17 ∈ b0 from .tail _ (.head _)) (by decide +kernel)
theorem xmax_18 : Excluded 5 cmax_18 := ex0 _ (show cmax_18 ∈ b0 from .tail _ (.tail _ (.head _))) (by decide +kernel)
theorem xmax_19 : Excluded 5 cmax_19 := ex0 _ (show cmax_19 ∈ b0 from .tail _ (.tail _ (.tail _ (.head _)))) (by decide +kernel)
theorem xmax_20 : Excluded 5 cmax_20 := ex0 _ (show cmax_20 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by decide +kernel)
theorem xmax_23 : Excluded 5 cmax_23 := ex0 _ (show cmax_23 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (by decide +kernel)
theorem xmax_24 : Excluded 5 cmax_24 := ex0 _ (show cmax_24 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (by decide +kernel)
theorem xmax_25 : Excluded 5 cmax_25 := ex0 _ (show cmax_25 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (by decide +kernel)
theorem xmax_26 : Excluded 5 cmax_26 := ex0 _ (show cmax_26 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (by decide +kernel)
theorem xmax_27 : Excluded 5 cmax_27 := ex0 _ (show cmax_27 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (by decide +kernel)
theorem xmax_28 : Excluded 5 cmax_28 := ex0 _ (show cmax_28 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (by decide +kernel)
theorem xmax_29 : Excluded 5 cmax_29 := ex0 _ (show cmax_29 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (by decide +kernel)
theorem xmax_30 : Excluded 5 cmax_30 := ex0 _ (show cmax_30 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (by decide +kernel)
theorem xmin_21_10 : Excluded 5 cmin_21_10 := ex0 _ (show cmin_21_10 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (by decide +kernel)
theorem xmin_21_11 : Excluded 5 cmin_21_11 := ex0 _ (show cmin_21_11 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (by decide +kernel)
theorem xmin_21_12 : Excluded 5 cmin_21_12 := ex0 _ (show cmin_21_12 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (by decide +kernel)
theorem xmin_21_13 : Excluded 5 cmin_21_13 := ex0 _ (show cmin_21_13 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (by decide +kernel)
theorem xmin_21_14 : Excluded 5 cmin_21_14 := ex0 _ (show cmin_21_14 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (by decide +kernel)
theorem xmin_21_15 : Excluded 5 cmin_21_15 := ex0 _ (show cmin_21_15 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (by decide +kernel)
theorem xmin_21_16 : Excluded 5 cmin_21_16 := ex0 _ (show cmin_21_16 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (by decide +kernel)
theorem xmin_21_17 : Excluded 5 cmin_21_17 := ex0 _ (show cmin_21_17 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (by decide +kernel)
theorem xmin_21_18 : Excluded 5 cmin_21_18 := ex0 _ (show cmin_21_18 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (by decide +kernel)
theorem xmin_21_19 : Excluded 5 cmin_21_19 := ex0 _ (show cmin_21_19 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (by decide +kernel)
theorem xmin_22_10 : Excluded 5 cmin_22_10 := ex0 _ (show cmin_22_10 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))) (by decide +kernel)
theorem xmin_22_11 : Excluded 5 cmin_22_11 := ex0 _ (show cmin_22_11 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (by decide +kernel)
theorem xmin_22_12 : Excluded 5 cmin_22_12 := ex0 _ (show cmin_22_12 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (by decide +kernel)
theorem xmin_22_13 : Excluded 5 cmin_22_13 := ex0 _ (show cmin_22_13 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (by decide +kernel)
theorem xmin_22_14 : Excluded 5 cmin_22_14 := ex0 _ (show cmin_22_14 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (by decide +kernel)
theorem xmin_22_15 : Excluded 5 cmin_22_15 := ex0 _ (show cmin_22_15 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))) (by decide +kernel)
theorem xmin_22_16 : Excluded 5 cmin_22_16 := ex0 _ (show cmin_22_16 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))) (by decide +kernel)
theorem xmin_22_9 : Excluded 5 cmin_22_9 := ex0 _ (show cmin_22_9 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))) (by decide +kernel)
end LeapsInBounds.Proofs.BookRamsey717
