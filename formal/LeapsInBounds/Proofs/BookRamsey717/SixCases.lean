module
public import LeapsInBounds.Proofs.BookRamsey717.SixW79
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey717
open LeapsInBounds.Proofs.BookRamseyClasses LeapsInBounds.Proofs.BookRamseyRooted
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checked6 : Checked sixL sixC sixOff sixBm where
  orders t ht := by
    match t, ht with
    | 0, _ => exact orders0
    | 1, _ => exact orders1
    | 2, _ => exact orders2
    | 3, _ => exact orders3
    | 4, _ => exact orders4
    | k + 5, h => exact absurd h (by omega)
  act t ht := by
    match t, ht with
    | 0, _ => exact act0
    | 1, _ => exact act1
    | 2, _ => exact act2
    | 3, _ => exact act3
    | 4, _ => exact act4
    | k + 5, h => exact absurd h (by omega)
  mats t ht := by
    match t, ht with
    | 0, _ => exact mats0
    | 1, _ => exact mats1
    | 2, _ => exact mats2
    | 3, _ => exact mats3
    | 4, _ => exact mats4
    | k + 5, h => exact absurd h (by omega)
  rest t ht := by
    match t, ht with
    | 0, _ => exact rest0
    | 1, _ => exact rest1
    | 2, _ => exact rest2
    | 3, _ => exact rest3
    | 4, _ => exact rest4
    | k + 5, h => exact absurd h (by omega)
  small := smallOk
theorem walked (j : ℕ) (h : j < 80) : chkS sixL 49 sixOff sixS ((reps6.drop (64 * j)).take 64) = true := by
  match j, h with
  | 0, _ => exact w6_0
  | 1, _ => exact w6_1
  | 2, _ => exact w6_2
  | 3, _ => exact w6_3
  | 4, _ => exact w6_4
  | 5, _ => exact w6_5
  | 6, _ => exact w6_6
  | 7, _ => exact w6_7
  | 8, _ => exact w6_8
  | 9, _ => exact w6_9
  | 10, _ => exact w6_10
  | 11, _ => exact w6_11
  | 12, _ => exact w6_12
  | 13, _ => exact w6_13
  | 14, _ => exact w6_14
  | 15, _ => exact w6_15
  | 16, _ => exact w6_16
  | 17, _ => exact w6_17
  | 18, _ => exact w6_18
  | 19, _ => exact w6_19
  | 20, _ => exact w6_20
  | 21, _ => exact w6_21
  | 22, _ => exact w6_22
  | 23, _ => exact w6_23
  | 24, _ => exact w6_24
  | 25, _ => exact w6_25
  | 26, _ => exact w6_26
  | 27, _ => exact w6_27
  | 28, _ => exact w6_28
  | 29, _ => exact w6_29
  | 30, _ => exact w6_30
  | 31, _ => exact w6_31
  | 32, _ => exact w6_32
  | 33, _ => exact w6_33
  | 34, _ => exact w6_34
  | 35, _ => exact w6_35
  | 36, _ => exact w6_36
  | 37, _ => exact w6_37
  | 38, _ => exact w6_38
  | 39, _ => exact w6_39
  | 40, _ => exact w6_40
  | 41, _ => exact w6_41
  | 42, _ => exact w6_42
  | 43, _ => exact w6_43
  | 44, _ => exact w6_44
  | 45, _ => exact w6_45
  | 46, _ => exact w6_46
  | 47, _ => exact w6_47
  | 48, _ => exact w6_48
  | 49, _ => exact w6_49
  | 50, _ => exact w6_50
  | 51, _ => exact w6_51
  | 52, _ => exact w6_52
  | 53, _ => exact w6_53
  | 54, _ => exact w6_54
  | 55, _ => exact w6_55
  | 56, _ => exact w6_56
  | 57, _ => exact w6_57
  | 58, _ => exact w6_58
  | 59, _ => exact w6_59
  | 60, _ => exact w6_60
  | 61, _ => exact w6_61
  | 62, _ => exact w6_62
  | 63, _ => exact w6_63
  | 64, _ => exact w6_64
  | 65, _ => exact w6_65
  | 66, _ => exact w6_66
  | 67, _ => exact w6_67
  | 68, _ => exact w6_68
  | 69, _ => exact w6_69
  | 70, _ => exact w6_70
  | 71, _ => exact w6_71
  | 72, _ => exact w6_72
  | 73, _ => exact w6_73
  | 74, _ => exact w6_74
  | 75, _ => exact w6_75
  | 76, _ => exact w6_76
  | 77, _ => exact w6_77
  | 78, _ => exact w6_78
  | 79, _ => exact w6_79
  | k + 80, h => exact absurd h (by omega)
theorem values : ∀ H ∈ reps6, valueQ 6 sixC H ≤ sixC.bnd.getD (redsL 6 H) 0 :=
  all_chunks _ 64 80 (by rw [length_reps6]; decide) fun j hj =>
    ok_of_chk sixL sixC sixOff sixBm checked6 sixS _ (walked j hj) (by decide +kernel)
theorem six (w : ℕ) (neg : cb w 49 6 (fun i => sixB.getD i 0) < 0) :
    Excluded 6 (mkCase ⟨7,17,49,w,17,21,22,22,false⟩ sixI sixB 1) :=
  excluded_any (z := 6) (by decide) moves6 reps6 full6 ⟨7,17,49,0,17,21,22,22,false⟩ sixI sixB 1 w (fun t ht => by
    match t, ht with
    | 0, _ => exact nosize0
    | 1, _ => exact nosize1
    | 2, _ => exact nosize2
    | 3, _ => exact nosize3
    | 4, _ => exact nosize4
    | k + 5, h => exact absurd h (by omega)) values neg
end LeapsInBounds.Proofs.BookRamsey717
