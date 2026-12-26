module
public import LeapsInBounds.Proofs.BookRamsey717.SixO4_21
public import LeapsInBounds.Proofs.BookRamsey717.SixData
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey717
open LeapsInBounds.Proofs.BookRamseyClasses LeapsInBounds.Proofs.BookRamseyRooted
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem mats0 : ∀ j < (sixL.sig 0).length, matOk sixL sixC sixBm 0 j = true := by
  intro j hj
  have e : (sixL.sig 0).length = 0 := by decide +kernel
  rw [e] at hj
  match j, hj with
  | k + 0, h => exact absurd h (by omega)
theorem orders0 : ∀ c < 2 ^ tri 0, sixL.order 0 c = expected sixL 0 c :=
  orders_of sixL 0 48 1 1 (by decide) (by decide) (fun k hk => by
    match k, hk with
    | 0, _ => exact ord0_0
    | k + 1, h => exact absurd h (by omega))
theorem act0 : actOk sixL 0 = true := by decide +kernel
theorem rest0 : restOk sixL sixC 0 = true := by decide +kernel
theorem nosize0 : noSize sixI 0 = true := by decide +kernel
theorem mats1 : ∀ j < (sixL.sig 1).length, matOk sixL sixC sixBm 1 j = true := by
  intro j hj
  have e : (sixL.sig 1).length = 1 := by decide +kernel
  rw [e] at hj
  match j, hj with
  | 0, _ => exact mat1_0
  | k + 1, h => exact absurd h (by omega)
theorem orders1 : ∀ c < 2 ^ tri 1, sixL.order 1 c = expected sixL 1 c :=
  orders_of sixL 1 48 1 2 (by decide) (by decide) (fun k hk => by
    match k, hk with
    | 0, _ => exact ord1_0
    | k + 1, h => exact absurd h (by omega))
theorem act1 : actOk sixL 1 = true := by decide +kernel
theorem rest1 : restOk sixL sixC 1 = true := by decide +kernel
theorem nosize1 : noSize sixI 1 = true := by decide +kernel
theorem mats2 : ∀ j < (sixL.sig 2).length, matOk sixL sixC sixBm 2 j = true := by
  intro j hj
  have e : (sixL.sig 2).length = 4 := by decide +kernel
  rw [e] at hj
  match j, hj with
  | 0, _ => exact mat2_0
  | 1, _ => exact mat2_1
  | 2, _ => exact mat2_2
  | 3, _ => exact mat2_3
  | k + 4, h => exact absurd h (by omega)
theorem orders2 : ∀ c < 2 ^ tri 2, sixL.order 2 c = expected sixL 2 c :=
  orders_of sixL 2 48 1 8 (by decide) (by decide) (fun k hk => by
    match k, hk with
    | 0, _ => exact ord2_0
    | k + 1, h => exact absurd h (by omega))
theorem act2 : actOk sixL 2 = true := by decide +kernel
theorem rest2 : restOk sixL sixC 2 = true := by decide +kernel
theorem nosize2 : noSize sixI 2 = true := by decide +kernel
theorem mats3 : ∀ j < (sixL.sig 3).length, matOk sixL sixC sixBm 3 j = true := by
  intro j hj
  have e : (sixL.sig 3).length = 20 := by decide +kernel
  rw [e] at hj
  match j, hj with
  | 0, _ => exact mat3_0
  | 1, _ => exact mat3_1
  | 2, _ => exact mat3_2
  | 3, _ => exact mat3_3
  | 4, _ => exact mat3_4
  | 5, _ => exact mat3_5
  | 6, _ => exact mat3_6
  | 7, _ => exact mat3_7
  | 8, _ => exact mat3_8
  | 9, _ => exact mat3_9
  | 10, _ => exact mat3_10
  | 11, _ => exact mat3_11
  | 12, _ => exact mat3_12
  | 13, _ => exact mat3_13
  | 14, _ => exact mat3_14
  | 15, _ => exact mat3_15
  | 16, _ => exact mat3_16
  | 17, _ => exact mat3_17
  | 18, _ => exact mat3_18
  | 19, _ => exact mat3_19
  | k + 20, h => exact absurd h (by omega)
theorem orders3 : ∀ c < 2 ^ tri 3, sixL.order 3 c = expected sixL 3 c :=
  orders_of sixL 3 48 2 64 (by decide) (by decide) (fun k hk => by
    match k, hk with
    | 0, _ => exact ord3_0
    | 1, _ => exact ord3_1
    | k + 2, h => exact absurd h (by omega))
theorem act3 : actOk sixL 3 = true := by decide +kernel
theorem rest3 : restOk sixL sixC 3 = true := by decide +kernel
theorem nosize3 : noSize sixI 3 = true := by decide +kernel
theorem mats4 : ∀ j < (sixL.sig 4).length, matOk sixL sixC sixBm 4 j = true := by
  intro j hj
  have e : (sixL.sig 4).length = 81 := by decide +kernel
  rw [e] at hj
  match j, hj with
  | 0, _ => exact mat4_0
  | 1, _ => exact mat4_1
  | 2, _ => exact mat4_2
  | 3, _ => exact mat4_3
  | 4, _ => exact mat4_4
  | 5, _ => exact mat4_5
  | 6, _ => exact mat4_6
  | 7, _ => exact mat4_7
  | 8, _ => exact mat4_8
  | 9, _ => exact mat4_9
  | 10, _ => exact mat4_10
  | 11, _ => exact mat4_11
  | 12, _ => exact mat4_12
  | 13, _ => exact mat4_13
  | 14, _ => exact mat4_14
  | 15, _ => exact mat4_15
  | 16, _ => exact mat4_16
  | 17, _ => exact mat4_17
  | 18, _ => exact mat4_18
  | 19, _ => exact mat4_19
  | 20, _ => exact mat4_20
  | 21, _ => exact mat4_21
  | 22, _ => exact mat4_22
  | 23, _ => exact mat4_23
  | 24, _ => exact mat4_24
  | 25, _ => exact mat4_25
  | 26, _ => exact mat4_26
  | 27, _ => exact mat4_27
  | 28, _ => exact mat4_28
  | 29, _ => exact mat4_29
  | 30, _ => exact mat4_30
  | 31, _ => exact mat4_31
  | 32, _ => exact mat4_32
  | 33, _ => exact mat4_33
  | 34, _ => exact mat4_34
  | 35, _ => exact mat4_35
  | 36, _ => exact mat4_36
  | 37, _ => exact mat4_37
  | 38, _ => exact mat4_38
  | 39, _ => exact mat4_39
  | 40, _ => exact mat4_40
  | 41, _ => exact mat4_41
  | 42, _ => exact mat4_42
  | 43, _ => exact mat4_43
  | 44, _ => exact mat4_44
  | 45, _ => exact mat4_45
  | 46, _ => exact mat4_46
  | 47, _ => exact mat4_47
  | 48, _ => exact mat4_48
  | 49, _ => exact mat4_49
  | 50, _ => exact mat4_50
  | 51, _ => exact mat4_51
  | 52, _ => exact mat4_52
  | 53, _ => exact mat4_53
  | 54, _ => exact mat4_54
  | 55, _ => exact mat4_55
  | 56, _ => exact mat4_56
  | 57, _ => exact mat4_57
  | 58, _ => exact mat4_58
  | 59, _ => exact mat4_59
  | 60, _ => exact mat4_60
  | 61, _ => exact mat4_61
  | 62, _ => exact mat4_62
  | 63, _ => exact mat4_63
  | 64, _ => exact mat4_64
  | 65, _ => exact mat4_65
  | 66, _ => exact mat4_66
  | 67, _ => exact mat4_67
  | 68, _ => exact mat4_68
  | 69, _ => exact mat4_69
  | 70, _ => exact mat4_70
  | 71, _ => exact mat4_71
  | 72, _ => exact mat4_72
  | 73, _ => exact mat4_73
  | 74, _ => exact mat4_74
  | 75, _ => exact mat4_75
  | 76, _ => exact mat4_76
  | 77, _ => exact mat4_77
  | 78, _ => exact mat4_78
  | 79, _ => exact mat4_79
  | 80, _ => exact mat4_80
  | k + 81, h => exact absurd h (by omega)
theorem orders4 : ∀ c < 2 ^ tri 4, sixL.order 4 c = expected sixL 4 c :=
  orders_of sixL 4 48 22 1024 (by decide) (by decide) (fun k hk => by
    match k, hk with
    | 0, _ => exact ord4_0
    | 1, _ => exact ord4_1
    | 2, _ => exact ord4_2
    | 3, _ => exact ord4_3
    | 4, _ => exact ord4_4
    | 5, _ => exact ord4_5
    | 6, _ => exact ord4_6
    | 7, _ => exact ord4_7
    | 8, _ => exact ord4_8
    | 9, _ => exact ord4_9
    | 10, _ => exact ord4_10
    | 11, _ => exact ord4_11
    | 12, _ => exact ord4_12
    | 13, _ => exact ord4_13
    | 14, _ => exact ord4_14
    | 15, _ => exact ord4_15
    | 16, _ => exact ord4_16
    | 17, _ => exact ord4_17
    | 18, _ => exact ord4_18
    | 19, _ => exact ord4_19
    | 20, _ => exact ord4_20
    | 21, _ => exact ord4_21
    | k + 22, h => exact absurd h (by omega))
theorem act4 : actOk sixL 4 = true := by decide +kernel
theorem rest4 : restOk sixL sixC 4 = true := by decide +kernel
theorem nosize4 : noSize sixI 4 = true := by decide +kernel
theorem smallOk : ∀ t < 5, coefT 6 sixC.M t * (sixBm : ℤ) ≤ sixOff := by decide +kernel
end LeapsInBounds.Proofs.BookRamsey717
