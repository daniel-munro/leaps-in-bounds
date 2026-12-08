import LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

namespace LeapsInBounds.Proofs.GolombShiftedPolymatroid.BaselineDuals
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core

theorem emptySubLbs_valid : SubLbsValid [] := by
  intro s _ g _
  exact Nat.zero_le _

private def baseRoot_2 : CertTree := .dual 1 [] []
theorem base_lower_2 : GolombGapLowerBound 2 1 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_2) (by decide)

private def baseRoot_3 : CertTree := .dual 100 [(50,decPacked 64 0 0x145)] []
theorem base_lower_3 : GolombGapLowerBound 3 3 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_3) (by decide)

private def baseRoot_4 : CertTree := .dual 100 [(25,decPacked 64 0 0x71c7),(25,decPacked 64 0 0x63183)] []
theorem base_lower_4 : GolombGapLowerBound 4 6 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_4) (by decide)

private def baseRoot_5 : CertTree := .dual 100 [(50,decPacked 64 0 0x249145)] []
theorem base_lower_5 : GolombGapLowerBound 5 11 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_5) (by decide)

private def baseRoot_6 : CertTree := .dual 102 [(17,decPacked 64 0 0xb2c7145),(17,decPacked 64 0 0xb2cb1c7),(17,decPacked 64 0 0xa5283)] []
theorem base_lower_6 : GolombGapLowerBound 6 17 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_6) (by decide)

private def baseRoot_7 : CertTree := .dual 100 [(25,decPacked 64 0 0x34d3491c7),(25,decPacked 64 0 0xc6303)] []
theorem base_lower_7 : GolombGapLowerBound 7 24 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_7) (by decide)

private def baseRoot_8 : CertTree := .dual 97 [(8,decPacked 64 0 0xf3cf2c91c7),(8,decPacked 64 0 0xf3cb247145),(25,decPacked 64 0 0xe7383),(8,decPacked 64 0 0xf3cf3cb249)] []
theorem base_lower_8 : GolombGapLowerBound 8 32 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_8) (by decide)

private def baseRoot_9 : CertTree := .dual 1000 [(125,decPacked 64 0 0x45145134b249),(125,decPacked 64 0 0x45134b247145),(250,decPacked 64 0 0x108403)] []
theorem base_lower_9 : GolombGapLowerBound 9 43 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_9) (by decide)

private def baseRoot_10 : CertTree := .dual 97 [(4,decPacked 64 0 0x134d34d33cd2cb),(4,decPacked 64 0 0x134d33cd2c91c7),(4,decPacked 64 0 0x134d34cf34b249),(25,decPacked 64 0 0x129483),(12,decPacked 64 0 0x134cf34b247145)] []
theorem base_lower_10 : GolombGapLowerBound 10 54 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_10) (by decide)

private def baseRoot_11 : CertTree := .dual 100 [(7,decPacked 64 0 0x55554f3cd2c71c7),(3,decPacked 64 0 0x5555555513cd2cb),(3,decPacked 64 0 0x1529291e6962108145),(7,decPacked 64 0 0x55555544f34b249),(30,decPacked 64 0 0x14a503)] []
theorem base_lower_11 : GolombGapLowerBound 11 67 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_11) (by decide)

private def baseRoot_12 : CertTree := .dual 1008 [(42,decPacked 64 0 0x175d75d144f349249),(21,decPacked 64 0 0x5cb52889e6962108145),(42,decPacked 64 0 0x175d75d74d13cd2cb),(63,decPacked 64 0 0x175d74513cd2c71c7),(21,decPacked 64 0 0x175d75d344f34b249),(313,decPacked 64 0 0x16b583)] []
theorem base_lower_12 : GolombGapLowerBound 12 82 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_12) (by decide)

private def baseRoot_13 : CertTree := .dual 108 [(6,decPacked 64 0 0x6596594d344f349249),(6,decPacked 64 0 0x6596534d13cd2c71c7),(33,decPacked 64 0 0x18c603),(6,decPacked 64 0 0x6596596534d13cb2cb)] []
theorem base_lower_13 : GolombGapLowerBound 13 98 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_13) (by decide)

private def baseRoot_14 : CertTree := .dual 997 [(34,decPacked 64 0 0x1b6db6d555344f349249),(52,decPacked 64 0 0x366b18145),(34,decPacked 64 0 0x1b6db5534d13cd2471c7),(69,decPacked 64 0 0x1b6db6db5d54d13cd2cb),(310,decPacked 64 0 0x1ad683)] []
theorem base_lower_14 : GolombGapLowerBound 14 116 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_14) (by decide)

private def baseRoot_15 : CertTree := .dual 997 [(34,decPacked 64 0 0x75d7575554d13cd2471c7),(52,decPacked 64 0 0x3a735a145),(34,decPacked 64 0 0x75d75d5d755344f349249),(69,decPacked 64 0 0x75d75d7595d54d13cd2cb),(310,decPacked 64 0 0x1ce703)] []
theorem base_lower_15 : GolombGapLowerBound 15 136 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_15) (by decide)

private def baseRoot_16 : CertTree := .dual 1003 [(59,decPacked 64 0 0x3e7b9c145),(34,decPacked 64 0 0x1f7df7df6d95d54d13cd2cb),(34,decPacked 64 0 0x1f7df7d95d755344f2c9249),(34,decPacked 64 0 0x1f7df7df7d95d75533cd34d),(17,decPacked 64 0 0x1f7df65755344f34b2471c7),(322,decPacked 64 0 0x1ef783)] []
theorem base_lower_16 : GolombGapLowerBound 16 157 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_16) (by decide)

private def baseRoot_17 : CertTree := .dual 998 [(60,decPacked 64 0 0x4283de145),(28,decPacked 64 0 0x8618616d965755344f2c9249),(14,decPacked 64 0 0x86185b6595d54513cd2471c7),(43,decPacked 64 0 0x86186185d6d95d54d13cd2cb),(7,decPacked 64 0 0x86185b65755344f34b2471c7),(14,decPacked 64 0 0x8618618616d96575533cd34d),(319,decPacked 64 0 0x210803),(14,decPacked 64 0 0x8618618616d95d75513cd34d)] []
theorem base_lower_17 : GolombGapLowerBound 17 180 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_17) (by decide)

private def baseRoot_18 : CertTree := .dual 9995 [(556,decPacked 64 0 0x468c20145),(222,decPacked 64 0 0x238e38e375b6d95d54d134b2cb),(222,decPacked 64 0 0x238e38dd6db65755344f2c9249),(222,decPacked 64 0 0x238e38e38dd6d96575513cd34d),(222,decPacked 64 0 0x238e375b65755344f34b2471c7),(3333,decPacked 64 0 0x231883),(222,decPacked 64 0 0x238e38e38e375b65755344f3cf)] []
theorem base_lower_18 : GolombGapLowerBound 18 204 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_18) (by decide)

private def baseRoot_19 : CertTree := .dual 9995 [(133,decPacked 64 0 0x96595f75b65755344f34b2471c7),(133,decPacked 64 0 0x96596596595f75b65755344f3cf),(733,decPacked 64 0 0x4a9462145),(267,decPacked 64 0 0x9659657dd75b65755344f2c9249),(400,decPacked 64 0 0x96596596175d6d95d54d134d2cb),(3200,decPacked 64 0 0x252903),(133,decPacked 64 0 0x96596596595f75b6d75d344f3cf)] []
theorem base_lower_19 : GolombGapLowerBound 19 230 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_19) (by decide)

private def baseRoot_20 : CertTree := .dual 1012 [(22,decPacked 64 0 0x279e79e785f7dd6d95d54d134b2cb),(22,decPacked 64 0 0x279e79e17dd75b65555344d2c9249),(65,decPacked 64 0 0x4e9ca4145),(22,decPacked 64 0 0x279e79e79e785f75b65755344f3cf),(22,decPacked 64 0 0x279e79e79e37df75b6575533cf34d),(22,decPacked 64 0 0x279e785f75b65755344f34b2471c7),(326,decPacked 64 0 0x273983)] []
theorem base_lower_20 : GolombGapLowerBound 20 258 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_20) (by decide)

private def baseRoot_21 : CertTree := .dual 997 [(27,decPacked 64 0 0xa69a69a638617dd6d95d54d134b2cb),(72,decPacked 64 0 0x52a4e6145),(14,decPacked 64 0 0xa69a69a69a6385f75b65755344f3cf),(6,decPacked 64 0 0xa69a69a69a698617dd6d95d5451451),(6,decPacked 64 0 0xa69a698e17df75b5d555344d2c9249),(17,decPacked 64 0 0xa69a698617dd6d95d54d13cd249249),(19,decPacked 64 0 0xa69a69a6996185f75b6575533cf34d),(2,decPacked 64 0 0xa69a69a658617dd6d95d54d134d2cb),(326,decPacked 64 0 0x294a03),(10,decPacked 64 0 0xa69a6385f75b65755344f34b2471c7)] []
theorem base_lower_21 : GolombGapLowerBound 21 287 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_21) (by decide)

private def baseRoot_22 : CertTree := .dual 10013 [(51,decPacked 64 0 0xaeb5673470beeb6caeaa689e68a52871c7),(284,decPacked 64 0 0x2baebaeb9638e17dd6d95d54d134b2cb),(745,decPacked 64 0 0x56ad28145),(124,decPacked 64 0 0x2baebaebaeb96385f75b65755344f3cf),(247,decPacked 64 0 0x2baebae38e17dd6d95d54d13cd249249),(160,decPacked 64 0 0x2baebaebae78e385f75b6575533cf34d),(44,decPacked 64 0 0x2baebaeb9e38e17dd6d95d54d134d2cb),(3265,decPacked 64 0 0x2b5a83),(80,decPacked 64 0 0x2baebaebaebae58e17dd6d95d54d1451)] []
theorem base_lower_22 : GolombGapLowerBound 22 319 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_22) (by decide)

private def baseRoot_23 : CertTree := .dual 116 [(8,decPacked 64 0 0x5ab56a145),(1,decPacked 64 0 0xb6db6db6da6596385f75b6575533cf34d),(2,decPacked 64 0 0xb6db6db6db6d9658e17dd6d95d5451451),(2,decPacked 64 0 0xb6db6db699658e17dd6d95d54d134d2cb),(2,decPacked 64 0 0xb6db6db679638e17dd6595d54cf34b2cb),(1,decPacked 64 0 0xb6db6db6db6596385f75b6575533cf3cf),(2,decPacked 64 0 0x5b6a94a07145),(2,decPacked 64 0 0xb6db6d9658e17dd6d95d54d13cd249249),(32,decPacked 64 0 0x2d6b03)] []
theorem base_lower_23 : GolombGapLowerBound 23 351 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_23) (by decide)

private def baseRoot_24 : CertTree := .dual 1012 [(73,decPacked 64 0 0x5ebdac145),(28,decPacked 64 0 0x2fbefbefbeb9e796385f75b6575533cf34d),(36,decPacked 64 0 0x5f7ab5a87145),(8,decPacked 64 0 0x2fbefbef9e796385f75b65755344f2cb2cb),(16,decPacked 64 0 0x2fbefbe79658e17dd6d95d54d13cb249249),(4,decPacked 64 0 0x2fbefbefa679658e17dd6d95d54cf34b2cb),(16,decPacked 64 0 0x2fbefbefbefbe99e58e17dd6d95d54d1451),(308,decPacked 64 0 0x2f7b83),(12,decPacked 64 0 0x2fbefbefae79e58e17dd6d95d54d134d2cb)] []
theorem base_lower_24 : GolombGapLowerBound 24 386 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_24) (by decide)

private def baseRoot_25 : CertTree := .dual 106 [(7,decPacked 64 0 0x62c5ee145),(1,decPacked 64 0 0xc71c71a679e58e17dd6d95d54d13cb249249),(1,decPacked 64 0 0xc71c71c699e796385f75b65755344d2cb2cb),(3,decPacked 64 0 0xc71c71c71b69a6796385f75b6575533cf34d),(5,decPacked 64 0 0x638ad6b07145),(2,decPacked 64 0 0xc71c71c71c71ae99e58e17dd6d95d54d1451),(1,decPacked 64 0 0xc71c71c6ba679e58e17dd6d95d54cf34b2cb),(31,decPacked 64 0 0x318c03)] []
theorem base_lower_25 : GolombGapLowerBound 25 422 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_25) (by decide)

private def baseRoot_26 : CertTree := .dual 997 [(16,decPacked 64 0 0x33cf3cf3ae9a6796385f75b65755344d2cb2cb),(6,decPacked 64 0 0x33cf3ceba699e58e17dd6d95d54d13cb249249),(12,decPacked 64 0 0x33cf3cf3cf3aeba6796385f75b6575533cf3cf),(6,decPacked 64 0 0x33cf3cf3cf3cebae99e58e17dd6d95d5451451),(59,decPacked 64 0 0x66ce30145),(10,decPacked 64 0 0x33cf3cf3cedae9a6796385f75b6575513cd34d),(54,decPacked 64 0 0x679af7b87145),(8,decPacked 64 0 0x33cf3cf3cedae9a679637dd6db6575513cd34d),(8,decPacked 64 0 0x33cf3cf3cf3cf3ae9a6796385f75b6554d34d3),(315,decPacked 64 0 0x339c83),(5,decPacked 64 0 0x33cf3cf3cf3cedae99e58e17dd6d95d54d1451)] []
theorem base_lower_26 : GolombGapLowerBound 26 460 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_26) (by decide)

private def baseRoot_27 : CertTree := .dual 100034 [(1623,decPacked 64 0 0xd75d75d6daeba6796385f75b65755344d2cb2cb),(1124,decPacked 64 0 0xd75d75d75d75d6daeba6796385f75b6554d34d3),(499,decPacked 64 0 0xd75d75b6bae99e58e17dd6d95d54d13cb249249),(6429,decPacked 64 0 0x6ad672145),(874,decPacked 64 0 0xd75d75d75d75b6dae99e58e17dd6d95d5451451),(1124,decPacked 64 0 0xd75d75d75d6db6ba6796385f75b6575533cf3cf),(375,decPacked 64 0 0xd75d75d75b6bae99e58e17dd6d95d54cf34d34d),(1124,decPacked 64 0 0xd75d75d75bedaeba679637dd75b6575513cd34d),(4994,decPacked 64 0 0x6bab18c07145),(250,decPacked 64 0 0xd75d75d75c6daeba6796385f75b6575513cf34d),(31586,decPacked 64 0 0x35ad03)] []
theorem base_lower_27 : GolombGapLowerBound 27 500 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_27) (by decide)

private def baseRoot_28 : CertTree := .dual 1009 [(16,decPacked 64 0 0x37df7df7bedb6ba6796385f75b65755344d2cb2cb),(13,decPacked 64 0 0x37df7df7defb6dae99e58e17dd6d95d54cf34d34d),(61,decPacked 64 0 0x6edeb4145),(2,decPacked 64 0 0x37df7defb6dae99e58e17dd6d95d54d13cb249249),(8,decPacked 64 0 0x37df7df7df7defbedae99e58e17dd6d95d5451451),(11,decPacked 64 0 0x37df7df7df7df7bedb6ba6796185f75b6554d34d3),(59,decPacked 64 0 0x6fbb39c87145),(5,decPacked 64 0 0x37df7df7df7bedb6ba6796385f75b6575513cf3cf),(314,decPacked 64 0 0x37bd83),(11,decPacked 64 0 0x37df7df7df7c6fb6dae99e585f7dd6d95d344f3cf),(1,decPacked 64 0 0x37df7df7df7df7c6fb6ba6796385f75b6575534d3)] []
theorem base_lower_28 : GolombGapLowerBound 28 542 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_28) (by decide)

private def baseRoot_29 : CertTree := .dual 9992 [(72,decPacked 64 0 0xe79e79e79e71befb6ba6796385f75b6575513cf3cf),(16,decPacked 64 0 0xe79e79c6fbedae99e58e17dd6d95d54d13cb249249),(48,decPacked 64 0 0xe79e79e79c6fbedae99e58e17dd6d95d54cf34d34d),(660,decPacked 64 0 0x72e6f6145),(64,decPacked 64 0 0xe79e79e79e79c71bedae99e58e17dd6d95d5451451),(161,decPacked 64 0 0xe79e79e71befb6ba6796385f75b65755344d2cb2cb),(596,decPacked 64 0 0x73cb5ad07145),(145,decPacked 64 0 0xe79e79e79e79e71befb6ba678e185f75b6554d34d3),(153,decPacked 64 0 0xe79e79e79d71befb6ba6796385f75b6575513cf34d),(3084,decPacked 64 0 0x39ce03)] []
theorem base_lower_29 : GolombGapLowerBound 29 585 :=
  golombGapLowerBound_of_checkTree emptySubLbs_valid (root := baseRoot_29) (by decide)

end LeapsInBounds.Proofs.GolombShiftedPolymatroid.BaselineDuals
