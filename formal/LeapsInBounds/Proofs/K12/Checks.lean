module

public import LeapsInBounds.Proofs.K12.Data
public import LeapsInBounds.Proofs.K12.Batches

@[expose] public section

namespace LeapsInBounds.KissingNumber.FixedRows

open PackedKissing

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem count : tail0.length = 841 := by decide +kernel
theorem lengths : tail0.all valid = true := by decide +kernel

private theorem pairs31 : tail31.Pairwise (fun a b => fits a b = true) := List.Pairwise.nil

private theorem chunk30 : batch fits group30 tail31 = true := by decide +kernel
private theorem pairs30 : tail30.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group30 tail31 chunk30 pairs31

private theorem chunk29 : batch fits group29 tail30 = true := by decide +kernel
private theorem pairs29 : tail29.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group29 tail30 chunk29 pairs30

private theorem chunk28 : batch fits group28 tail29 = true := by decide +kernel
private theorem pairs28 : tail28.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group28 tail29 chunk28 pairs29

private theorem chunk27 : batch fits group27 tail28 = true := by decide +kernel
private theorem pairs27 : tail27.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group27 tail28 chunk27 pairs28

private theorem chunk26 : batch fits group26 tail27 = true := by decide +kernel
private theorem pairs26 : tail26.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group26 tail27 chunk26 pairs27

private theorem chunk25 : batch fits group25 tail26 = true := by decide +kernel
private theorem pairs25 : tail25.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group25 tail26 chunk25 pairs26

private theorem chunk24 : batch fits group24 tail25 = true := by decide +kernel
private theorem pairs24 : tail24.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group24 tail25 chunk24 pairs25

private theorem chunk23 : batch fits group23 tail24 = true := by decide +kernel
private theorem pairs23 : tail23.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group23 tail24 chunk23 pairs24

private theorem chunk22 : batch fits group22 tail23 = true := by decide +kernel
private theorem pairs22 : tail22.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group22 tail23 chunk22 pairs23

private theorem chunk21 : batch fits group21 tail22 = true := by decide +kernel
private theorem pairs21 : tail21.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group21 tail22 chunk21 pairs22

private theorem chunk20 : batch fits group20 tail21 = true := by decide +kernel
private theorem pairs20 : tail20.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group20 tail21 chunk20 pairs21

private theorem chunk19 : batch fits group19 tail20 = true := by decide +kernel
private theorem pairs19 : tail19.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group19 tail20 chunk19 pairs20

private theorem chunk18 : batch fits group18 tail19 = true := by decide +kernel
private theorem pairs18 : tail18.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group18 tail19 chunk18 pairs19

private theorem chunk17 : batch fits group17 tail18 = true := by decide +kernel
private theorem pairs17 : tail17.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group17 tail18 chunk17 pairs18

private theorem chunk16 : batch fits group16 tail17 = true := by decide +kernel
private theorem pairs16 : tail16.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group16 tail17 chunk16 pairs17

private theorem chunk15 : batch fits group15 tail16 = true := by decide +kernel
private theorem pairs15 : tail15.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group15 tail16 chunk15 pairs16

private theorem chunk14 : batch fits group14 tail15 = true := by decide +kernel
private theorem pairs14 : tail14.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group14 tail15 chunk14 pairs15

private theorem chunk13 : batch fits group13 tail14 = true := by decide +kernel
private theorem pairs13 : tail13.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group13 tail14 chunk13 pairs14

private theorem chunk12 : batch fits group12 tail13 = true := by decide +kernel
private theorem pairs12 : tail12.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group12 tail13 chunk12 pairs13

private theorem chunk11 : batch fits group11 tail12 = true := by decide +kernel
private theorem pairs11 : tail11.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group11 tail12 chunk11 pairs12

private theorem chunk10 : batch fits group10 tail11 = true := by decide +kernel
private theorem pairs10 : tail10.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group10 tail11 chunk10 pairs11

private theorem chunk9 : batch fits group9 tail10 = true := by decide +kernel
private theorem pairs9 : tail9.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group9 tail10 chunk9 pairs10

private theorem chunk8 : batch fits group8 tail9 = true := by decide +kernel
private theorem pairs8 : tail8.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group8 tail9 chunk8 pairs9

private theorem chunk7 : batch fits group7 tail8 = true := by decide +kernel
private theorem pairs7 : tail7.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group7 tail8 chunk7 pairs8

private theorem chunk6 : batch fits group6 tail7 = true := by decide +kernel
private theorem pairs6 : tail6.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group6 tail7 chunk6 pairs7

private theorem chunk5 : batch fits group5 tail6 = true := by decide +kernel
private theorem pairs5 : tail5.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group5 tail6 chunk5 pairs6

private theorem chunk4 : batch fits group4 tail5 = true := by decide +kernel
private theorem pairs4 : tail4.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group4 tail5 chunk4 pairs5

private theorem chunk3 : batch fits group3 tail4 = true := by decide +kernel
private theorem pairs3 : tail3.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group3 tail4 chunk3 pairs4

private theorem chunk2 : batch fits group2 tail3 = true := by decide +kernel
private theorem pairs2 : tail2.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group2 tail3 chunk2 pairs3

private theorem chunk1 : batch fits group1 tail2 = true := by decide +kernel
private theorem pairs1 : tail1.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group1 tail2 chunk1 pairs2

private theorem chunk0 : batch fits group0 tail1 = true := by decide +kernel
theorem pairs0 : tail0.Pairwise (fun a b => fits a b = true) :=
  batch_sound fits group0 tail1 chunk0 pairs1

end LeapsInBounds.KissingNumber.FixedRows
