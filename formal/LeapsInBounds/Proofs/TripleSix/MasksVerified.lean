module
public import LeapsInBounds.Proofs.TripleSix.Move


@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000

set_option maxHeartbeats 0

theorem chunk_validMasks_0 : allTo (fun j => verifyMasks (0 + j)) 12 = true := by decide +kernel

theorem chunk_validMasks_12 : allTo (fun j => verifyMasks (12 + j)) 12 = true := by decide +kernel

theorem chunk_validMasks_24 : allTo (fun j => verifyMasks (24 + j)) 12 = true := by decide +kernel

theorem chunk_validMasks_36 : allTo (fun j => verifyMasks (36 + j)) 12 = true := by decide +kernel

theorem chunk_validMasks_48 : allTo (fun j => verifyMasks (48 + j)) 12 = true := by decide +kernel

theorem chunk_validMasks_60 : allTo (fun j => verifyMasks (60 + j)) 6 = true := by decide +kernel

theorem validMasks : MasksOK := by
  intro i hi
  by_cases h0 : i < 12
  · have h := allTo_ok chunk_validMasks_0 (show i - 0 < 12 by omega)
    rw [show 0 + (i - 0) = i by omega] at h
    exact h
  by_cases h12 : i < 24
  · have h := allTo_ok chunk_validMasks_12 (show i - 12 < 12 by omega)
    rw [show 12 + (i - 12) = i by omega] at h
    exact h
  by_cases h24 : i < 36
  · have h := allTo_ok chunk_validMasks_24 (show i - 24 < 12 by omega)
    rw [show 24 + (i - 24) = i by omega] at h
    exact h
  by_cases h36 : i < 48
  · have h := allTo_ok chunk_validMasks_36 (show i - 36 < 12 by omega)
    rw [show 36 + (i - 36) = i by omega] at h
    exact h
  by_cases h48 : i < 60
  · have h := allTo_ok chunk_validMasks_48 (show i - 48 < 12 by omega)
    rw [show 48 + (i - 48) = i by omega] at h
    exact h
  have h := allTo_ok chunk_validMasks_60 (show i - 60 < 6 by omega)
  rw [show 60 + (i - 60) = i by omega] at h
  exact h
