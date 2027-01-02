module
public import LeapsInBounds.Proofs.TripleSix.Match


@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000

set_option maxHeartbeats 0

theorem chunk_validTags_0 : allTo (fun j => checkMarks (0 + j)) 9 = true := by decide +kernel

theorem chunk_validTags_9 : allTo (fun j => checkMarks (9 + j)) 9 = true := by decide +kernel

theorem chunk_validTags_18 : allTo (fun j => checkMarks (18 + j)) 9 = true := by decide +kernel

theorem chunk_validTags_27 : allTo (fun j => checkMarks (27 + j)) 9 = true := by decide +kernel

theorem chunk_validTags_36 : allTo (fun j => checkMarks (36 + j)) 9 = true := by decide +kernel

theorem chunk_validTags_45 : allTo (fun j => checkMarks (45 + j)) 9 = true := by decide +kernel

theorem chunk_validTags_54 : allTo (fun j => checkMarks (54 + j)) 9 = true := by decide +kernel

theorem chunk_validTags_63 : allTo (fun j => checkMarks (63 + j)) 9 = true := by decide +kernel

theorem chunk_validTags_72 : allTo (fun j => checkMarks (72 + j)) 9 = true := by decide +kernel

theorem chunk_validTags_81 : allTo (fun j => checkMarks (81 + j)) 9 = true := by decide +kernel

theorem chunk_validTags_90 : allTo (fun j => checkMarks (90 + j)) 9 = true := by decide +kernel

theorem chunk_validTags_99 : allTo (fun j => checkMarks (99 + j)) 8 = true := by decide +kernel

theorem validTags : AllMarked := by
  intro i hi
  by_cases h0 : i < 9
  · have h := allTo_ok chunk_validTags_0 (show i - 0 < 9 by omega)
    rw [show 0 + (i - 0) = i by omega] at h
    exact h
  by_cases h9 : i < 18
  · have h := allTo_ok chunk_validTags_9 (show i - 9 < 9 by omega)
    rw [show 9 + (i - 9) = i by omega] at h
    exact h
  by_cases h18 : i < 27
  · have h := allTo_ok chunk_validTags_18 (show i - 18 < 9 by omega)
    rw [show 18 + (i - 18) = i by omega] at h
    exact h
  by_cases h27 : i < 36
  · have h := allTo_ok chunk_validTags_27 (show i - 27 < 9 by omega)
    rw [show 27 + (i - 27) = i by omega] at h
    exact h
  by_cases h36 : i < 45
  · have h := allTo_ok chunk_validTags_36 (show i - 36 < 9 by omega)
    rw [show 36 + (i - 36) = i by omega] at h
    exact h
  by_cases h45 : i < 54
  · have h := allTo_ok chunk_validTags_45 (show i - 45 < 9 by omega)
    rw [show 45 + (i - 45) = i by omega] at h
    exact h
  by_cases h54 : i < 63
  · have h := allTo_ok chunk_validTags_54 (show i - 54 < 9 by omega)
    rw [show 54 + (i - 54) = i by omega] at h
    exact h
  by_cases h63 : i < 72
  · have h := allTo_ok chunk_validTags_63 (show i - 63 < 9 by omega)
    rw [show 63 + (i - 63) = i by omega] at h
    exact h
  by_cases h72 : i < 81
  · have h := allTo_ok chunk_validTags_72 (show i - 72 < 9 by omega)
    rw [show 72 + (i - 72) = i by omega] at h
    exact h
  by_cases h81 : i < 90
  · have h := allTo_ok chunk_validTags_81 (show i - 81 < 9 by omega)
    rw [show 81 + (i - 81) = i by omega] at h
    exact h
  by_cases h90 : i < 99
  · have h := allTo_ok chunk_validTags_90 (show i - 90 < 9 by omega)
    rw [show 90 + (i - 90) = i by omega] at h
    exact h
  have h := allTo_ok chunk_validTags_99 (show i - 99 < 8 by omega)
  rw [show 99 + (i - 99) = i by omega] at h
  exact h
