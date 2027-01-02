module
public import LeapsInBounds.Proofs.TripleSix.Tally


@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000

set_option maxHeartbeats 0

theorem chunk_validTallies_0 : allTo (fun j => safe (0 + j)) 6 = true := by decide +kernel

theorem chunk_validTallies_6 : allTo (fun j => safe (6 + j)) 6 = true := by decide +kernel

theorem chunk_validTallies_12 : allTo (fun j => safe (12 + j)) 6 = true := by decide +kernel

theorem chunk_validTallies_18 : allTo (fun j => safe (18 + j)) 6 = true := by decide +kernel

theorem chunk_validTallies_24 : allTo (fun j => safe (24 + j)) 6 = true := by decide +kernel

theorem chunk_validTallies_30 : allTo (fun j => safe (30 + j)) 6 = true := by decide +kernel

theorem chunk_validTallies_36 : allTo (fun j => safe (36 + j)) 6 = true := by decide +kernel

theorem chunk_validTallies_42 : allTo (fun j => safe (42 + j)) 6 = true := by decide +kernel

theorem chunk_validTallies_48 : allTo (fun j => safe (48 + j)) 6 = true := by decide +kernel

theorem chunk_validTallies_54 : allTo (fun j => safe (54 + j)) 6 = true := by decide +kernel

theorem chunk_validTallies_60 : allTo (fun j => safe (60 + j)) 6 = true := by decide +kernel

theorem validTallies : CountsOK := by
  intro i hi
  by_cases h0 : i < 6
  · have h := allTo_ok chunk_validTallies_0 (show i - 0 < 6 by omega)
    rw [show 0 + (i - 0) = i by omega] at h
    exact h
  by_cases h6 : i < 12
  · have h := allTo_ok chunk_validTallies_6 (show i - 6 < 6 by omega)
    rw [show 6 + (i - 6) = i by omega] at h
    exact h
  by_cases h12 : i < 18
  · have h := allTo_ok chunk_validTallies_12 (show i - 12 < 6 by omega)
    rw [show 12 + (i - 12) = i by omega] at h
    exact h
  by_cases h18 : i < 24
  · have h := allTo_ok chunk_validTallies_18 (show i - 18 < 6 by omega)
    rw [show 18 + (i - 18) = i by omega] at h
    exact h
  by_cases h24 : i < 30
  · have h := allTo_ok chunk_validTallies_24 (show i - 24 < 6 by omega)
    rw [show 24 + (i - 24) = i by omega] at h
    exact h
  by_cases h30 : i < 36
  · have h := allTo_ok chunk_validTallies_30 (show i - 30 < 6 by omega)
    rw [show 30 + (i - 30) = i by omega] at h
    exact h
  by_cases h36 : i < 42
  · have h := allTo_ok chunk_validTallies_36 (show i - 36 < 6 by omega)
    rw [show 36 + (i - 36) = i by omega] at h
    exact h
  by_cases h42 : i < 48
  · have h := allTo_ok chunk_validTallies_42 (show i - 42 < 6 by omega)
    rw [show 42 + (i - 42) = i by omega] at h
    exact h
  by_cases h48 : i < 54
  · have h := allTo_ok chunk_validTallies_48 (show i - 48 < 6 by omega)
    rw [show 48 + (i - 48) = i by omega] at h
    exact h
  by_cases h54 : i < 60
  · have h := allTo_ok chunk_validTallies_54 (show i - 54 < 6 by omega)
    rw [show 54 + (i - 54) = i by omega] at h
    exact h
  have h := allTo_ok chunk_validTallies_60 (show i - 60 < 6 by omega)
  rw [show 60 + (i - 60) = i by omega] at h
  exact h
