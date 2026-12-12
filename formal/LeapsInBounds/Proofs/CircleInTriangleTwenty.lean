import LeapsInBounds.Proofs.CircleInTriangleTwentyBase
import Lean

/-!
# Excluding every smaller triangle for twenty disks

The companion file supplies the geometry, arithmetic and coverage lemmas.
The code here assembles ordinary Lean declarations from three tables of
natural numbers. It uses no files at elaboration time. The kernel checks all
1,221 weighted cancellations, 42 exclusion trees and the complete case split.

Prepared by OpenAI Codex for Leaps in Bounds.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

namespace T20

theorem p0_1 (m : Model) (li : 0 ∉ m.absent) (lj : 1 ∉ m.absent) :
    Good m.x (turn 2 6) true ∧ (Good m.x (dom 3 6) true ∨ Good m.x (dom 5 2) true) :=
  m.uprightPair 0 1 2 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p0_5 (m : Model) (li : 0 ∉ m.absent) (lj : 5 ∉ m.absent) :
    Good m.x (turn 1 18) true ∧ (Good m.x (dom 3 18) true ∨ Good m.x (dom 16 1) true) :=
  m.uprightPair 0 5 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p0_15 (m : Model) (li : 0 ∉ m.absent) (lj : 15 ∉ m.absent) :
    Good m.x (edge 3 48) true ∧ (Good m.x (cut 3 48 1 46) true ∨ Good m.x (cut 3 48 2 47) true) :=
  m.edgePair 0 15 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p1_2 (m : Model) (li : 1 ∉ m.absent) (lj : 2 ∉ m.absent) :
    Good m.x (turn 5 9) true ∧ (Good m.x (dom 6 9) true ∨ Good m.x (dom 8 5) true) :=
  m.uprightPair 1 2 2 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p1_5 (m : Model) (li : 1 ∉ m.absent) (lj : 5 ∉ m.absent) :
    Good m.x (turn 4 17) true ∧ (Good m.x (dom 5 17) true ∨ Good m.x (dom 16 4) true) :=
  m.uprightPair 1 5 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p1_6 (m : Model) (li : 1 ∉ m.absent) (lj : 6 ∉ m.absent) :
    Good m.x (turn 4 21) true ∧ (Good m.x (dom 6 21) true ∨ Good m.x (dom 19 4) true) :=
  m.uprightPair 1 6 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p1_15 (m : Model) (li : 1 ∉ m.absent) (lj : 15 ∉ m.absent) :
    Good m.x (edge 5 47) true ∧ (Good m.x (cut 5 47 4 46) true ∨ Good m.x (cut 5 47 6 48) true) :=
  m.edgePair 1 15 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p1_16 (m : Model) (li : 1 ∉ m.absent) (lj : 16 ∉ m.absent) :
    Good m.x (edge 6 51) true ∧ (Good m.x (cut 6 51 4 49) true ∨ Good m.x (cut 6 51 5 50) true) :=
  m.edgePair 1 16 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p1_19 (m : Model) (li : 1 ∉ m.absent) (lj : 19 ∉ m.absent) :
    Good m.x (turn 4 58) true :=
  m.vertexPair 1 19 1 2 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p2_3 (m : Model) (li : 2 ∉ m.absent) (lj : 3 ∉ m.absent) :
    Good m.x (turn 8 12) true ∧ (Good m.x (dom 9 12) true ∨ Good m.x (dom 11 8) true) :=
  m.uprightPair 2 3 2 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p2_6 (m : Model) (li : 2 ∉ m.absent) (lj : 6 ∉ m.absent) :
    Good m.x (turn 7 20) true ∧ (Good m.x (dom 8 20) true ∨ Good m.x (dom 19 7) true) :=
  m.uprightPair 2 6 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p2_7 (m : Model) (li : 2 ∉ m.absent) (lj : 7 ∉ m.absent) :
    Good m.x (turn 7 24) true ∧ (Good m.x (dom 9 24) true ∨ Good m.x (dom 22 7) true) :=
  m.uprightPair 2 7 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p2_16 (m : Model) (li : 2 ∉ m.absent) (lj : 16 ∉ m.absent) :
    Good m.x (edge 8 50) true ∧ (Good m.x (cut 8 50 7 49) true ∨ Good m.x (cut 8 50 9 51) true) :=
  m.edgePair 2 16 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p2_17 (m : Model) (li : 2 ∉ m.absent) (lj : 17 ∉ m.absent) :
    Good m.x (edge 9 54) true ∧ (Good m.x (cut 9 54 7 52) true ∨ Good m.x (cut 9 54 8 53) true) :=
  m.edgePair 2 17 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p2_20 (m : Model) (li : 2 ∉ m.absent) (lj : 20 ∉ m.absent) :
    Good m.x (turn 7 61) true :=
  m.vertexPair 2 20 1 2 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p3_4 (m : Model) (li : 3 ∉ m.absent) (lj : 4 ∉ m.absent) :
    Good m.x (turn 11 15) true ∧ (Good m.x (dom 12 15) true ∨ Good m.x (dom 14 11) true) :=
  m.uprightPair 3 4 2 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p3_7 (m : Model) (li : 3 ∉ m.absent) (lj : 7 ∉ m.absent) :
    Good m.x (turn 10 23) true ∧ (Good m.x (dom 11 23) true ∨ Good m.x (dom 22 10) true) :=
  m.uprightPair 3 7 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p3_8 (m : Model) (li : 3 ∉ m.absent) (lj : 8 ∉ m.absent) :
    Good m.x (turn 10 27) true ∧ (Good m.x (dom 12 27) true ∨ Good m.x (dom 25 10) true) :=
  m.uprightPair 3 8 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p3_17 (m : Model) (li : 3 ∉ m.absent) (lj : 17 ∉ m.absent) :
    Good m.x (edge 11 53) true ∧ (Good m.x (cut 11 53 10 52) true ∨ Good m.x (cut 11 53 12 54) true) :=
  m.edgePair 3 17 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p3_18 (m : Model) (li : 3 ∉ m.absent) (lj : 18 ∉ m.absent) :
    Good m.x (edge 12 57) true ∧ (Good m.x (cut 12 57 10 55) true ∨ Good m.x (cut 12 57 11 56) true) :=
  m.edgePair 3 18 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p3_21 (m : Model) (li : 3 ∉ m.absent) (lj : 21 ∉ m.absent) :
    Good m.x (turn 10 64) true :=
  m.vertexPair 3 21 1 2 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p4_8 (m : Model) (li : 4 ∉ m.absent) (lj : 8 ∉ m.absent) :
    Good m.x (turn 13 26) true ∧ (Good m.x (dom 14 26) true ∨ Good m.x (dom 25 13) true) :=
  m.uprightPair 4 8 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p4_18 (m : Model) (li : 4 ∉ m.absent) (lj : 18 ∉ m.absent) :
    Good m.x (edge 14 56) true ∧ (Good m.x (cut 14 56 13 55) true ∨ Good m.x (cut 14 56 15 57) true) :=
  m.edgePair 4 18 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p5_6 (m : Model) (li : 5 ∉ m.absent) (lj : 6 ∉ m.absent) :
    Good m.x (turn 17 21) true ∧ (Good m.x (dom 18 21) true ∨ Good m.x (dom 20 17) true) :=
  m.uprightPair 5 6 2 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p5_9 (m : Model) (li : 5 ∉ m.absent) (lj : 9 ∉ m.absent) :
    Good m.x (turn 16 30) true ∧ (Good m.x (dom 18 30) true ∨ Good m.x (dom 28 16) true) :=
  m.uprightPair 5 9 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p5_15 (m : Model) (li : 5 ∉ m.absent) (lj : 15 ∉ m.absent) :
    Good m.x (edge 16 46) true ∧ (Good m.x (cut 16 46 17 47) true ∨ Good m.x (cut 16 46 18 48) true) :=
  m.edgePair 5 15 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p5_16 (m : Model) (li : 5 ∉ m.absent) (lj : 16 ∉ m.absent) :
    Good m.x (turn 17 50) true :=
  m.vertexPair 5 16 0 2 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p5_19 (m : Model) (li : 5 ∉ m.absent) (lj : 19 ∉ m.absent) :
    Good m.x (edge 18 60) true ∧ (Good m.x (cut 18 60 16 58) true ∨ Good m.x (cut 18 60 17 59) true) :=
  m.edgePair 5 19 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p6_7 (m : Model) (li : 6 ∉ m.absent) (lj : 7 ∉ m.absent) :
    Good m.x (turn 20 24) true ∧ (Good m.x (dom 21 24) true ∨ Good m.x (dom 23 20) true) :=
  m.uprightPair 6 7 2 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p6_9 (m : Model) (li : 6 ∉ m.absent) (lj : 9 ∉ m.absent) :
    Good m.x (turn 19 29) true ∧ (Good m.x (dom 20 29) true ∨ Good m.x (dom 28 19) true) :=
  m.uprightPair 6 9 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p6_10 (m : Model) (li : 6 ∉ m.absent) (lj : 10 ∉ m.absent) :
    Good m.x (turn 19 33) true ∧ (Good m.x (dom 21 33) true ∨ Good m.x (dom 31 19) true) :=
  m.uprightPair 6 10 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p6_15 (m : Model) (li : 6 ∉ m.absent) (lj : 15 ∉ m.absent) :
    Good m.x (turn 21 48) true :=
  m.vertexPair 6 15 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p6_16 (m : Model) (li : 6 ∉ m.absent) (lj : 16 ∉ m.absent) :
    Good m.x (edge 19 49) true ∧ (Good m.x (cut 19 49 20 50) true ∨ Good m.x (cut 19 49 21 51) true) :=
  m.edgePair 6 16 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p6_17 (m : Model) (li : 6 ∉ m.absent) (lj : 17 ∉ m.absent) :
    Good m.x (turn 20 53) true :=
  m.vertexPair 6 17 0 2 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p6_19 (m : Model) (li : 6 ∉ m.absent) (lj : 19 ∉ m.absent) :
    Good m.x (edge 20 59) true ∧ (Good m.x (cut 20 59 19 58) true ∨ Good m.x (cut 20 59 21 60) true) :=
  m.edgePair 6 19 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p6_20 (m : Model) (li : 6 ∉ m.absent) (lj : 20 ∉ m.absent) :
    Good m.x (edge 21 63) true ∧ (Good m.x (cut 21 63 19 61) true ∨ Good m.x (cut 21 63 20 62) true) :=
  m.edgePair 6 20 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p6_22 (m : Model) (li : 6 ∉ m.absent) (lj : 22 ∉ m.absent) :
    Good m.x (turn 19 67) true :=
  m.vertexPair 6 22 1 2 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p7_8 (m : Model) (li : 7 ∉ m.absent) (lj : 8 ∉ m.absent) :
    Good m.x (turn 23 27) true ∧ (Good m.x (dom 24 27) true ∨ Good m.x (dom 26 23) true) :=
  m.uprightPair 7 8 2 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p7_10 (m : Model) (li : 7 ∉ m.absent) (lj : 10 ∉ m.absent) :
    Good m.x (turn 22 32) true ∧ (Good m.x (dom 23 32) true ∨ Good m.x (dom 31 22) true) :=
  m.uprightPair 7 10 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p7_11 (m : Model) (li : 7 ∉ m.absent) (lj : 11 ∉ m.absent) :
    Good m.x (turn 22 36) true ∧ (Good m.x (dom 24 36) true ∨ Good m.x (dom 34 22) true) :=
  m.uprightPair 7 11 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p7_16 (m : Model) (li : 7 ∉ m.absent) (lj : 16 ∉ m.absent) :
    Good m.x (turn 24 51) true :=
  m.vertexPair 7 16 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p7_17 (m : Model) (li : 7 ∉ m.absent) (lj : 17 ∉ m.absent) :
    Good m.x (edge 22 52) true ∧ (Good m.x (cut 22 52 23 53) true ∨ Good m.x (cut 22 52 24 54) true) :=
  m.edgePair 7 17 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p7_18 (m : Model) (li : 7 ∉ m.absent) (lj : 18 ∉ m.absent) :
    Good m.x (turn 23 56) true :=
  m.vertexPair 7 18 0 2 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p7_20 (m : Model) (li : 7 ∉ m.absent) (lj : 20 ∉ m.absent) :
    Good m.x (edge 23 62) true ∧ (Good m.x (cut 23 62 22 61) true ∨ Good m.x (cut 23 62 24 63) true) :=
  m.edgePair 7 20 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p7_21 (m : Model) (li : 7 ∉ m.absent) (lj : 21 ∉ m.absent) :
    Good m.x (edge 24 66) true ∧ (Good m.x (cut 24 66 22 64) true ∨ Good m.x (cut 24 66 23 65) true) :=
  m.edgePair 7 21 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p7_23 (m : Model) (li : 7 ∉ m.absent) (lj : 23 ∉ m.absent) :
    Good m.x (turn 22 70) true :=
  m.vertexPair 7 23 1 2 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p8_11 (m : Model) (li : 8 ∉ m.absent) (lj : 11 ∉ m.absent) :
    Good m.x (turn 25 35) true ∧ (Good m.x (dom 26 35) true ∨ Good m.x (dom 34 25) true) :=
  m.uprightPair 8 11 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p8_17 (m : Model) (li : 8 ∉ m.absent) (lj : 17 ∉ m.absent) :
    Good m.x (turn 27 54) true :=
  m.vertexPair 8 17 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p8_18 (m : Model) (li : 8 ∉ m.absent) (lj : 18 ∉ m.absent) :
    Good m.x (edge 25 55) true ∧ (Good m.x (cut 25 55 26 56) true ∨ Good m.x (cut 25 55 27 57) true) :=
  m.edgePair 8 18 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p8_21 (m : Model) (li : 8 ∉ m.absent) (lj : 21 ∉ m.absent) :
    Good m.x (edge 26 65) true ∧ (Good m.x (cut 26 65 25 64) true ∨ Good m.x (cut 26 65 27 66) true) :=
  m.edgePair 8 21 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p9_10 (m : Model) (li : 9 ∉ m.absent) (lj : 10 ∉ m.absent) :
    Good m.x (turn 29 33) true ∧ (Good m.x (dom 30 33) true ∨ Good m.x (dom 32 29) true) :=
  m.uprightPair 9 10 2 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p9_12 (m : Model) (li : 9 ∉ m.absent) (lj : 12 ∉ m.absent) :
    Good m.x (turn 28 39) true ∧ (Good m.x (dom 30 39) true ∨ Good m.x (dom 37 28) true) :=
  m.uprightPair 9 12 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p9_19 (m : Model) (li : 9 ∉ m.absent) (lj : 19 ∉ m.absent) :
    Good m.x (edge 28 58) true ∧ (Good m.x (cut 28 58 29 59) true ∨ Good m.x (cut 28 58 30 60) true) :=
  m.edgePair 9 19 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p9_20 (m : Model) (li : 9 ∉ m.absent) (lj : 20 ∉ m.absent) :
    Good m.x (turn 29 62) true :=
  m.vertexPair 9 20 0 2 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p9_22 (m : Model) (li : 9 ∉ m.absent) (lj : 22 ∉ m.absent) :
    Good m.x (edge 30 69) true ∧ (Good m.x (cut 30 69 28 67) true ∨ Good m.x (cut 30 69 29 68) true) :=
  m.edgePair 9 22 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p10_11 (m : Model) (li : 10 ∉ m.absent) (lj : 11 ∉ m.absent) :
    Good m.x (turn 32 36) true ∧ (Good m.x (dom 33 36) true ∨ Good m.x (dom 35 32) true) :=
  m.uprightPair 10 11 2 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p10_12 (m : Model) (li : 10 ∉ m.absent) (lj : 12 ∉ m.absent) :
    Good m.x (turn 31 38) true ∧ (Good m.x (dom 32 38) true ∨ Good m.x (dom 37 31) true) :=
  m.uprightPair 10 12 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p10_13 (m : Model) (li : 10 ∉ m.absent) (lj : 13 ∉ m.absent) :
    Good m.x (turn 31 42) true ∧ (Good m.x (dom 33 42) true ∨ Good m.x (dom 40 31) true) :=
  m.uprightPair 10 13 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p10_19 (m : Model) (li : 10 ∉ m.absent) (lj : 19 ∉ m.absent) :
    Good m.x (turn 33 60) true :=
  m.vertexPair 10 19 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p10_20 (m : Model) (li : 10 ∉ m.absent) (lj : 20 ∉ m.absent) :
    Good m.x (edge 31 61) true ∧ (Good m.x (cut 31 61 32 62) true ∨ Good m.x (cut 31 61 33 63) true) :=
  m.edgePair 10 20 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p10_21 (m : Model) (li : 10 ∉ m.absent) (lj : 21 ∉ m.absent) :
    Good m.x (turn 32 65) true :=
  m.vertexPair 10 21 0 2 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p10_22 (m : Model) (li : 10 ∉ m.absent) (lj : 22 ∉ m.absent) :
    Good m.x (edge 32 68) true ∧ (Good m.x (cut 32 68 31 67) true ∨ Good m.x (cut 32 68 33 69) true) :=
  m.edgePair 10 22 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p10_23 (m : Model) (li : 10 ∉ m.absent) (lj : 23 ∉ m.absent) :
    Good m.x (edge 33 72) true ∧ (Good m.x (cut 33 72 31 70) true ∨ Good m.x (cut 33 72 32 71) true) :=
  m.edgePair 10 23 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p10_24 (m : Model) (li : 10 ∉ m.absent) (lj : 24 ∉ m.absent) :
    Good m.x (turn 31 73) true :=
  m.vertexPair 10 24 1 2 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p11_13 (m : Model) (li : 11 ∉ m.absent) (lj : 13 ∉ m.absent) :
    Good m.x (turn 34 41) true ∧ (Good m.x (dom 35 41) true ∨ Good m.x (dom 40 34) true) :=
  m.uprightPair 11 13 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p11_20 (m : Model) (li : 11 ∉ m.absent) (lj : 20 ∉ m.absent) :
    Good m.x (turn 36 63) true :=
  m.vertexPair 11 20 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p11_21 (m : Model) (li : 11 ∉ m.absent) (lj : 21 ∉ m.absent) :
    Good m.x (edge 34 64) true ∧ (Good m.x (cut 34 64 35 65) true ∨ Good m.x (cut 34 64 36 66) true) :=
  m.edgePair 11 21 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p11_23 (m : Model) (li : 11 ∉ m.absent) (lj : 23 ∉ m.absent) :
    Good m.x (edge 35 71) true ∧ (Good m.x (cut 35 71 34 70) true ∨ Good m.x (cut 35 71 36 72) true) :=
  m.edgePair 11 23 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p12_13 (m : Model) (li : 12 ∉ m.absent) (lj : 13 ∉ m.absent) :
    Good m.x (turn 38 42) true ∧ (Good m.x (dom 39 42) true ∨ Good m.x (dom 41 38) true) :=
  m.uprightPair 12 13 2 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p12_14 (m : Model) (li : 12 ∉ m.absent) (lj : 14 ∉ m.absent) :
    Good m.x (turn 37 45) true ∧ (Good m.x (dom 39 45) true ∨ Good m.x (dom 43 37) true) :=
  m.uprightPair 12 14 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p12_22 (m : Model) (li : 12 ∉ m.absent) (lj : 22 ∉ m.absent) :
    Good m.x (edge 37 67) true ∧ (Good m.x (cut 37 67 38 68) true ∨ Good m.x (cut 37 67 39 69) true) :=
  m.edgePair 12 22 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p12_23 (m : Model) (li : 12 ∉ m.absent) (lj : 23 ∉ m.absent) :
    Good m.x (turn 38 71) true :=
  m.vertexPair 12 23 0 2 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p12_24 (m : Model) (li : 12 ∉ m.absent) (lj : 24 ∉ m.absent) :
    Good m.x (edge 39 75) true ∧ (Good m.x (cut 39 75 37 73) true ∨ Good m.x (cut 39 75 38 74) true) :=
  m.edgePair 12 24 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p13_14 (m : Model) (li : 13 ∉ m.absent) (lj : 14 ∉ m.absent) :
    Good m.x (turn 40 44) true ∧ (Good m.x (dom 41 44) true ∨ Good m.x (dom 43 40) true) :=
  m.uprightPair 13 14 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p13_22 (m : Model) (li : 13 ∉ m.absent) (lj : 22 ∉ m.absent) :
    Good m.x (turn 42 69) true :=
  m.vertexPair 13 22 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p13_23 (m : Model) (li : 13 ∉ m.absent) (lj : 23 ∉ m.absent) :
    Good m.x (edge 40 70) true ∧ (Good m.x (cut 40 70 41 71) true ∨ Good m.x (cut 40 70 42 72) true) :=
  m.edgePair 13 23 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p13_24 (m : Model) (li : 13 ∉ m.absent) (lj : 24 ∉ m.absent) :
    Good m.x (edge 41 74) true ∧ (Good m.x (cut 41 74 40 73) true ∨ Good m.x (cut 41 74 42 75) true) :=
  m.edgePair 13 24 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p14_24 (m : Model) (li : 14 ∉ m.absent) (lj : 24 ∉ m.absent) :
    Good m.x (edge 43 73) true ∧ (Good m.x (cut 43 73 44 74) true ∨ Good m.x (cut 43 73 45 75) true) :=
  m.edgePair 14 24 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p15_16 (m : Model) (li : 15 ∉ m.absent) (lj : 16 ∉ m.absent) :
    Good m.x (turn 48 50) true ∧ (Good m.x (dom 51 48) true ∨ Good m.x (dom 47 50) true) :=
  m.invertedPair 15 16 2 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p15_19 (m : Model) (li : 15 ∉ m.absent) (lj : 19 ∉ m.absent) :
    Good m.x (turn 48 58) true ∧ (Good m.x (dom 60 48) true ∨ Good m.x (dom 46 58) true) :=
  m.invertedPair 15 19 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p16_17 (m : Model) (li : 16 ∉ m.absent) (lj : 17 ∉ m.absent) :
    Good m.x (turn 51 53) true ∧ (Good m.x (dom 54 51) true ∨ Good m.x (dom 50 53) true) :=
  m.invertedPair 16 17 2 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p16_19 (m : Model) (li : 16 ∉ m.absent) (lj : 19 ∉ m.absent) :
    Good m.x (turn 50 58) true ∧ (Good m.x (dom 59 50) true ∨ Good m.x (dom 49 58) true) :=
  m.invertedPair 16 19 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p16_20 (m : Model) (li : 16 ∉ m.absent) (lj : 20 ∉ m.absent) :
    Good m.x (turn 51 61) true ∧ (Good m.x (dom 63 51) true ∨ Good m.x (dom 49 61) true) :=
  m.invertedPair 16 20 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p17_18 (m : Model) (li : 17 ∉ m.absent) (lj : 18 ∉ m.absent) :
    Good m.x (turn 54 56) true ∧ (Good m.x (dom 57 54) true ∨ Good m.x (dom 53 56) true) :=
  m.invertedPair 17 18 2 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p17_20 (m : Model) (li : 17 ∉ m.absent) (lj : 20 ∉ m.absent) :
    Good m.x (turn 53 61) true ∧ (Good m.x (dom 62 53) true ∨ Good m.x (dom 52 61) true) :=
  m.invertedPair 17 20 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p17_21 (m : Model) (li : 17 ∉ m.absent) (lj : 21 ∉ m.absent) :
    Good m.x (turn 54 64) true ∧ (Good m.x (dom 66 54) true ∨ Good m.x (dom 52 64) true) :=
  m.invertedPair 17 21 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p18_21 (m : Model) (li : 18 ∉ m.absent) (lj : 21 ∉ m.absent) :
    Good m.x (turn 56 64) true ∧ (Good m.x (dom 65 56) true ∨ Good m.x (dom 55 64) true) :=
  m.invertedPair 18 21 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p19_20 (m : Model) (li : 19 ∉ m.absent) (lj : 20 ∉ m.absent) :
    Good m.x (turn 60 62) true ∧ (Good m.x (dom 63 60) true ∨ Good m.x (dom 59 62) true) :=
  m.invertedPair 19 20 2 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p19_22 (m : Model) (li : 19 ∉ m.absent) (lj : 22 ∉ m.absent) :
    Good m.x (turn 60 67) true ∧ (Good m.x (dom 69 60) true ∨ Good m.x (dom 58 67) true) :=
  m.invertedPair 19 22 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p20_21 (m : Model) (li : 20 ∉ m.absent) (lj : 21 ∉ m.absent) :
    Good m.x (turn 63 65) true ∧ (Good m.x (dom 66 63) true ∨ Good m.x (dom 62 65) true) :=
  m.invertedPair 20 21 2 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p20_22 (m : Model) (li : 20 ∉ m.absent) (lj : 22 ∉ m.absent) :
    Good m.x (turn 62 67) true ∧ (Good m.x (dom 68 62) true ∨ Good m.x (dom 61 67) true) :=
  m.invertedPair 20 22 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p20_23 (m : Model) (li : 20 ∉ m.absent) (lj : 23 ∉ m.absent) :
    Good m.x (turn 63 70) true ∧ (Good m.x (dom 72 63) true ∨ Good m.x (dom 61 70) true) :=
  m.invertedPair 20 23 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p21_23 (m : Model) (li : 21 ∉ m.absent) (lj : 23 ∉ m.absent) :
    Good m.x (turn 65 70) true ∧ (Good m.x (dom 71 65) true ∨ Good m.x (dom 64 70) true) :=
  m.invertedPair 21 23 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p22_23 (m : Model) (li : 22 ∉ m.absent) (lj : 23 ∉ m.absent) :
    Good m.x (turn 69 71) true ∧ (Good m.x (dom 72 69) true ∨ Good m.x (dom 68 71) true) :=
  m.invertedPair 22 23 2 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p22_24 (m : Model) (li : 22 ∉ m.absent) (lj : 24 ∉ m.absent) :
    Good m.x (turn 69 73) true ∧ (Good m.x (dom 75 69) true ∨ Good m.x (dom 67 73) true) :=
  m.invertedPair 22 24 2 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem p23_24 (m : Model) (li : 23 ∉ m.absent) (lj : 24 ∉ m.absent) :
    Good m.x (turn 71 73) true ∧ (Good m.x (dom 74 71) true ∨ Good m.x (dom 70 73) true) :=
  m.invertedPair 23 24 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) li lj

theorem hitRule (m : Model) (s : ℕ)
    (f : (∀ i : ℕ, i < 25 → s.testBit i = true → i ∉ m.absent) → False) :
    Hit m.absent s := by
  by_contra hn
  exact f (fun i hi hs ha => hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hs⟩, ha⟩)

theorem acc {x : ℕ → ℝ} {z t : Row} {s : Bool} (k : ℕ)
    (hz : Good x z s) (ht : Good x t true) : Good x (combine (k+1) z t) true :=
  step (k+1) (Nat.succ_pos k) hz ht

theorem t1 (m : Model) : Good m.x (invtotal 1 2 3) false :=
  invtotal_ok 1 2 3 (by decide) (by decide) (by decide) (m.x_sum 0 (by decide))

theorem t4 (m : Model) : Good m.x (invtotal 4 5 6) false :=
  invtotal_ok 4 5 6 (by decide) (by decide) (by decide) (m.x_sum 1 (by decide))

theorem t7 (m : Model) : Good m.x (invtotal 7 8 9) false :=
  invtotal_ok 7 8 9 (by decide) (by decide) (by decide) (m.x_sum 2 (by decide))

theorem t10 (m : Model) : Good m.x (invtotal 10 11 12) false :=
  invtotal_ok 10 11 12 (by decide) (by decide) (by decide) (m.x_sum 3 (by decide))

theorem t13 (m : Model) : Good m.x (invtotal 13 14 15) false :=
  invtotal_ok 13 14 15 (by decide) (by decide) (by decide) (m.x_sum 4 (by decide))

theorem t16 (m : Model) : Good m.x (invtotal 16 17 18) false :=
  invtotal_ok 16 17 18 (by decide) (by decide) (by decide) (m.x_sum 5 (by decide))

theorem t19 (m : Model) : Good m.x (invtotal 19 20 21) false :=
  invtotal_ok 19 20 21 (by decide) (by decide) (by decide) (m.x_sum 6 (by decide))

theorem t22 (m : Model) : Good m.x (invtotal 22 23 24) false :=
  invtotal_ok 22 23 24 (by decide) (by decide) (by decide) (m.x_sum 7 (by decide))

theorem t25 (m : Model) : Good m.x (invtotal 25 26 27) false :=
  invtotal_ok 25 26 27 (by decide) (by decide) (by decide) (m.x_sum 8 (by decide))

theorem t28 (m : Model) : Good m.x (invtotal 28 29 30) false :=
  invtotal_ok 28 29 30 (by decide) (by decide) (by decide) (m.x_sum 9 (by decide))

theorem t31 (m : Model) : Good m.x (invtotal 31 32 33) false :=
  invtotal_ok 31 32 33 (by decide) (by decide) (by decide) (m.x_sum 10 (by decide))

theorem t34 (m : Model) : Good m.x (invtotal 34 35 36) false :=
  invtotal_ok 34 35 36 (by decide) (by decide) (by decide) (m.x_sum 11 (by decide))

theorem t37 (m : Model) : Good m.x (invtotal 37 38 39) false :=
  invtotal_ok 37 38 39 (by decide) (by decide) (by decide) (m.x_sum 12 (by decide))

theorem t40 (m : Model) : Good m.x (invtotal 40 41 42) false :=
  invtotal_ok 40 41 42 (by decide) (by decide) (by decide) (m.x_sum 13 (by decide))

theorem t43 (m : Model) : Good m.x (invtotal 43 44 45) false :=
  invtotal_ok 43 44 45 (by decide) (by decide) (by decide) (m.x_sum 14 (by decide))

theorem t46 (m : Model) : Good m.x (invtotal 46 47 48) false :=
  invtotal_ok 46 47 48 (by decide) (by decide) (by decide) (m.x_sum 15 (by decide))

theorem t49 (m : Model) : Good m.x (invtotal 49 50 51) false :=
  invtotal_ok 49 50 51 (by decide) (by decide) (by decide) (m.x_sum 16 (by decide))

theorem t52 (m : Model) : Good m.x (invtotal 52 53 54) false :=
  invtotal_ok 52 53 54 (by decide) (by decide) (by decide) (m.x_sum 17 (by decide))

theorem t55 (m : Model) : Good m.x (invtotal 55 56 57) false :=
  invtotal_ok 55 56 57 (by decide) (by decide) (by decide) (m.x_sum 18 (by decide))

theorem t58 (m : Model) : Good m.x (invtotal 58 59 60) false :=
  invtotal_ok 58 59 60 (by decide) (by decide) (by decide) (m.x_sum 19 (by decide))

theorem t61 (m : Model) : Good m.x (invtotal 61 62 63) false :=
  invtotal_ok 61 62 63 (by decide) (by decide) (by decide) (m.x_sum 20 (by decide))

theorem t64 (m : Model) : Good m.x (invtotal 64 65 66) false :=
  invtotal_ok 64 65 66 (by decide) (by decide) (by decide) (m.x_sum 21 (by decide))

theorem t67 (m : Model) : Good m.x (invtotal 67 68 69) false :=
  invtotal_ok 67 68 69 (by decide) (by decide) (by decide) (m.x_sum 22 (by decide))

theorem t70 (m : Model) : Good m.x (invtotal 70 71 72) false :=
  invtotal_ok 70 71 72 (by decide) (by decide) (by decide) (m.x_sum 23 (by decide))

theorem t73 (m : Model) : Good m.x (invtotal 73 74 75) false :=
  invtotal_ok 73 74 75 (by decide) (by decide) (by decide) (m.x_sum 24 (by decide))

theorem n0 (m : Model) : Good m.x (nonneg 0) false :=
  nonneg_ok 0 (by decide) (m.x_nonneg 0 (by decide))

theorem n1 (m : Model) : Good m.x (nonneg 1) false :=
  nonneg_ok 1 (by decide) (m.x_nonneg 1 (by decide))

theorem n2 (m : Model) : Good m.x (nonneg 2) false :=
  nonneg_ok 2 (by decide) (m.x_nonneg 2 (by decide))

theorem n4 (m : Model) : Good m.x (nonneg 4) false :=
  nonneg_ok 4 (by decide) (m.x_nonneg 4 (by decide))

theorem n6 (m : Model) : Good m.x (nonneg 6) false :=
  nonneg_ok 6 (by decide) (m.x_nonneg 6 (by decide))

theorem n7 (m : Model) : Good m.x (nonneg 7) false :=
  nonneg_ok 7 (by decide) (m.x_nonneg 7 (by decide))

theorem n8 (m : Model) : Good m.x (nonneg 8) false :=
  nonneg_ok 8 (by decide) (m.x_nonneg 8 (by decide))

theorem n9 (m : Model) : Good m.x (nonneg 9) false :=
  nonneg_ok 9 (by decide) (m.x_nonneg 9 (by decide))

theorem n10 (m : Model) : Good m.x (nonneg 10) false :=
  nonneg_ok 10 (by decide) (m.x_nonneg 10 (by decide))

theorem n11 (m : Model) : Good m.x (nonneg 11) false :=
  nonneg_ok 11 (by decide) (m.x_nonneg 11 (by decide))

theorem n13 (m : Model) : Good m.x (nonneg 13) false :=
  nonneg_ok 13 (by decide) (m.x_nonneg 13 (by decide))

theorem n15 (m : Model) : Good m.x (nonneg 15) false :=
  nonneg_ok 15 (by decide) (m.x_nonneg 15 (by decide))

theorem n16 (m : Model) : Good m.x (nonneg 16) false :=
  nonneg_ok 16 (by decide) (m.x_nonneg 16 (by decide))

theorem n17 (m : Model) : Good m.x (nonneg 17) false :=
  nonneg_ok 17 (by decide) (m.x_nonneg 17 (by decide))

theorem n18 (m : Model) : Good m.x (nonneg 18) false :=
  nonneg_ok 18 (by decide) (m.x_nonneg 18 (by decide))

theorem n19 (m : Model) : Good m.x (nonneg 19) false :=
  nonneg_ok 19 (by decide) (m.x_nonneg 19 (by decide))

theorem n20 (m : Model) : Good m.x (nonneg 20) false :=
  nonneg_ok 20 (by decide) (m.x_nonneg 20 (by decide))

theorem n21 (m : Model) : Good m.x (nonneg 21) false :=
  nonneg_ok 21 (by decide) (m.x_nonneg 21 (by decide))

theorem n22 (m : Model) : Good m.x (nonneg 22) false :=
  nonneg_ok 22 (by decide) (m.x_nonneg 22 (by decide))

theorem n24 (m : Model) : Good m.x (nonneg 24) false :=
  nonneg_ok 24 (by decide) (m.x_nonneg 24 (by decide))

theorem n25 (m : Model) : Good m.x (nonneg 25) false :=
  nonneg_ok 25 (by decide) (m.x_nonneg 25 (by decide))

theorem n26 (m : Model) : Good m.x (nonneg 26) false :=
  nonneg_ok 26 (by decide) (m.x_nonneg 26 (by decide))

theorem n27 (m : Model) : Good m.x (nonneg 27) false :=
  nonneg_ok 27 (by decide) (m.x_nonneg 27 (by decide))

theorem n28 (m : Model) : Good m.x (nonneg 28) false :=
  nonneg_ok 28 (by decide) (m.x_nonneg 28 (by decide))

theorem n29 (m : Model) : Good m.x (nonneg 29) false :=
  nonneg_ok 29 (by decide) (m.x_nonneg 29 (by decide))

theorem n30 (m : Model) : Good m.x (nonneg 30) false :=
  nonneg_ok 30 (by decide) (m.x_nonneg 30 (by decide))

theorem n32 (m : Model) : Good m.x (nonneg 32) false :=
  nonneg_ok 32 (by decide) (m.x_nonneg 32 (by decide))

theorem n33 (m : Model) : Good m.x (nonneg 33) false :=
  nonneg_ok 33 (by decide) (m.x_nonneg 33 (by decide))

theorem n34 (m : Model) : Good m.x (nonneg 34) false :=
  nonneg_ok 34 (by decide) (m.x_nonneg 34 (by decide))

theorem n35 (m : Model) : Good m.x (nonneg 35) false :=
  nonneg_ok 35 (by decide) (m.x_nonneg 35 (by decide))

theorem n36 (m : Model) : Good m.x (nonneg 36) false :=
  nonneg_ok 36 (by decide) (m.x_nonneg 36 (by decide))

theorem n37 (m : Model) : Good m.x (nonneg 37) false :=
  nonneg_ok 37 (by decide) (m.x_nonneg 37 (by decide))

theorem n38 (m : Model) : Good m.x (nonneg 38) false :=
  nonneg_ok 38 (by decide) (m.x_nonneg 38 (by decide))

theorem n39 (m : Model) : Good m.x (nonneg 39) false :=
  nonneg_ok 39 (by decide) (m.x_nonneg 39 (by decide))

theorem n41 (m : Model) : Good m.x (nonneg 41) false :=
  nonneg_ok 41 (by decide) (m.x_nonneg 41 (by decide))

theorem n42 (m : Model) : Good m.x (nonneg 42) false :=
  nonneg_ok 42 (by decide) (m.x_nonneg 42 (by decide))

theorem n44 (m : Model) : Good m.x (nonneg 44) false :=
  nonneg_ok 44 (by decide) (m.x_nonneg 44 (by decide))

theorem n45 (m : Model) : Good m.x (nonneg 45) false :=
  nonneg_ok 45 (by decide) (m.x_nonneg 45 (by decide))

theorem n46 (m : Model) : Good m.x (nonneg 46) false :=
  nonneg_ok 46 (by decide) (m.x_nonneg 46 (by decide))

theorem n47 (m : Model) : Good m.x (nonneg 47) false :=
  nonneg_ok 47 (by decide) (m.x_nonneg 47 (by decide))

theorem n48 (m : Model) : Good m.x (nonneg 48) false :=
  nonneg_ok 48 (by decide) (m.x_nonneg 48 (by decide))

theorem n49 (m : Model) : Good m.x (nonneg 49) false :=
  nonneg_ok 49 (by decide) (m.x_nonneg 49 (by decide))

theorem n50 (m : Model) : Good m.x (nonneg 50) false :=
  nonneg_ok 50 (by decide) (m.x_nonneg 50 (by decide))

theorem n51 (m : Model) : Good m.x (nonneg 51) false :=
  nonneg_ok 51 (by decide) (m.x_nonneg 51 (by decide))

theorem n52 (m : Model) : Good m.x (nonneg 52) false :=
  nonneg_ok 52 (by decide) (m.x_nonneg 52 (by decide))

theorem n53 (m : Model) : Good m.x (nonneg 53) false :=
  nonneg_ok 53 (by decide) (m.x_nonneg 53 (by decide))

theorem n54 (m : Model) : Good m.x (nonneg 54) false :=
  nonneg_ok 54 (by decide) (m.x_nonneg 54 (by decide))

theorem n55 (m : Model) : Good m.x (nonneg 55) false :=
  nonneg_ok 55 (by decide) (m.x_nonneg 55 (by decide))

theorem n56 (m : Model) : Good m.x (nonneg 56) false :=
  nonneg_ok 56 (by decide) (m.x_nonneg 56 (by decide))

theorem n57 (m : Model) : Good m.x (nonneg 57) false :=
  nonneg_ok 57 (by decide) (m.x_nonneg 57 (by decide))

theorem n58 (m : Model) : Good m.x (nonneg 58) false :=
  nonneg_ok 58 (by decide) (m.x_nonneg 58 (by decide))

theorem n59 (m : Model) : Good m.x (nonneg 59) false :=
  nonneg_ok 59 (by decide) (m.x_nonneg 59 (by decide))

theorem n60 (m : Model) : Good m.x (nonneg 60) false :=
  nonneg_ok 60 (by decide) (m.x_nonneg 60 (by decide))

theorem n61 (m : Model) : Good m.x (nonneg 61) false :=
  nonneg_ok 61 (by decide) (m.x_nonneg 61 (by decide))

theorem n62 (m : Model) : Good m.x (nonneg 62) false :=
  nonneg_ok 62 (by decide) (m.x_nonneg 62 (by decide))

theorem n63 (m : Model) : Good m.x (nonneg 63) false :=
  nonneg_ok 63 (by decide) (m.x_nonneg 63 (by decide))

theorem n64 (m : Model) : Good m.x (nonneg 64) false :=
  nonneg_ok 64 (by decide) (m.x_nonneg 64 (by decide))

theorem n65 (m : Model) : Good m.x (nonneg 65) false :=
  nonneg_ok 65 (by decide) (m.x_nonneg 65 (by decide))

theorem n66 (m : Model) : Good m.x (nonneg 66) false :=
  nonneg_ok 66 (by decide) (m.x_nonneg 66 (by decide))

theorem n67 (m : Model) : Good m.x (nonneg 67) false :=
  nonneg_ok 67 (by decide) (m.x_nonneg 67 (by decide))

theorem n68 (m : Model) : Good m.x (nonneg 68) false :=
  nonneg_ok 68 (by decide) (m.x_nonneg 68 (by decide))

theorem n69 (m : Model) : Good m.x (nonneg 69) false :=
  nonneg_ok 69 (by decide) (m.x_nonneg 69 (by decide))

theorem n70 (m : Model) : Good m.x (nonneg 70) false :=
  nonneg_ok 70 (by decide) (m.x_nonneg 70 (by decide))

theorem n71 (m : Model) : Good m.x (nonneg 71) false :=
  nonneg_ok 71 (by decide) (m.x_nonneg 71 (by decide))

theorem n72 (m : Model) : Good m.x (nonneg 72) false :=
  nonneg_ok 72 (by decide) (m.x_nonneg 72 (by decide))

theorem n73 (m : Model) : Good m.x (nonneg 73) false :=
  nonneg_ok 73 (by decide) (m.x_nonneg 73 (by decide))

theorem n75 (m : Model) : Good m.x (nonneg 75) false :=
  nonneg_ok 75 (by decide) (m.x_nonneg 75 (by decide))

theorem s7 (m : Model) : Good m.x (total 7 8 9) false :=
  total_ok 7 8 9 (by decide) (by decide) (by decide) (m.x_sum 2 (by decide))

theorem s19 (m : Model) : Good m.x (total 19 20 21) false :=
  total_ok 19 20 21 (by decide) (by decide) (by decide) (m.x_sum 6 (by decide))

theorem s22 (m : Model) : Good m.x (total 22 23 24) false :=
  total_ok 22 23 24 (by decide) (by decide) (by decide) (m.x_sum 7 (by decide))

theorem s28 (m : Model) : Good m.x (total 28 29 30) false :=
  total_ok 28 29 30 (by decide) (by decide) (by decide) (m.x_sum 9 (by decide))

theorem s34 (m : Model) : Good m.x (total 34 35 36) false :=
  total_ok 34 35 36 (by decide) (by decide) (by decide) (m.x_sum 11 (by decide))

theorem s61 (m : Model) : Good m.x (total 61 62 63) false :=
  total_ok 61 62 63 (by decide) (by decide) (by decide) (m.x_sum 20 (by decide))

end T20

/-! The data consist of decimal natural numbers. The elaborator can select
rows, positive weights and branches. The kernel checks the resulting terms.
In a leaf, compute the weak simplex inequalities needed to complete the
positive combination of strict inequalities to an exact cancellation. -/
namespace T20.Compact
open Lean

def numbers (s : String) : CoreM (Array (Array Nat)) := do
  let mut out := #[]
  for line in s.splitOn "\n" do
    let mut row := #[]
    for word in line.trimAscii.toString.splitOn " " do
      if !word.isEmpty then
        let some n := word.toNat? | throwError "expected a natural number"
        row := row.push n
    if !row.isEmpty then out := out.push row
  return out

private def addCoeff (z : Array Int) (slot : Nat) (w : Int) : Array Int :=
  z.set! slot (z[slot]! + w)

-- Slot zero represents the constant one, the other slots are consecutive
-- triples of barycentric coordinates. Rows below encode dom, edge, turn, cut.
private def pad (rows : Array (Array Nat)) (weak : Std.HashMap (Nat × Nat) Nat)
    (leaf : Array Nat) : CoreM (Array Nat) := do
  if leaf.isEmpty || leaf.size%2 != 0 then throwError "expected pairs of indices and weights"
  let mut z := Array.replicate 76 (0 : Int)
  for t in [0:leaf.size/2] do
    let rid := leaf[2*t]!
    if rid >= rows.size then throwError "unknown strict inequality"
    let r := rows[rid]!
    let w : Int := leaf[2*t+1]!
    let i := r[1]!
    let j := r[2]!
    match r[0]! with
    | 0 => z := addCoeff (addCoeff z i w) j (-w)
    | 1 => z := addCoeff (addCoeff (addCoeff z i w) j w) 0 (-w)
    | 2 => z := addCoeff (addCoeff (addCoeff z i (-w)) j (-w)) 0 w
    | 3 =>
      z := addCoeff (addCoeff z i (4*w)) j (4*w)
      z := addCoeff (addCoeff (addCoeff z r[3]! w) r[4]! w) 0 (-5*w)
    | _ => throwError "expected a strict row"
  let mut result := leaf
  let mut constant := z[0]!
  for t in [0:25] do
    let j := 3*t+1
    let m := max z[j]! (max z[j+1]! z[j+2]!)
    for i in [j:j+3] do
      if z[i]! < m then
        result := (result.push weak[(4,i)]!).push (m-z[i]!).toNat
    if m != 0 then
      let code := if m > 0 then 6 else 5
      result := (result.push weak[(code,j)]!).push m.natAbs
      constant := constant + m
  if constant < 0 then result := (result.push weak[(4,0)]!).push constant.natAbs
  return result

def padded (rows leaves : Array (Array Nat)) : CoreM (Array (Array Nat)) := do
  let mut weak : Std.HashMap (Nat × Nat) Nat := {}
  for i in [0:rows.size] do
    let r := rows[i]!
    if r[0]! >= 4 then weak := weak.insert (r[0]!,r[1]!) i
  leaves.mapM (pad rows weak)

end T20.Compact

open Lean

namespace T20.Dual

private structure Atom where
  row : Expr
  weak : Option Name
deriving Inhabited

private def decode (r : Array Nat) : CoreM Atom := do
  if r.isEmpty then throwError "empty dual row"
  let op := r[0]!
  let names := #[`T20.dom, `T20.edge, `T20.turn, `T20.cut, `T20.nonneg, `T20.total, `T20.invtotal]
  let lengths := #[3, 3, 3, 5, 2, 4, 4]
  if op >= names.size then throwError "unknown dual row opcode {op}"
  if r.size != lengths[op]! then throwError "wrong arity for dual opcode {op}"
  let mut row := mkConst names[op]!
  for j in [1:r.size] do
    if r[j]! >= 76 then throwError "dual slot outside range"
    row := mkApp row (mkNatLit r[j]!)
  if op < 4 then return ⟨row, none⟩
  let i := r[1]!
  if op >= 5 then
    if i == 0 || (i-1)%3 != 0 || r[2]! != i+1 || r[3]! != i+2 then
      throwError "malformed simplex padding row"
  let stem := if op == 4 then "n" else if op == 5 then "s" else "t"
  return ⟨row, some (Name.str `T20 s!"{stem}{i}")⟩

private def declaration (atoms : Array Atom) (index : Nat) (leaf : Array Nat) :
    CoreM Declaration := do
  if leaf.isEmpty || leaf.size%2 != 0 then throwError "bad dual leaf {index}"
  let count := leaf.size/2
  let mut strictCount := 0
  let mut seed := 0
  for j in [0:count] do
    let ref := leaf[2*j]!
    if ref >= atoms.size || leaf[2*j+1]! == 0 then throwError "bad reference or weight in leaf {index}"
    if atoms[ref]!.weak.isNone then
      if strictCount != j then throwError "strict row after padding in leaf {index}"
      strictCount := strictCount + 1
      if leaf[2*j+1]! < leaf[2*seed+1]! then seed := j
  if strictCount == 0 then throwError "dual leaf {index} has no strict term"

  -- The innermost scope has m followed by all strict hypotheses in input order.
  let model := mkBVar strictCount
  let x := mkApp (mkConst `T20.Model.x) model
  let yes := mkConst ``Bool.true
  let no := mkConst ``Bool.false
  let hypothesis (j : Nat) := mkBVar (strictCount-1-j)
  let atomAt (j : Nat) := atoms[leaf[2*j]!]!
  let mut accRow := (atomAt seed).row
  let mut proof := hypothesis seed
  for j in [0:count] do
    let w := leaf[2*j+1]! - (if j == seed then 1 else 0)
    if w != 0 then
      let a := atomAt j
      let (sign, premise) := match a.weak with
        | none => (yes, hypothesis j)
        | some name => (no, mkApp (mkConst name) model)
      proof := mkApp7 (mkConst `T20.acc) x a.row accRow sign (mkNatLit (w-1)) premise proof
      accRow := mkApp3 (mkConst `T20.combine) (mkNatLit w) a.row accRow
  let checked := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) yes
  let mut value := mkApp4 (mkConst `T20.close) x accRow proof checked
  let mut type := mkConst ``False
  for k in [0:strictCount] do
    let j := strictCount-1-k
    let name := Name.str .anonymous s!"h{j}"
    let xj := mkApp (mkConst `T20.Model.x) (mkBVar j)
    let ht := mkApp3 (mkConst `T20.Good) xj (atomAt j).row yes
    type := mkForall name .default ht type
    value := mkLambda name .default ht value
  let modelType := mkConst `T20.Model
  return .thmDecl {
    name := Name.str `T20 s!"d{index}"
    levelParams := []
    type := mkForall `m .default modelType type
    value := mkLambda `m .default modelType value
  }

/-- Generate d0, d1, ... using only the seven row constructors, named padding
    facts, strict accumulation, and the kernel's check of final cancellation. -/
def generate (rows : Array (Array Nat)) (leaves : Array (Array Nat)) : CoreM Unit := do
  let atoms ← rows.mapM decode
  for i in [0:leaves.size] do
    addDecl (← declaration atoms i leaves[i]!)

end T20.Dual

/-! Expand compact preorder exclusion trees into ordinary theorem declarations.
The geometry is supplied by the pair theorems and each leaf applies an already
checked dual theorem. The kernel checks the resulting proof at every root. -/

namespace T20.Tree

open Lean Meta

private abbrev Live (m : Model) (s : ℕ) :=
  ∀ i : ℕ, i < 25 → s.testBit i = true → i ∉ m.absent

private theorem present (m : Model) (s i : ℕ) (live : Live m s)
    (ok : (decide (i < 25) && s.testBit i) = true) : i ∉ m.absent := by
  have gates : i < 25 ∧ s.testBit i = true := by simpa using ok
  exact live i gates.1 gates.2

private def trueRefl : Expr :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)

private structure Fact where
  i : Nat
  j : Nat
  variant : Nat

private def readFact (facts : Array (Array Nat)) (id : Nat) : MetaM Fact := do
  let some f := facts[id]? | throwError "unknown fact {id}"
  if f.size != 3 || f[2]! > 4 then throwError "invalid fact descriptor {id}"
  return ⟨f[0]!, f[1]!, f[2]!⟩

private structure Input where
  facts : Array (Array Nat)
  leaves : Array (Array Nat)
  tokens : Array Nat
  model : Expr
  support : Expr
  live : Expr

private def pairProof (input : Input) (f : Fact) : Expr :=
  let cell (i : Nat) := mkApp5 (mkConst ``present)
    input.model input.support (mkNatLit i) input.live trueRefl
  mkApp3 (mkConst (Name.str `T20 s!"p{f.i}_{f.j}")) input.model (cell f.i) (cell f.j)

/-- Track branches by pair and side. The two rows of a split need not have
consecutive IDs in the input registry. -/
private structure Arm where
  i : Nat
  j : Nat
  variant : Nat
  proof : Expr

private def leafProof (input : Input) (id : Nat) (arms : List Arm) : MetaM Expr := do
  let some rows := input.leaves[id]? | throwError "unknown leaf {id}"
  if rows.size % 2 != 0 then throwError "incomplete row in leaf {id}"
  let mut result := mkApp (mkConst (Name.str `T20 s!"d{id}")) input.model
  for k in [0:rows.size/2] do
    let row := rows[2*k]!
    if rows[2*k+1]! == 0 then throwError "zero weight in leaf {id}"
    let f ← readFact input.facts row
    match f.variant with
    | 0 => result := mkApp result (pairProof input f)
    | 1 => result := mkApp result (.proj ``And 0 (pairProof input f))
    | 4 => pure () -- weak terms are already discharged inside the dual theorem
    | _ =>
      let some ar := arms.find? (fun ar =>
        ar.i == f.i && ar.j == f.j && ar.variant == f.variant)
        | throwError "leaf {id} requires inactive branch row {row}"
      result := mkApp result ar.proof
  return result

private partial def subtree (input : Input) (pos : Nat) (arms : List Arm) :
    MetaM (Expr × Nat) := do
  let some tok := input.tokens[pos]? | throwError "unexpected end of exclusion tree"
  if tok < 1221 then return (← leafProof input tok arms, pos+1)
  let f ← readFact input.facts (tok-1221)
  if f.variant != 2 then throwError "expected first-arm row at token {pos}"
  let disj := Expr.proj ``And 1 (pairProof input f)
  let .app (.app (.const ``Or _) a) b ← whnf (← inferType disj)
    | throwError "pair {f.i},{f.j} lacks an alternative"
  let child (side : Nat) (ty : Expr) (start : Nat) :=
    withLocalDeclD `arm ty fun arm => do
      let (pr, stop) ← subtree input start (⟨f.i,f.j,side,arm⟩ :: arms)
      return (← mkLambdaFVars #[arm] pr, stop)
  let (leftPr, next) ← child 2 a (pos+1)
  let (rightPr, stop) ← child 3 b next
  return (mkApp6 (mkConst ``Or.elim) a b (mkConst ``False) disj leftPr rightPr, stop)

private def build (facts leaves : Array (Array Nat)) (tokens : Array Nat) :
    MetaM Declaration := do
  let some s := tokens[0]? | throwError "missing root support"
  let support := mkNatLit s
  withLocalDeclD `m (mkConst ``Model) fun model => do
    let liveType := mkApp2 (mkConst ``Live) model support
    let contradiction ← withLocalDeclD `live liveType fun live => do
      let (body, stop) ← subtree ⟨facts,leaves,tokens,model,support,live⟩ 1 []
      if stop != tokens.size then throwError "unused tokens in tree {s}"
      mkLambdaFVars #[live] body
    let value ← mkLambdaFVars #[model] (mkApp3 (mkConst `T20.hitRule) model support contradiction)
    let type ← mkForallFVars #[model] (mkApp2 (mkConst ``Hit) (mkApp (mkConst ``Model.absent) model) support)
    return .thmDecl {name := Name.str `T20 s!"b{s}", levelParams := [], type, value}

def generate (facts leaves trees : Array (Array Nat)) : CoreM Unit := do
  for tree in trees do
    let decl ← (build facts leaves tree).run'
    addDecl decl

end T20.Tree

/-! Reconstruct the five-omission coverage proof from its geometric supports.
No search decision is trusted: the kernel checks every disjointness equation,
every witness application, and every branch through `nodeFast` or `leafFast`.
-/
namespace T20.Cover
open Lean

abbrev Omission (p : ℕ) := ∀ (m : Model), m.absent.card = 5 → Impossible m.absent p

private abbrev Children (p : ℕ) (js : List ℕ) :=
  ∀ (m : Model), m.absent.card = 5 → Branches m.absent p js

private theorem noChildren (p : ℕ) : Children p [] := fun _ _ => True.intro

private theorem addChild (p j : ℕ) (js : List ℕ)
    (child : Omission (extend p j)) (rest : Children p js) : Children p (j :: js) :=
  fun m hm => ⟨child m hm, rest m hm⟩

private theorem splitCase (p s : ℕ) (js : List ℕ) (covers : s &&& listMask js = s)
    (hit : ∀ m : Model, Hit m.absent s) (children : Children p js) : Omission p :=
  fun m hm => nodeFast js covers (hit m) (children m hm)

private theorem leafCase (p s : ℕ) (five : countLow p 25 = 5) (disjoint : p &&& s = 0)
    (hit : ∀ m : Model, Hit m.absent s) : Omission p :=
  fun m hm => leafFast hm five disjoint (hit m)

private def caseName (p : Nat) : Name :=
  if p == 0 then `T20.omit0 else Name.str `T20.Cover.generated s!"omit{p}"

private def natRefl (n : Nat) : Expr :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) (mkNatLit n)

private def visit (supports : Array Nat) : Nat → Nat → StateT (Std.HashSet Nat) CoreM Unit
  | remaining, p => do
    if (← get).contains p then return
    let some s := supports.find? (fun s => (p &&& s) == 0)
      | throwError "coverage incomplete: no support disjoint from partial omission mask {p}"
    let hit := mkConst (Name.str `T20 s!"a{s}")
    let P := mkNatLit p
    let S := mkNatLit s
    let proof ← match remaining with
      | 0 => pure <| mkAppN (mkConst ``leafCase) #[P,S,natRefl 5,natRefl 0,hit]
      | n+1 => do
        let mut js := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)
        let mut children := mkApp (mkConst ``noChildren) P
        -- Prepending in reverse order produces the increasing list of set bits.
        for offset in [0:25] do
          let j := 24-offset
          if s.testBit j then
            let child := p ||| (1 <<< j)
            visit supports n child
            let J := mkNatLit j
            children := mkAppN (mkConst ``addChild)
              #[P,J,js,mkConst (caseName child),children]
            js := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) J js
        pure <| mkAppN (mkConst ``splitCase) #[P,S,js,natRefl s,hit,children]
    addDecl <| .thmDecl {
      name := caseName p, levelParams := [], type := mkApp (mkConst ``Omission) P, value := proof
    }
    modify fun checked => checked.insert p

/-- In supplied order, choose the first support disjoint from each partial
omission mask. Repeated masks share the same kernel-checked child theorem.
The exported root is `T20.omit0 (m : Model) (h : m.absent.card = 5)`. -/
def generate (supports : Array Nat) : CoreM Unit := do
  for s in supports do
    if s >= 2^25 then throwError "support {s} exceeds the 25-cell board"
  let _ ← (visit supports 5 0).run {}
  pure ()

end T20.Cover

namespace T20.Compact

/-!
* Row table. The first three entries select a cell pair and projection
  (0 = whole statement, 1 = first conjunct, 2/3 = branch, 4 = simplex).
  The remaining entries describe the arithmetic row by opcode and slots.
  Opcodes 0 to 6 mean dom, edge, turn, cut, nonneg, total and invtotal.
* Weighted sums. Each line contains pairs (row index, positive weight).
  Only strict rows are stored. The weak rows are computed from the sum.
* Trees. Each line gives a support mask followed by a preorder tree.
  A number below 1221 refers to a weighted sum. A number 1221 + i means
  branch at the pair whose left alternative is row i, then read two trees.
-/

private def rowData : String := "
0 15 2 3 3 48 1 46
0 15 3 3 3 48 2 47
1 15 2 3 5 47 4 46
1 15 3 3 5 47 6 48
3 18 2 3 12 57 10 55
3 18 3 3 12 57 11 56
4 18 2 3 14 56 13 55
4 18 3 3 14 56 15 57
5 15 2 3 16 46 17 47
5 15 3 3 16 46 18 48
5 19 2 3 18 60 16 58
5 19 3 3 18 60 17 59
6 20 2 3 21 63 19 61
6 20 3 3 21 63 20 62
7 20 2 3 23 62 22 61
7 20 3 3 23 62 24 63
7 21 2 3 24 66 22 64
7 21 3 3 24 66 23 65
8 18 2 3 25 55 26 56
8 18 3 3 25 55 27 57
8 21 2 3 26 65 25 64
8 21 3 3 26 65 27 66
9 19 2 3 28 58 29 59
9 19 3 3 28 58 30 60
9 22 2 3 30 69 28 67
9 22 3 3 30 69 29 68
10 20 2 3 31 61 32 62
10 20 3 3 31 61 33 63
10 22 2 3 32 68 31 67
10 22 3 3 32 68 33 69
10 23 2 3 33 72 31 70
10 23 3 3 33 72 32 71
11 23 2 3 35 71 34 70
11 23 3 3 35 71 36 72
12 22 2 3 37 67 38 68
12 22 3 3 37 67 39 69
12 24 2 3 39 75 37 73
12 24 3 3 39 75 38 74
13 23 2 3 40 70 41 71
13 23 3 3 40 70 42 72
13 24 2 3 41 74 40 73
13 24 3 3 41 74 42 75
14 24 2 3 43 73 44 74
14 24 3 3 43 73 45 75
1 2 2 0 6 9
1 6 2 0 6 21
1 2 3 0 8 5
2 6 2 0 8 20
2 3 2 0 9 12
2 7 2 0 9 24
2 3 3 0 11 8
3 7 2 0 11 23
5 6 2 0 18 21
5 9 2 0 18 30
1 6 3 0 19 4
2 6 3 0 19 7
5 6 3 0 20 17
6 9 2 0 20 29
2 7 3 0 22 7
3 7 3 0 22 10
7 8 2 0 24 27
7 11 2 0 24 36
7 8 3 0 26 23
8 11 2 0 26 35
5 9 3 0 28 16
6 9 3 0 28 19
9 10 2 0 30 33
9 12 2 0 30 39
9 10 3 0 32 29
10 12 2 0 32 38
10 13 2 0 33 42
7 11 3 0 34 22
8 11 3 0 34 25
11 13 2 0 35 41
9 12 3 0 37 28
10 12 3 0 37 31
10 13 3 0 40 31
11 13 3 0 40 34
19 20 3 0 59 62
20 22 3 0 61 67
20 23 3 0 61 70
20 21 3 0 62 65
19 20 2 0 63 60
21 23 3 0 64 70
20 21 2 0 66 63
20 22 2 0 68 62
22 23 3 0 68 71
21 23 2 0 71 65
20 23 2 0 72 63
22 23 2 0 72 69
0 15 1 1 3 48
1 15 1 1 5 47
1 16 1 1 6 51
2 16 1 1 8 50
2 17 1 1 9 54
3 17 1 1 11 53
3 18 1 1 12 57
4 18 1 1 14 56
5 15 1 1 16 46
5 19 1 1 18 60
6 16 1 1 19 49
6 19 1 1 20 59
6 20 1 1 21 63
7 17 1 1 22 52
7 20 1 1 23 62
7 21 1 1 24 66
8 18 1 1 25 55
8 21 1 1 26 65
9 19 1 1 28 58
9 22 1 1 30 69
10 20 1 1 31 61
10 22 1 1 32 68
10 23 1 1 33 72
11 21 1 1 34 64
11 23 1 1 35 71
12 22 1 1 37 67
12 24 1 1 39 75
13 23 1 1 40 70
13 24 1 1 41 74
14 24 1 1 43 73
0 5 1 2 1 18
0 1 1 2 2 6
1 6 1 2 4 21
1 2 1 2 5 9
2 6 1 2 7 20
2 7 1 2 7 24
2 20 0 2 7 61
2 3 1 2 8 12
3 7 1 2 10 23
3 21 0 2 10 64
4 8 1 2 13 26
5 9 1 2 16 30
5 6 1 2 17 21
6 10 1 2 19 33
6 22 0 2 19 67
6 7 1 2 20 24
6 17 0 2 20 53
6 15 0 2 21 48
7 10 1 2 22 32
7 23 0 2 22 70
7 8 1 2 23 27
7 18 0 2 23 56
8 11 1 2 25 35
9 12 1 2 28 39
9 10 1 2 29 33
9 20 0 2 29 62
10 12 1 2 31 38
10 13 1 2 31 42
10 11 1 2 32 36
10 21 0 2 32 65
11 13 1 2 34 41
11 20 0 2 36 63
12 14 1 2 37 45
13 14 1 2 40 44
13 22 0 2 42 69
16 19 1 2 50 58
16 17 1 2 51 53
17 20 1 2 53 61
17 21 1 2 54 64
19 20 1 2 60 62
19 22 1 2 60 67
20 22 1 2 62 67
20 21 1 2 63 65
20 23 1 2 63 70
21 23 1 2 65 70
22 23 1 2 69 71
0 0 4 6 1 2 3
0 0 4 6 4 5 6
0 0 4 6 7 8 9
0 0 4 6 10 11 12
0 0 4 6 13 14 15
0 0 4 6 16 17 18
0 0 4 6 19 20 21
0 0 4 6 22 23 24
0 0 4 6 25 26 27
0 0 4 6 28 29 30
0 0 4 6 31 32 33
0 0 4 6 34 35 36
0 0 4 6 37 38 39
0 0 4 6 40 41 42
0 0 4 6 43 44 45
0 0 4 6 46 47 48
0 0 4 6 49 50 51
0 0 4 6 52 53 54
0 0 4 6 55 56 57
0 0 4 6 58 59 60
0 0 4 6 61 62 63
0 0 4 6 64 65 66
0 0 4 6 67 68 69
0 0 4 6 70 71 72
0 0 4 6 73 74 75
0 0 4 4 0
0 0 4 4 1
0 0 4 4 2
0 0 4 4 4
0 0 4 4 6
0 0 4 4 7
0 0 4 4 8
0 0 4 4 9
0 0 4 4 10
0 0 4 4 11
0 0 4 4 13
0 0 4 4 15
0 0 4 4 16
0 0 4 4 17
0 0 4 4 18
0 0 4 4 19
0 0 4 4 20
0 0 4 4 21
0 0 4 4 22
0 0 4 4 24
0 0 4 4 25
0 0 4 4 26
0 0 4 4 27
0 0 4 4 28
0 0 4 4 29
0 0 4 4 30
0 0 4 4 32
0 0 4 4 33
0 0 4 4 34
0 0 4 4 35
0 0 4 4 36
0 0 4 4 37
0 0 4 4 38
0 0 4 4 39
0 0 4 4 41
0 0 4 4 42
0 0 4 4 44
0 0 4 4 45
0 0 4 4 46
0 0 4 4 47
0 0 4 4 48
0 0 4 4 49
0 0 4 4 50
0 0 4 4 51
0 0 4 4 52
0 0 4 4 53
0 0 4 4 54
0 0 4 4 55
0 0 4 4 56
0 0 4 4 57
0 0 4 4 58
0 0 4 4 59
0 0 4 4 60
0 0 4 4 61
0 0 4 4 62
0 0 4 4 63
0 0 4 4 64
0 0 4 4 65
0 0 4 4 66
0 0 4 4 67
0 0 4 4 68
0 0 4 4 69
0 0 4 4 70
0 0 4 4 71
0 0 4 4 72
0 0 4 4 73
0 0 4 4 75
0 0 4 5 7 8 9
0 0 4 5 19 20 21
0 0 4 5 22 23 24
0 0 4 5 28 29 30
0 0 4 5 34 35 36
0 0 4 5 61 62 63
"

private def sumData : String := "
0 1 2 1 45 4 47 2 65 2 96 2 98 2 102 2 106 2 110 2 112 2 114 2 116 2 117 2 118 2 127 2 131 2 142 2 143 2
0 1 2 1 45 4 47 6 65 2 81 2 96 6 98 2 102 2 106 6 107 2 110 2 112 4 114 4 116 4 117 4 118 4 127 6 131 2 142 4 143 4 144 2
0 1 2 1 48 4 96 4 98 2 102 1 106 4 107 4 112 2 113 2 114 2 116 2 117 2 118 2 122 1 123 4 131 2 143 2 144 2 149 1 162 1
0 1 2 1 53 3 54 1 65 1 68 4 96 4 98 2 106 4 110 4 112 4 114 4 116 4 117 4 118 4 120 1 123 4 126 4 127 4 142 4 143 4
0 1 3 1 5 2 8 1 14 1 17 2 21 2 39 1 44 3 49 2 53 4 83 3 106 8 116 4 118 4 126 1 127 1 143 4 145 4
0 1 3 1 8 1 48 3 66 3 96 3 106 3 112 3 114 3 123 3 131 3 142 3
0 1 3 1 26 1 68 3 87 3 96 3 98 3 102 1 106 3 107 3 112 3 116 3 117 3 118 3 123 3 126 3 127 3 131 3 137 1 143 3
0 1 8 1 49 4 51 4 53 1 83 4 91 4 96 4 104 4 105 4 106 4 107 4 116 4 117 4 118 4 123 4 131 3 143 4 145 4
0 1 8 1 52 4 79 4 87 4 88 4 91 4 96 4 102 4 106 4 107 4 115 4 116 4 117 4 118 4 123 4 126 4 127 4
0 1 8 1 52 4 79 4 88 4 91 4 96 4 102 4 106 4 114 4 115 4 116 4 117 4 118 4 123 4 126 4 127 4 142 4
0 1 9 1 49 5 51 3 83 3 91 5 96 5 104 3 105 5 106 5 107 5 116 3 117 3 118 3 123 5 127 2 131 3 143 3 145 3
0 1 9 1 55 4 79 1 86 1 87 5 88 4 91 5 96 5 102 4 106 5 107 5 109 3 115 4 116 4 117 4 118 4 123 5 126 1 127 5 131 3
0 1 9 1 55 4 79 1 86 1 88 4 91 5 96 5 102 4 106 5 109 3 114 5 115 4 116 4 117 4 118 4 123 5 126 1 127 5 131 3 142 5
0 1 12 1 45 4 47 3 53 3 57 3 81 2 91 4 96 3 98 3 106 3 107 2 110 1 112 1 114 1 116 3 117 3 118 3 127 3 133 1 142 1 143 3 147 1 163 2
0 1 47 1 48 3 57 2 81 2 91 3 96 4 98 2 102 2 106 4 107 2 110 2 112 2 114 2 116 2 117 2 118 2 123 3 127 1 131 2 137 1 142 2 143 2
0 1 47 3 49 3 57 3 83 3 91 3 96 3 98 3 105 3 106 3 107 3 116 3 117 3 118 3 123 3 127 3 131 3 143 3
0 1 57 3 58 4 83 4 91 4 96 4 98 3 102 4 104 4 105 4 106 4 107 4 110 4 112 4 116 3 117 8 118 3 122 1 123 4 127 4 131 3 143 3
0 1 57 3 84 4 91 4 96 4 98 3 102 4 106 4 107 4 110 4 112 4 113 4 114 4 116 3 117 3 118 3 122 1 123 4 126 4 127 4 131 3 143 3
0 1 58 4 83 4 91 4 96 4 98 3 102 1 104 4 105 4 106 4 107 4 116 3 117 4 118 3 122 1 123 4 127 4 131 3 143 3 145 3
0 2 2 1 12 1 53 1 54 1 65 2 84 4 96 4 98 1 106 4 107 4 110 3 112 4 113 4 114 4 116 4 117 4 118 4 123 4 126 4 127 4 137 4 143 4 144 1
0 2 2 2 9 1 15 1 27 3 32 3 47 1 54 2 65 3 96 9 106 9 112 12 116 6 117 6 118 6 123 8 126 8 127 9 128 3 131 3 137 1 142 9 143 6 144 3
0 2 9 1 25 1 46 6 86 3 88 3 91 6 96 6 102 3 106 6 114 6 115 3 116 3 117 3 118 3 127 6 131 3 137 3 142 6
0 2 9 1 46 6 86 3 87 6 88 3 91 6 96 6 102 3 106 6 107 6 109 3 115 3 116 3 117 3 118 3 127 6 131 3 137 3
0 2 9 2 25 2 55 9 79 1 86 1 88 9 91 10 96 10 102 9 106 10 114 10 115 9 116 9 117 9 118 9 123 10 126 1 127 10 131 6 142 10
0 2 13 2 33 1 45 8 47 8 57 6 81 1 91 8 96 8 98 6 106 8 107 5 110 3 112 3 113 1 116 6 117 6 118 6 127 8 131 6 142 3 143 6 162 3 163 2
0 2 15 1 27 3 39 3 47 7 53 7 57 7 87 12 91 8 96 15 98 6 105 3 106 15 107 15 112 9 116 12 118 12 120 1 123 8 126 8 127 15 143 12
0 2 46 8 49 1 83 6 91 8 96 7 98 6 104 6 105 7 106 7 107 7 116 6 117 6 118 6 127 7 131 6 143 6 145 6
0 2 49 1 75 7 83 7 91 2 96 1 102 6 104 6 105 7 106 1 107 1 110 7 116 7 117 7 118 7 123 2 126 1 127 1 137 6
0 3 2 1 13 2 44 1 47 2 79 6 87 6 88 6 96 6 106 6 107 6 115 6 116 6 117 6 118 6 123 3 126 4 127 6 137 8
0 3 2 1 13 2 44 1 47 2 79 6 88 6 96 6 106 6 114 6 115 6 116 6 117 6 118 6 123 3 126 4 127 6 137 8 142 6
0 3 2 1 13 2 47 2 50 6 54 1 65 1 84 6 96 6 106 6 107 6 110 6 112 6 113 6 114 6 116 6 117 6 118 6 123 4 126 4 137 8 143 6
0 3 2 3 15 1 27 3 53 6 54 3 65 3 68 6 87 9 96 16 98 6 105 7 106 16 107 16 112 9 116 9 117 9 118 9 123 12 125 4 126 8 127 16 143 9
0 3 2 3 45 12 47 2 65 2 84 8 96 2 98 6 102 10 106 2 107 2 110 2 112 8 113 8 114 8 116 8 117 8 118 8 127 2 131 6 143 8 144 6
0 3 2 4 8 3 48 12 53 3 96 12 106 12 112 12 114 12 116 12 117 12 118 12 123 12 131 9 142 12 143 12 144 12
0 3 3 4 48 12 96 12 98 12 106 12 112 12 114 12 116 12 117 12 118 12 123 12 131 12 142 12 143 12 144 12
0 3 9 2 24 2 46 11 86 8 88 3 91 11 96 11 102 3 106 11 114 11 115 3 116 3 117 3 118 3 127 11 131 6 137 3 142 11
0 4 3 3 9 2 12 3 24 2 47 11 79 6 86 8 87 20 88 12 96 20 106 20 107 20 115 12 116 12 117 12 118 12 123 9 126 9 127 20 131 6 137 9
0 4 3 3 9 2 12 3 24 2 79 6 86 8 88 1 96 9 106 9 114 9 115 12 116 12 117 12 118 12 123 9 126 9 127 9 131 6 137 9 142 9 163 11
0 4 3 4 8 4 14 4 16 6 21 1 49 8 53 4 83 16 96 4 106 4 116 16 117 16 118 16 123 12 126 4 127 4 131 12 143 16 145 16
0 4 8 3 25 4 55 13 88 13 91 13 96 13 102 16 106 13 114 13 115 16 116 16 117 16 118 16 123 13 127 13 131 12 132 3 142 13 163 3
0 4 8 3 55 11 79 2 86 2 87 13 88 11 91 13 96 13 102 11 106 13 107 13 109 9 115 11 116 11 117 11 118 11 123 13 126 2 127 13 131 9
0 4 8 3 55 11 79 2 86 2 88 11 91 13 96 13 102 11 106 13 109 9 114 13 115 11 116 11 117 11 118 11 123 13 126 2 127 13 131 9 142 13
0 4 8 4 25 5 85 15 88 16 91 16 96 16 102 4 106 16 114 16 115 20 116 20 117 20 118 20 123 16 126 16 127 16 131 16 132 4 142 16 145 1 163 4
0 4 9 4 24 3 55 16 79 4 86 4 88 16 91 20 96 20 102 16 106 20 114 20 115 13 116 16 117 16 118 16 123 20 126 4 127 20 131 12 142 20 143 3
0 4 33 7 39 5 47 12 57 12 91 16 96 28 98 12 106 28 107 7 110 16 112 16 113 7 116 12 118 12 123 16 126 16 127 28 131 12 142 21 143 12
0 5 2 3 9 1 12 3 24 1 44 3 47 4 79 9 86 4 87 16 88 12 96 16 106 16 107 16 115 12 116 12 117 12 118 12 123 9 126 12 127 16 131 3 137 9
0 5 2 3 9 1 12 3 24 1 44 3 79 9 86 4 88 8 96 12 106 12 114 12 115 12 116 12 117 12 118 12 123 9 126 12 127 12 131 3 137 9 142 12 163 4
0 5 2 3 9 1 12 3 44 3 79 9 86 3 88 12 96 12 106 12 107 3 109 3 113 3 114 15 115 12 116 12 117 12 118 12 123 9 126 12 127 12 130 3 131 3 137 9 142 12
0 5 2 3 9 1 26 3 30 4 33 3 39 5 47 9 53 3 54 8 65 17 96 21 106 21 114 12 116 20 118 20 123 12 126 12 127 21 137 9 142 21 143 20 145 3
0 6 2 2 15 1 21 6 27 3 30 3 37 4 39 3 44 2 47 16 65 16 69 4 87 15 96 24 105 3 106 24 118 12 119 16 123 6 126 8 127 24 137 16 143 16
0 6 9 6 28 5 49 15 91 30 96 15 105 15 106 15 107 15 109 20 110 15 113 15 118 15 120 2 123 30 126 15 127 15 131 20 150 15
0 7 2 7 14 4 45 28 47 12 65 12 87 12 96 12 102 16 106 12 107 12 110 12 112 12 116 12 117 12 118 12 127 12 143 12
0 7 2 7 15 4 45 28 47 16 65 16 87 16 96 16 102 12 106 16 107 16 110 16 112 16 116 16 117 16 118 16 127 16 143 16
0 8 3 3 9 1 13 6 24 1 47 13 79 15 86 4 87 22 88 18 96 22 106 22 107 22 115 18 116 18 117 18 118 18 123 9 126 9 127 22 131 3 137 24
0 8 3 3 9 1 13 6 24 1 47 13 79 15 86 4 88 18 96 22 106 22 114 22 115 18 116 18 117 18 118 18 123 9 126 9 127 22 131 3 137 24 142 22
0 8 3 3 9 1 13 6 47 6 79 15 86 3 88 12 96 15 106 15 109 3 114 15 115 18 116 18 117 18 118 18 123 9 126 9 127 15 131 3 137 24 142 15 163 6
0 8 3 6 9 4 12 6 25 3 57 3 79 12 88 18 96 18 106 18 114 18 115 24 116 24 117 24 118 24 123 18 126 18 127 18 131 12 137 18 142 18 163 6
0 8 3 15 9 13 38 13 48 39 96 39 106 39 112 39 114 39 116 39 118 39 123 39 131 39 142 39 143 39 144 39
0 8 25 5 29 5 31 5 49 7 91 23 96 16 98 15 102 9 104 9 105 16 106 16 107 16 110 25 123 23 126 16 127 16 131 15 137 9
0 9 2 3 4 2 6 6 17 2 21 4 39 6 44 3 47 24 49 12 59 2 65 24 83 18 96 16 105 6 106 16 116 24 118 24 123 9 127 24 137 24 143 24
0 9 2 3 12 8 15 8 17 12 21 12 26 8 38 23 44 3 49 12 83 60 112 32 123 9 137 24
0 9 2 6 8 3 27 8 32 9 47 11 53 12 54 4 65 15 81 8 96 35 106 35 107 35 112 36 113 27 116 27 117 27 118 27 122 2 123 24 126 24 127 35 137 9 143 27 144 12
0 9 13 4 32 13 47 15 50 51 53 27 57 27 81 12 91 36 96 51 98 27 106 51 107 12 110 52 112 52 116 27 117 27 118 27 123 36 126 36 142 39 143 27
0 10 2 10 12 3 26 12 53 20 54 9 68 20 87 39 96 39 98 20 106 39 107 39 112 39 116 20 117 20 118 20 123 39 126 39 127 39 143 20
0 11 2 9 9 4 27 12 32 12 47 12 53 12 54 9 65 24 81 12 96 48 106 48 107 48 112 48 113 36 116 36 117 36 118 36 123 36 126 36 127 48 137 12 143 36 144 12
0 11 8 5 46 26 86 13 87 26 88 13 91 26 96 26 102 13 106 26 107 26 109 13 115 13 116 13 117 13 118 13 127 26 131 13 137 13
0 12 2 4 15 2 18 12 27 6 30 3 33 9 39 9 47 32 54 4 59 2 62 6 65 36 96 48 112 9 114 3 116 36 118 36 123 16 126 16 127 48 137 32 142 30 143 36
0 12 2 13 8 9 14 3 27 12 53 9 68 36 87 27 96 39 105 12 106 39 107 39 112 36 116 36 117 36 118 36 123 39 126 39 127 39 131 27 143 36
0 12 3 3 12 13 15 13 17 16 21 16 26 13 38 33 49 9 83 80 112 52 123 9 137 39
0 12 3 16 9 13 26 13 33 13 68 39 96 39 102 13 106 39 112 39 116 39 117 39 118 39 123 39 126 39 127 39 131 39 137 13 142 39 143 39
0 12 3 16 9 13 26 13 68 39 96 39 102 13 106 39 112 39 114 39 116 39 117 39 118 39 123 39 126 39 127 39 131 39 137 13 142 39 143 39
0 12 12 1 15 12 21 12 27 5 55 48 65 45 66 9 83 48 91 48 96 48 98 36 105 36 106 48 112 24 116 72 117 72 118 72 123 48 127 48 131 36 143 72 145 27
0 13 2 15 9 8 46 48 86 24 88 3 96 48 102 3 106 48 107 21 109 24 113 21 114 27 115 24 116 24 117 3 118 24 122 3 127 48 131 24 142 27 150 21
0 13 12 4 14 4 25 9 29 9 49 12 91 40 96 28 98 27 105 28 106 28 107 28 110 36 123 40 126 28 127 28 131 27 137 12
0 14 3 11 8 10 53 10 66 20 84 33 96 33 102 13 106 33 107 33 110 13 112 33 113 33 114 33 116 20 117 20 118 20 123 33 126 33 127 33 131 30 137 13 143 20 145 20
0 15 2 6 8 1 13 1 26 7 33 14 39 14 47 32 53 1 54 6 65 37 96 56 106 56 107 14 112 28 113 14 116 41 118 41 123 24 126 24 127 56 131 3 137 35 142 42 143 41 145 4
0 15 2 6 8 1 13 1 26 7 33 14 39 14 47 32 53 4 54 6 65 37 72 14 96 56 106 56 112 28 116 41 118 41 123 24 126 24 127 56 137 35 142 42 143 41 145 4
0 15 2 8 8 3 13 4 26 12 32 15 47 13 53 12 54 8 65 17 96 45 106 45 112 60 116 29 117 29 118 29 123 32 126 32 127 45 137 25 142 45 143 29 144 12
0 15 2 8 8 3 13 4 26 12 38 15 47 13 53 3 54 8 65 17 87 45 96 45 106 45 107 45 112 60 116 29 118 29 123 32 126 32 127 45 131 9 137 25 143 29 144 12
0 15 2 9 8 4 14 4 16 12 21 6 44 9 47 20 49 32 53 4 65 20 83 36 96 24 106 24 116 36 117 36 118 36 123 27 126 4 127 24 131 12 137 20 143 36 145 16
0 15 2 9 8 4 14 4 20 12 44 9 47 20 49 32 53 4 65 20 83 36 96 24 105 48 106 24 116 36 117 36 118 36 123 27 126 4 127 24 131 12 137 20 143 36 145 16
0 16 3 6 9 2 27 6 30 8 33 15 39 13 47 48 65 52 66 6 81 6 96 66 106 66 107 66 113 60 116 52 118 52 123 18 126 18 127 66 131 6 137 48 143 52
0 16 3 7 5 13 8 4 15 6 17 13 21 13 27 2 44 21 47 39 49 21 53 16 65 39 83 49 106 52 112 6 116 55 117 55 118 55 127 39 137 39 143 55 145 16
0 16 3 25 9 21 14 4 48 75 62 12 96 75 102 10 106 75 110 6 112 63 114 63 116 63 117 63 118 63 123 75 131 63 137 10 142 63 143 63 144 57 145 6
0 16 8 12 24 9 55 52 86 8 88 44 91 52 96 52 102 44 106 52 114 52 115 35 116 44 117 44 118 44 123 52 127 52 131 36 134 8 142 52 143 9
0 18 2 6 4 18 15 3 27 9 30 4 33 15 39 14 47 48 54 6 59 18 62 9 65 56 71 15 106 54 112 15 116 56 118 56 123 24 126 24 127 72 137 48 142 45 143 56
0 18 2 6 4 18 27 8 30 8 33 15 39 13 44 2 47 48 50 12 54 4 65 52 106 54 107 9 113 15 116 52 118 52 123 22 126 24 127 60 129 6 137 48 142 45 143 52
0 18 2 6 12 16 15 30 17 38 21 38 27 26 38 67 44 6 49 24 83 190 112 78 123 18 137 48
0 18 2 18 12 6 15 8 53 36 54 18 62 24 66 36 75 67 96 72 98 36 106 72 110 98 112 67 114 48 116 67 117 67 118 67 123 72 126 72 127 72 142 48
0 18 3 6 8 2 13 13 24 2 47 15 56 2 79 31 86 8 88 25 96 33 106 33 114 33 115 37 116 39 117 39 118 39 123 18 126 18 127 33 131 8 137 52 142 33 143 2 163 14
0 18 12 7 14 7 47 26 57 33 75 16 87 49 91 51 96 77 98 33 105 28 106 77 107 77 110 65 112 49 116 49 117 49 118 49 123 51 126 51 127 77 131 33 137 21 143 33
0 19 2 13 15 8 48 52 54 13 65 13 96 52 98 20 102 24 106 52 110 32 112 52 114 52 116 33 117 33 118 33 123 52 131 20 137 24 142 52 143 33 144 20
0 20 2 12 9 4 12 12 25 3 44 12 57 3 79 36 88 48 96 48 106 48 114 48 115 48 116 48 117 48 118 48 123 36 126 48 127 48 131 12 137 36 142 48
0 20 2 12 9 4 26 12 33 15 39 21 47 36 53 12 54 12 65 48 72 15 96 84 106 84 112 48 114 24 116 84 118 84 123 48 126 48 127 84 137 36 142 69 143 84 145 12
0 20 2 12 9 4 26 12 33 21 39 21 47 36 54 36 65 72 96 84 106 84 107 21 112 42 113 21 116 84 118 84 123 48 126 48 127 84 131 12 137 36 142 63 143 84 145 12 146 6
0 20 3 11 8 8 12 13 24 8 56 13 79 20 86 32 88 1 96 33 106 33 114 33 115 44 116 52 117 52 118 52 123 33 126 33 127 33 131 32 137 39 142 33 143 8 163 51
0 20 3 11 8 8 12 13 56 8 79 20 86 32 88 1 96 33 106 33 109 32 114 33 115 52 116 52 117 52 118 52 123 33 126 33 127 33 131 32 137 39 142 33 163 51
0 20 3 17 8 16 53 16 66 64 75 64 96 51 102 13 106 51 110 64 112 64 114 51 116 64 117 64 118 64 123 51 126 51 127 51 131 48 137 13 142 51
0 20 3 17 8 16 53 16 68 64 96 51 102 13 106 51 110 64 112 64 114 51 116 64 117 64 118 64 123 51 126 51 127 51 131 48 137 13 142 51 143 64
0 21 2 15 5 36 8 8 12 4 14 12 17 36 21 36 44 15 49 60 53 32 65 4 83 36 106 144 116 36 117 36 118 36 123 45 137 16 143 36 145 32
0 21 3 15 12 13 53 39 58 39 68 39 96 39 98 39 104 39 106 39 110 39 112 39 114 39 116 39 117 39 118 39 123 39 127 39 137 39 142 39 143 39
0 21 3 16 12 12 53 30 58 48 75 18 96 48 98 30 104 48 106 48 110 36 112 48 114 48 116 48 117 48 118 48 123 48 127 48 137 36 142 48 143 30 144 30
0 23 2 19 14 14 48 76 54 19 62 42 96 76 98 34 102 35 106 76 110 21 112 34 114 34 116 34 117 34 118 34 123 76 131 34 137 16 142 34 143 34 144 13 145 21
0 24 3 45 9 39 15 13 27 39 62 39 68 117 96 104 106 104 112 117 114 65 116 117 117 117 118 117 123 104 126 104 127 104 131 117 142 65 143 117
0 25 2 27 9 8 14 12 16 36 21 3 44 27 49 96 83 111 96 12 98 24 106 12 116 48 117 111 118 48 123 81 126 12 127 12 131 48 143 48 145 48
0 25 13 2 15 25 21 25 27 11 44 100 55 100 65 92 66 17 83 100 91 100 96 100 98 75 105 75 106 100 112 50 116 150 117 150 118 150 127 100 131 75 143 150 145 58
0 26 2 30 5 115 9 16 27 40 30 56 33 105 39 91 53 48 54 30 65 30 81 40 106 460 107 145 113 105 116 78 118 78 123 120 126 120 127 120 142 315 143 78 144 48
0 26 2 30 9 16 15 5 27 5 30 21 39 21 46 120 54 30 65 20 66 48 87 105 96 120 102 10 105 15 106 120 107 120 116 20 118 20 127 120 131 48 143 20
0 26 3 26 4 60 7 80 8 26 15 39 17 65 21 65 27 13 39 26 49 78 53 26 83 78 106 260 116 104 118 104 123 78 131 78 143 104 145 104
0 27 2 9 12 27 14 21 20 61 26 24 30 32 39 32 54 9 87 160 96 36 105 84 106 36 123 36 126 36 127 36 137 72
0 27 3 36 15 13 27 39 68 117 87 104 96 104 98 117 106 104 107 104 112 117 116 117 117 117 118 117 123 104 126 104 127 104 131 117 143 117
0 28 8 21 24 26 47 14 85 91 86 13 88 92 91 91 96 105 102 1 106 105 114 105 115 92 116 92 117 92 118 92 123 91 126 91 127 105 131 78 132 15 134 14 142 105
0 29 13 8 14 6 25 21 29 21 49 34 91 92 96 58 98 63 105 58 106 58 107 58 110 84 123 92 126 58 127 58 131 63 137 24
0 32 3 51 9 43 15 6 48 153 96 153 102 18 106 153 110 24 112 153 114 153 116 129 117 129 118 129 123 153 131 129 137 18 142 153 143 129 144 129
0 32 3 60 9 52 18 39 68 156 96 156 110 156 112 156 114 117 116 156 117 156 118 156 123 156 126 156 127 156 131 156 142 117 143 156
0 32 3 60 9 52 39 45 48 180 96 180 106 180 112 135 114 180 116 135 118 135 123 180 131 135 142 180 143 135 144 135
0 33 2 26 8 15 14 8 27 32 32 39 47 13 53 60 54 26 65 39 96 117 106 117 112 156 116 99 117 99 118 99 123 104 126 104 127 117 137 13 142 117 143 99 144 60
0 35 2 33 5 68 9 16 12 6 14 18 17 68 21 68 44 33 49 132 53 48 65 6 83 54 106 272 116 54 117 54 118 54 123 99 137 24 143 54 145 48
0 36 3 21 8 16 53 16 68 64 84 64 96 63 102 65 106 63 107 63 110 64 112 64 113 64 114 64 116 64 117 64 118 64 123 63 126 63 127 63 131 48 137 65 143 64
0 36 3 23 9 14 12 25 25 14 65 14 79 44 88 69 96 69 106 69 114 69 115 100 116 100 117 100 118 100 123 69 126 69 127 69 131 42 137 89 142 69 163 31
0 37 8 18 24 13 46 91 86 52 88 39 91 91 96 91 102 39 106 91 114 91 115 39 116 39 117 39 118 39 127 91 131 39 137 39 142 91
0 39 2 26 8 13 13 13 26 39 33 48 38 64 53 13 54 26 65 13 96 104 106 104 112 208 116 65 118 65 123 104 126 104 127 104 131 39 137 39 142 104 143 65 144 52
0 39 2 26 8 13 14 8 27 32 38 37 47 39 53 52 54 26 65 65 66 52 87 111 96 143 105 32 106 143 107 143 112 148 116 65 118 65 123 104 126 104 127 143 137 39 143 65
0 39 3 39 5 116 8 39 15 48 17 87 18 116 21 87 26 12 39 39 49 117 53 39 83 69 112 48 116 156 118 156 123 117 131 117 143 156 145 156
0 40 8 17 25 13 46 91 86 39 88 52 91 91 96 91 102 52 106 91 114 91 115 52 116 52 117 52 118 52 127 91 131 39 137 52 142 91
0 40 8 27 12 4 26 3 49 121 51 121 53 27 83 96 91 121 96 121 104 121 105 121 106 121 107 121 112 12 116 108 117 108 118 108 123 121 131 81 137 12 143 108 145 108
0 41 2 23 9 7 12 24 25 7 44 23 65 7 79 68 88 92 96 92 106 92 114 92 115 96 116 96 117 96 118 96 123 69 126 92 127 92 131 21 137 79 142 92 163 4
0 41 12 16 32 53 47 59 50 223 53 123 57 123 81 64 91 164 96 223 98 123 106 223 107 64 110 212 112 212 116 123 117 123 118 123 123 164 126 164 142 159 143 123
0 43 3 49 14 19 27 51 68 153 87 71 96 147 98 153 102 25 105 76 106 147 107 147 112 153 116 153 117 153 118 153 123 147 126 147 127 147 131 153 137 25 143 153
0 48 2 16 4 48 6 9 15 8 27 24 30 24 33 45 39 39 47 128 50 24 54 28 63 135 65 156 106 135 116 156 118 156 123 64 126 64 127 168 128 24 137 128 143 156
0 48 2 16 4 48 15 8 18 36 27 24 30 24 33 45 39 39 47 128 50 24 54 28 63 135 65 156 116 156 118 156 123 64 126 64 127 168 128 24 130 27 137 128 143 156
0 48 2 16 4 48 15 8 27 24 30 24 33 45 39 39 47 128 50 33 54 16 61 9 65 156 106 144 116 156 118 156 123 64 126 64 127 159 128 15 137 128 142 144 143 156
0 48 2 16 15 8 27 24 30 24 33 45 39 39 47 128 54 28 62 12 65 156 72 45 96 192 106 192 116 156 118 156 123 64 126 64 127 192 137 128 141 12 142 135 143 156
0 51 3 45 8 43 14 43 20 66 44 135 47 26 49 92 53 172 65 26 83 198 96 69 105 264 106 69 116 198 117 198 118 198 126 43 127 69 137 26 143 198 145 172
0 52 2 60 4 60 9 32 30 24 33 45 39 39 46 240 50 60 53 72 54 60 65 60 66 72 106 180 107 45 113 45 116 60 118 60 127 180 142 135 143 60
0 52 3 13 15 36 26 61 62 39 75 122 96 39 102 169 106 39 112 122 116 122 117 122 118 122 123 39 126 39 127 39 137 169
0 52 3 52 8 52 26 39 33 75 38 100 53 52 66 169 96 156 106 156 112 325 116 39 118 39 123 156 126 156 127 156 131 156 142 156 143 39 145 39
0 52 3 52 8 52 26 39 33 75 38 100 53 208 66 169 96 156 106 156 112 325 116 39 118 39 123 156 126 156 127 156 142 156 143 39 145 39
0 53 3 53 8 53 15 60 20 180 27 73 30 108 39 108 53 212 66 105 87 540 96 159 105 180 106 159 116 107 118 107 123 159 126 159 127 159 143 107 145 107
0 54 3 18 8 6 13 39 24 8 47 45 56 6 79 93 86 32 87 99 88 67 96 99 106 99 107 99 115 117 116 117 117 117 118 117 123 54 126 54 127 99 131 24 137 156 163 50
0 54 3 18 8 6 13 39 24 8 47 45 56 6 79 93 86 32 88 117 96 149 106 149 114 149 115 117 116 117 117 117 118 117 123 54 126 54 127 149 131 24 137 156 142 149
0 54 3 54 8 54 14 45 19 135 27 39 30 64 33 120 39 104 53 216 61 45 62 135 66 75 96 162 116 141 118 141 123 162 126 162 127 162 142 405 143 141 145 141
0 55 9 23 12 24 26 18 49 147 51 147 65 24 83 21 91 147 96 147 104 147 105 147 106 147 107 147 112 72 116 93 117 93 118 93 123 147 131 69 137 96 143 93 145 69
0 56 3 57 9 43 27 57 32 75 47 96 65 96 81 42 96 267 106 267 107 42 112 300 116 225 117 225 118 225 123 171 126 171 127 267 131 129 137 96 142 225 143 225 144 129
0 59 2 25 9 4 12 4 26 28 33 56 39 56 47 124 54 25 65 153 96 224 106 224 107 56 112 112 113 56 116 165 118 165 123 100 126 100 127 224 131 12 137 140 142 168 143 165 145 12
0 60 2 26 8 6 13 13 26 39 31 45 39 60 47 91 53 24 54 26 65 104 87 195 96 195 106 195 107 195 116 128 118 128 123 104 126 104 127 195 137 130 143 128 144 24
0 60 2 52 4 52 8 32 15 39 17 39 21 39 27 13 39 26 44 52 48 208 53 8 59 52 83 78 106 156 116 104 118 104 123 156 131 96 143 104 145 104
0 61 12 21 15 28 47 99 57 120 75 76 87 196 91 181 96 280 98 120 105 84 106 280 107 280 110 272 112 196 116 196 117 196 118 196 123 181 126 181 127 280 131 120 137 63 143 120
0 61 13 28 14 21 47 99 57 71 75 76 87 147 91 132 96 231 98 71 105 84 106 231 107 231 110 223 112 147 116 147 117 147 118 147 123 132 126 132 127 231 131 71 137 112 143 71
0 62 2 46 9 19 15 23 27 69 38 66 47 83 53 57 54 46 65 129 66 57 87 198 96 267 105 69 106 267 107 267 112 264 116 129 118 129 123 184 126 184 127 267 137 83 143 129
0 63 2 33 8 12 12 36 24 16 44 33 56 12 79 96 86 64 87 132 88 68 96 132 106 132 107 132 115 144 116 144 117 144 118 144 123 99 126 132 127 132 131 48 137 108 163 76
0 63 2 33 8 12 12 36 24 16 44 33 56 12 79 96 86 64 88 68 96 132 106 132 114 132 115 144 116 144 117 144 118 144 123 99 126 132 127 132 131 48 137 108 142 132 163 76
0 63 2 33 8 12 12 36 24 16 44 33 56 36 79 96 88 132 96 132 106 132 114 132 115 144 116 144 117 144 118 144 123 99 126 132 127 132 131 48 137 108 142 132 163 12
0 64 3 16 4 13 13 52 15 32 17 48 21 48 26 60 38 120 47 52 49 48 59 13 83 240 106 39 112 240 123 48 127 52 137 208
0 64 3 16 13 52 15 32 17 48 18 13 21 48 26 60 38 120 47 52 49 48 83 240 96 52 112 240 123 48 127 52 137 208
0 65 2 39 9 13 15 12 20 48 26 3 44 39 47 117 49 156 65 117 83 144 96 117 105 192 106 117 112 12 116 156 117 156 118 156 123 117 127 117 131 39 137 117 143 156 145 39
0 72 2 24 4 12 13 48 15 78 17 110 21 110 27 90 38 205 44 24 47 48 49 96 59 12 83 550 106 36 112 270 123 72 127 48 137 192
0 72 3 18 13 78 14 78 17 122 21 122 27 78 38 211 49 54 83 610 112 234 123 54 137 234
0 74 2 46 9 16 13 23 26 69 32 81 47 59 53 48 54 46 65 82 96 243 106 243 112 324 116 130 117 130 118 130 123 184 126 184 127 243 137 128 142 243 143 130 144 48
0 74 2 46 9 16 13 23 26 69 38 81 47 59 54 46 65 82 87 243 96 243 106 243 107 243 112 324 116 130 118 130 123 184 126 184 127 243 131 48 137 128 143 130 144 48
0 75 2 64 8 39 26 64 32 87 47 5 53 156 54 64 65 69 96 261 106 261 112 348 116 225 117 225 118 225 123 256 126 256 127 261 137 5 142 261 143 225 144 92 145 64
0 75 2 64 8 39 26 64 38 87 47 5 53 156 54 64 65 69 66 92 87 261 96 261 106 261 107 261 112 348 116 133 118 133 123 256 126 256 127 261 137 5 143 133 145 64
0 75 2 65 8 40 21 65 30 39 39 39 46 260 53 117 54 65 65 65 66 117 87 195 96 260 106 260 116 65 118 65 127 260 143 65
0 75 2 65 8 40 30 52 39 52 46 260 53 36 54 65 65 65 66 156 87 260 96 260 106 260 107 260 116 65 118 65 127 260 131 120 143 65
0 78 2 26 12 15 14 13 16 39 21 37 26 8 44 26 47 148 49 104 65 163 83 154 96 148 106 148 112 9 116 163 117 163 118 163 123 78 127 148 137 208 143 163
0 79 2 73 9 35 26 73 31 81 39 108 47 59 54 73 65 132 66 32 87 351 96 351 106 351 107 351 116 205 118 205 123 292 126 292 127 351 131 105 137 59 143 205 145 73
0 79 2 73 9 35 26 73 31 81 39 108 47 59 54 73 65 132 87 351 96 351 106 351 107 351 116 237 118 237 123 292 126 292 127 351 131 105 137 59 143 237 144 32 145 73
0 80 2 48 9 16 21 84 26 48 39 63 47 144 53 48 54 48 65 192 87 252 96 336 106 336 112 189 116 252 118 252 123 192 126 192 127 336 137 144 143 252 145 48 147 3
0 80 3 44 8 32 12 52 24 33 56 32 79 80 86 132 87 132 96 132 106 132 107 132 115 179 116 208 117 208 118 208 123 132 126 132 127 132 131 128 137 156 143 29 163 208
0 80 3 72 9 52 18 93 32 93 47 156 53 156 65 156 66 156 96 372 110 216 112 372 116 156 117 156 118 156 123 216 126 216 127 372 137 156 142 279 143 156
0 86 3 41 8 26 15 39 16 60 21 80 27 13 47 195 49 123 53 26 65 195 83 260 96 195 106 195 112 39 116 299 117 299 118 299 123 123 127 195 131 78 137 195 143 299 145 104
0 87 2 52 8 23 12 16 26 64 32 87 47 53 53 92 54 52 65 121 96 261 106 261 112 348 116 213 117 213 118 213 123 208 126 208 127 261 137 117 142 261 143 213 144 92
0 87 2 52 8 23 12 16 26 64 38 87 47 53 53 23 54 52 65 121 66 92 87 261 96 261 106 261 107 261 112 348 116 121 118 121 123 208 126 208 127 261 131 69 137 117 143 121
0 90 2 78 5 249 8 48 14 24 27 96 30 160 33 300 39 260 53 48 54 78 61 96 65 78 106 996 116 270 118 270 123 312 126 312 127 312 131 144 142 996 143 270 144 192
0 90 2 78 5 341 8 48 27 104 30 168 33 315 39 273 53 192 54 78 65 78 81 104 106 1364 107 419 113 315 116 270 118 270 123 312 126 312 127 312 142 945 143 270 144 192
0 91 2 105 9 56 14 15 48 213 54 45 65 45 96 213 102 60 106 213 110 45 112 213 114 213 116 213 117 213 118 213 122 60 123 420 131 168 142 213 143 213 144 168
0 91 3 64 8 55 32 103 47 117 53 55 65 117 66 220 96 309 106 309 110 192 112 412 116 117 117 117 118 117 123 192 126 192 127 309 131 165 137 117 142 309 143 117
0 92 3 96 9 73 13 51 53 219 84 288 96 288 106 288 107 288 110 204 112 288 113 288 114 288 116 219 117 219 118 219 123 288 126 288 127 288 137 153 143 219 144 84 145 135
0 92 3 96 9 73 13 51 58 288 96 288 104 288 106 288 110 204 112 288 114 288 116 219 117 219 118 219 123 288 127 288 131 219 137 153 142 288 143 219 144 84 145 135
0 94 3 34 8 14 13 65 25 14 47 79 56 14 79 153 87 181 88 181 96 181 106 181 107 181 115 209 116 209 117 209 118 209 123 102 126 102 127 181 131 56 137 260 145 14 163 28
0 94 3 34 8 14 13 65 25 14 47 79 56 14 79 153 88 181 96 181 106 181 114 181 115 209 116 209 117 209 118 209 123 102 126 102 127 181 131 56 137 260 142 181 145 14 163 28
0 98 2 102 4 96 9 52 13 12 14 48 17 72 21 72 39 39 44 102 48 384 49 24 59 96 83 117 106 288 116 156 118 156 123 306 131 156 137 36 143 156 145 156
0 99 3 75 8 67 12 26 53 268 58 225 65 26 66 147 96 225 104 225 106 225 110 78 112 225 114 225 116 147 117 147 118 147 123 225 127 225 137 104 142 225 143 147 145 121
0 100 3 77 9 52 14 39 16 87 21 116 47 221 49 192 65 221 83 377 96 260 106 260 116 377 117 377 118 377 123 231 126 39 127 260 131 156 137 221 143 377 145 156
0 103 3 64 8 51 27 64 32 99 47 169 53 204 65 169 66 204 81 64 96 361 106 361 107 64 112 396 116 169 117 169 118 169 123 192 126 192 127 361 137 169 142 297 143 169
0 104 3 93 9 67 12 51 53 201 58 279 65 51 66 126 96 279 104 279 106 279 110 153 112 279 114 279 116 126 117 126 118 126 123 279 127 279 137 204 142 279 143 126 145 75
0 112 3 132 5 288 9 104 12 39 14 117 17 288 21 288 49 396 65 39 83 351 106 1152 116 351 117 351 118 351 123 396 131 312 137 156 143 351 145 312
0 116 3 71 8 56 12 65 25 56 56 56 79 92 87 213 88 213 96 213 106 213 107 213 115 316 116 316 117 316 118 316 123 213 126 213 127 213 131 224 137 195 145 56 163 103
0 116 3 71 8 56 12 65 25 56 56 56 79 92 88 213 96 213 106 213 114 213 115 316 116 316 117 316 118 316 123 213 126 213 127 213 131 224 137 195 142 213 145 56 163 103
0 117 2 39 13 104 15 64 17 116 21 116 26 120 38 265 44 39 49 156 83 580 112 480 123 117 137 312
0 117 2 87 8 48 12 24 14 72 17 212 19 212 21 212 44 87 49 348 53 192 83 192 116 192 117 192 118 192 123 261 137 72 143 192 145 192
0 124 2 132 4 132 9 68 12 12 15 99 17 99 21 99 27 45 39 51 44 132 48 528 59 132 83 18 106 396 112 135 116 204 118 204 123 396 131 204 137 36 143 204 145 204
0 126 13 43 33 156 38 208 47 249 57 378 81 129 91 504 96 753 98 378 106 753 107 285 110 676 112 676 113 156 116 378 118 378 123 504 126 504 127 753 131 378 142 468 143 378
0 127 3 91 8 79 13 39 47 39 53 75 58 273 96 312 104 273 106 312 110 156 112 312 114 312 116 312 117 312 118 312 123 273 127 312 131 237 137 156 142 312 143 312 144 156 145 156
0 128 3 240 9 208 15 90 27 270 53 45 62 270 75 405 96 720 106 720 112 450 114 450 116 450 117 450 118 450 123 720 126 720 127 720 142 450 143 45 144 45
0 129 2 71 8 28 12 68 25 28 44 71 56 28 79 188 87 284 88 284 96 284 106 284 107 284 115 300 116 300 117 300 118 300 123 213 126 284 127 284 131 112 137 204 145 28 163 16
0 129 2 71 8 28 12 68 25 28 44 71 56 28 79 188 88 284 96 284 106 284 114 284 115 300 116 300 117 300 118 300 123 213 126 284 127 284 131 112 137 204 142 284 145 28 163 16
0 136 2 148 9 77 15 74 27 222 33 207 38 276 47 29 53 231 54 148 65 177 96 621 106 621 112 897 116 408 118 408 123 592 126 592 127 621 137 29 142 621 143 408 144 231
0 140 12 43 33 159 38 212 47 248 53 420 57 420 81 172 91 560 96 808 98 420 106 808 107 331 110 689 112 689 113 159 116 420 118 420 123 560 126 560 127 808 142 477 143 420
0 147 2 112 8 63 24 64 46 448 86 256 88 192 96 448 102 192 106 448 114 448 115 192 116 192 117 192 118 192 122 112 127 448 131 192 132 3 137 77 142 448
0 148 3 174 9 137 15 81 19 243 27 201 47 207 65 207 96 729 112 972 114 972 116 618 117 618 118 618 123 522 126 522 127 729 131 411 137 207 140 243 142 972 143 618 144 369 145 42
0 152 3 207 5 415 9 169 13 39 14 156 17 415 21 415 47 39 49 621 53 507 83 507 106 1660 116 507 117 507 118 507 123 621 127 39 137 156 143 507 145 507
0 156 2 52 4 169 15 8 27 24 30 72 33 135 39 117 47 468 50 145 65 468 72 135 106 507 110 144 116 468 118 468 122 52 123 208 126 208 127 531 128 24 137 416 142 405 143 468
0 156 3 39 12 169 14 204 20 379 27 140 30 140 39 140 87 700 96 117 105 816 106 117 123 117 126 117 127 117 137 507
0 156 3 156 5 531 8 156 14 36 27 144 30 352 33 660 39 572 53 156 61 144 66 624 106 2124 123 468 126 468 127 468 131 468 142 2124
0 156 3 156 5 531 8 156 14 36 27 144 30 352 33 660 39 572 53 624 62 144 66 624 71 36 106 2124 123 468 126 468 127 468 142 1980
0 156 3 156 7 531 8 156 14 36 27 144 30 352 33 660 39 572 53 156 66 624 71 36 96 468 106 1980 123 468 126 468 127 468 131 468 141 144 142 1980
0 159 2 112 8 59 25 64 46 448 86 192 88 256 96 448 102 256 106 448 114 448 115 256 116 256 117 256 118 256 122 112 127 448 131 192 132 15 137 129 142 448
0 160 3 300 9 260 27 156 30 156 33 156 39 195 68 780 96 468 106 468 116 780 118 780 123 468 126 468 127 468 131 780 142 468 143 780
0 168 3 120 5 328 8 104 12 52 14 156 17 328 21 328 39 117 44 360 49 360 53 416 65 52 83 351 106 1312 116 468 118 468 137 208 143 468 145 416
0 169 2 195 4 348 7 464 9 104 15 117 17 377 21 377 27 39 39 78 44 195 49 780 53 312 83 117 106 1508 112 117 116 312 118 312 123 585 143 312 145 312
0 169 2 195 9 104 14 45 27 180 53 312 68 312 87 405 96 585 105 180 106 585 107 585 112 405 116 312 117 312 118 312 123 585 126 585 127 585 143 312
0 169 2 195 9 104 14 60 27 240 32 260 54 195 65 195 96 780 106 780 112 1040 116 780 117 780 118 780 120 8 123 780 126 780 127 780 128 180 131 320 142 780 143 780 144 320
0 172 3 99 9 56 12 93 47 75 65 168 84 372 96 372 106 372 107 372 110 204 112 372 113 372 114 372 116 336 117 336 118 336 123 297 126 297 127 372 131 168 137 447 143 336 144 168
0 176 3 72 9 28 13 129 25 21 47 129 79 324 87 345 88 345 96 345 106 345 107 345 115 408 116 408 117 408 118 408 123 216 126 216 127 345 131 84 137 516 145 21 163 63
0 176 3 72 9 28 13 129 25 21 47 129 79 324 88 408 96 345 106 345 114 345 115 408 116 408 117 408 118 408 123 216 126 216 127 345 131 84 137 516 142 345 145 21
0 176 3 321 9 277 15 109 19 327 26 268 47 18 65 18 96 981 112 1308 114 1308 116 849 117 849 118 849 123 963 126 963 127 981 131 831 137 18 140 327 142 1308 143 849 144 236 145 595
0 177 2 128 8 69 15 64 27 192 32 213 47 127 53 69 54 128 65 255 96 639 106 639 112 852 116 531 117 531 118 531 123 512 126 512 127 639 131 207 137 127 142 639 143 531 144 276
0 186 3 111 8 86 15 129 20 180 27 43 44 333 47 325 49 333 53 86 65 325 83 540 96 325 105 720 106 325 112 129 116 669 117 669 118 669 127 325 131 258 137 325 143 669 145 344
0 188 3 159 9 112 12 129 25 84 79 264 87 477 88 600 96 477 106 477 107 477 115 600 116 600 117 600 118 600 123 477 126 477 127 477 131 336 137 387 145 84
0 188 3 159 9 112 12 129 25 84 79 264 88 477 96 477 106 477 114 477 115 600 116 600 117 600 118 600 123 477 126 477 127 477 131 336 137 387 142 477 145 84 163 123
0 188 3 219 9 172 14 129 20 261 44 657 47 267 49 528 65 267 83 783 96 396 105 1044 106 396 116 783 117 783 118 783 126 129 127 396 131 516 137 267 143 783 145 516
0 188 3 276 9 229 26 207 32 327 47 153 65 153 96 981 106 981 112 1308 116 840 117 840 118 840 123 828 126 828 127 981 131 687 137 153 142 981 143 840 144 480 145 207
0 188 3 276 9 229 26 207 38 327 47 153 53 687 65 153 96 981 106 981 112 1308 114 981 116 840 118 840 123 828 126 828 127 981 137 153 142 981 143 840 144 480 145 207
0 188 3 276 9 229 26 207 38 327 47 153 65 153 66 480 87 981 96 981 106 981 107 981 112 1308 116 360 118 360 123 828 126 828 127 981 131 687 137 153 143 360 145 207
0 190 2 154 9 68 15 77 27 231 33 207 38 276 47 212 50 828 53 204 54 154 61 207 65 366 96 828 106 828 112 897 116 570 118 570 123 616 126 616 137 212 142 828 143 570 144 204
0 192 3 48 12 208 15 390 17 438 21 438 27 338 38 801 49 144 83 2190 112 1014 123 144 137 624
0 192 3 48 13 44 15 16 21 159 26 84 30 112 39 112 47 492 65 448 69 364 87 477 96 636 106 636 116 448 118 448 119 448 123 144 126 144 127 636 128 48 137 624 143 448
0 200 13 2 14 39 27 150 39 150 47 594 49 319 53 600 57 600 87 600 91 800 96 1075 98 600 105 475 106 1075 107 1075 112 450 116 600 118 600 123 800 126 481 127 1075 143 600
0 205 2 207 5 404 9 104 13 24 14 96 17 404 21 404 44 207 47 24 49 828 53 312 83 312 106 1616 116 312 117 312 118 312 123 621 127 24 137 96 143 312 145 312
0 208 3 106 9 54 27 106 31 120 33 195 39 225 47 568 53 162 65 568 81 106 96 886 106 886 107 301 113 195 116 730 118 730 123 318 126 318 127 886 137 568 142 585 143 730 144 162
0 213 2 111 8 40 15 60 20 156 27 20 44 111 47 368 49 444 53 40 65 368 83 468 96 368 105 624 106 368 112 60 116 528 117 528 118 528 123 333 127 368 131 120 137 368 143 528 145 160
0 213 2 128 8 57 15 64 27 192 38 201 47 283 53 228 54 128 65 411 66 228 87 603 96 795 105 192 106 795 107 795 112 804 116 411 118 411 123 512 126 512 127 795 137 283 143 411
0 216 3 54 13 95 15 46 26 147 38 147 47 417 65 322 87 441 96 579 105 138 106 579 107 579 112 588 116 322 118 322 123 162 126 162 127 579 137 702 143 322
0 221 2 255 9 136 15 67 20 460 26 207 30 276 39 276 53 408 54 255 65 255 87 1380 96 1020 105 460 106 1020 116 663 118 663 123 1020 125 259 126 761 127 1020 143 663 145 408
0 222 2 110 8 36 21 213 26 110 30 158 39 158 47 412 53 144 54 110 65 522 66 34 87 639 96 852 106 852 116 632 118 632 123 440 126 440 127 852 137 412 143 632 145 110
0 234 2 78 13 156 15 96 17 200 18 39 21 200 26 180 38 430 44 78 47 156 49 312 83 1000 96 156 112 720 123 234 127 156 137 624
0 236 2 132 9 40 12 15 14 45 20 177 44 132 47 396 49 528 65 411 83 531 96 396 105 708 106 396 116 531 117 531 118 531 123 396 127 396 131 120 137 456 143 531 145 120
0 236 3 104 8 60 13 39 26 117 31 177 39 236 47 455 53 60 65 416 87 767 96 767 106 767 107 767 116 656 118 656 123 312 126 312 127 767 131 180 137 572 143 656 144 240
0 236 3 192 9 133 27 192 33 225 38 300 47 501 53 399 65 501 81 192 96 1077 106 1077 107 402 112 975 113 210 116 900 118 900 123 576 126 576 127 1077 137 501 142 675 143 900 144 399
0 239 2 117 9 28 14 36 21 246 27 144 30 172 36 172 39 172 44 117 47 516 53 84 65 516 66 84 87 594 96 984 105 144 106 984 118 688 123 351 126 468 127 984 137 516 143 516
0 239 3 239 8 239 14 125 20 500 26 148 30 300 39 300 53 239 66 308 87 1500 96 717 105 500 106 717 116 648 118 648 123 717 126 717 127 717 131 717 143 648 145 648
0 241 2 199 9 89 26 199 31 216 33 351 39 405 47 257 50 1053 54 199 65 456 96 1053 106 1053 116 723 118 723 123 796 126 796 131 267 137 257 142 1053 143 723 144 68 145 199
0 241 2 199 9 89 26 199 31 216 33 351 39 405 47 257 53 267 54 199 65 456 66 68 96 1053 106 1053 116 655 118 655 123 796 126 796 127 1053 137 257 142 1053 143 655 145 199
0 243 2 105 5 176 8 24 15 36 17 176 21 176 27 12 44 105 47 528 49 420 53 96 65 528 83 588 106 704 112 36 116 624 117 624 118 624 123 315 127 528 137 528 143 624 145 96
0 249 2 143 8 60 14 44 27 176 31 192 33 312 39 360 47 364 53 60 54 143 65 507 96 936 106 936 116 747 118 747 123 572 126 572 127 936 131 180 137 364 142 936 143 747 144 240
0 253 2 159 9 56 12 144 25 42 44 159 79 450 86 18 87 636 88 618 96 636 106 636 107 636 115 618 116 618 117 618 118 618 123 477 126 636 127 636 131 168 137 432 145 42
0 256 3 64 4 52 13 208 15 338 17 402 21 402 27 390 38 795 47 208 49 192 59 52 83 2010 106 156 112 1170 123 192 127 208 137 832
0 258 2 146 9 45 15 73 27 219 31 198 39 264 47 493 54 146 65 639 66 135 87 858 96 1077 105 219 106 1077 107 1077 116 639 118 639 123 584 126 584 127 1077 131 135 137 493 143 639
0 260 2 156 9 52 15 48 16 192 21 117 26 12 44 156 47 468 49 624 65 468 83 576 96 468 106 468 112 48 116 624 117 624 118 624 123 468 127 468 131 156 137 468 143 624 145 156
0 261 2 91 8 4 12 28 26 112 33 232 39 232 47 564 53 4 54 91 65 683 96 928 106 928 107 232 112 464 113 232 116 699 118 699 123 364 126 364 127 928 131 12 137 676 142 696 143 699 144 16
0 261 2 91 8 4 12 28 26 112 33 232 39 232 47 564 53 16 54 91 65 683 72 232 96 928 106 928 112 464 116 699 118 699 123 364 126 364 127 928 137 676 142 696 143 699 144 16
0 267 2 208 4 208 8 119 12 39 14 117 17 156 21 156 39 78 44 208 48 832 59 208 83 234 106 624 116 312 118 312 123 624 131 312 137 117 143 312 145 312
0 268 3 147 5 237 9 80 15 90 17 237 21 237 27 30 47 711 49 441 53 240 65 711 83 951 106 948 116 951 117 951 118 951 123 441 127 711 137 711 143 951 145 240
0 277 2 279 9 140 26 312 32 372 54 279 65 279 96 1116 102 132 106 1116 112 1488 116 699 117 699 118 699 123 1116 126 1116 127 1116 131 420 137 132 142 1116 143 699 144 240 145 180
0 277 2 279 9 140 26 312 38 372 53 420 54 279 65 279 87 1116 96 1116 102 132 106 1116 107 1116 112 1488 116 699 118 699 123 1116 126 1116 127 1116 137 132 143 699 144 240 145 180
0 277 3 205 8 181 33 309 38 412 47 312 53 181 65 312 66 724 96 927 106 927 110 615 112 1339 116 312 118 312 123 615 126 615 127 927 131 543 137 312 142 927 143 312
0 286 2 330 9 176 14 36 27 357 33 369 38 492 53 528 54 330 65 330 96 1320 106 1320 112 1599 116 858 118 858 123 1320 126 1320 127 1320 128 108 142 1320 143 858 144 528 151 213 153 618
0 288 2 165 8 69 27 220 33 216 38 288 47 423 53 69 54 165 65 588 81 219 96 1083 106 1083 107 435 112 936 113 216 116 864 118 864 123 660 126 660 127 1083 131 207 137 423 142 648 143 864 144 276
0 300 2 260 4 260 8 160 30 104 33 195 39 169 46 1040 50 260 53 312 54 260 65 260 66 312 106 780 107 195 113 195 116 260 118 260 127 780 142 585 143 260
0 300 3 179 9 104 15 117 16 222 21 296 27 39 47 767 49 537 65 767 83 962 96 767 106 767 112 117 116 1079 117 1079 118 1079 123 537 127 767 131 312 137 767 143 1079 145 312
0 300 3 292 9 217 26 219 31 327 39 436 47 541 65 541 66 432 87 1417 96 1417 106 1417 107 1417 116 760 118 760 123 876 126 876 127 1417 131 651 137 541 143 760 145 219
0 304 3 168 9 92 26 126 33 327 39 327 47 804 50 1308 65 804 72 327 96 1308 106 1308 112 654 116 1080 118 1080 123 504 126 504 131 276 137 804 142 981 143 1080 144 150 145 126
0 304 3 168 9 92 26 126 33 327 39 327 47 804 65 804 96 1308 106 1308 107 327 112 654 113 327 116 1080 118 1080 123 504 126 504 127 1308 131 276 137 804 142 981 143 1080 144 150 145 126
0 309 2 169 8 66 14 52 27 208 31 222 39 296 47 494 53 264 54 169 65 663 66 264 87 962 96 1170 105 208 106 1170 107 1170 116 663 118 663 123 676 126 676 127 1170 137 494 143 663
0 309 2 208 8 105 26 208 31 261 39 348 47 299 53 420 54 208 65 507 66 212 87 1131 96 1131 106 1131 107 1131 116 715 118 715 123 832 126 832 127 1131 137 299 143 715 145 208
0 310 2 146 9 32 13 73 26 219 31 243 39 324 47 469 53 96 54 146 65 542 87 1053 96 1053 106 1053 107 1053 116 638 118 638 123 584 126 584 127 1053 137 688 143 638 144 96
0 312 2 169 8 65 15 80 20 229 26 20 44 169 47 507 49 676 53 65 65 507 83 687 96 507 105 916 106 507 112 80 116 767 117 767 118 767 123 507 127 507 131 195 137 507 143 767 145 260
0 313 2 147 5 232 9 32 15 36 17 232 21 232 27 12 44 147 47 696 49 588 53 96 65 696 83 792 106 928 116 792 117 792 118 792 123 441 127 696 137 696 143 792 145 96
0 320 2 144 9 28 15 72 21 327 27 216 30 244 36 244 39 244 44 144 47 732 53 84 65 732 66 84 87 765 96 1308 105 216 106 1308 118 976 123 432 126 576 127 1308 137 732 143 732
0 325 2 375 4 348 9 200 15 225 17 261 21 261 27 75 39 150 44 375 48 1392 49 108 59 348 83 225 106 1044 112 225 116 600 118 600 123 1125 131 600 143 600 145 600
0 325 3 208 8 169 14 48 27 192 38 313 47 507 53 169 65 507 66 676 87 939 96 1131 105 192 106 1131 107 1131 112 1252 116 507 118 507 123 624 126 624 127 1131 131 507 137 507 143 507
0 332 3 243 9 160 18 372 33 279 38 372 47 759 65 759 66 480 72 279 96 1488 110 729 112 1209 116 759 118 759 123 729 126 729 127 1488 131 480 137 759 142 837 143 759
0 336 3 152 9 68 15 57 21 353 27 171 30 239 37 239 39 239 41 239 47 956 65 956 66 204 69 239 87 1059 96 1412 106 1412 123 456 126 456 127 1412 131 204 137 956 143 956
0 337 2 219 9 80 14 60 20 264 44 219 47 552 49 816 65 552 83 792 96 612 105 1056 106 612 116 792 117 792 118 792 123 657 126 60 127 612 131 240 137 552 143 792 145 240
0 337 3 256 8 229 26 192 32 373 47 351 53 916 65 351 66 724 96 1119 106 1119 112 1492 116 543 117 543 118 543 123 768 126 768 127 1119 137 351 142 1119 143 543 145 192
0 337 3 256 8 229 26 192 38 373 47 351 53 229 65 351 66 724 87 1119 96 1119 106 1119 107 1119 112 1492 116 543 118 543 123 768 126 768 127 1119 131 687 137 351 143 543 145 192
0 339 2 164 8 51 26 164 30 232 33 435 39 377 47 649 53 51 54 164 65 813 96 1305 106 1305 116 1017 118 1017 123 656 126 656 127 1305 131 153 137 649 142 1305 143 1017 144 40 145 164
0 348 2 169 8 53 12 52 26 208 31 261 39 348 47 455 53 53 54 169 65 676 66 212 87 1131 96 1131 106 1131 107 1131 116 676 118 676 123 676 126 676 127 1131 131 159 137 663 143 676
0 351 2 261 5 848 8 144 12 72 14 216 17 636 18 848 21 636 39 144 44 261 49 1044 53 144 83 432 116 576 118 576 123 783 131 432 137 216 143 576 145 576
0 391 3 217 8 159 27 217 33 297 38 396 47 754 53 636 65 754 66 636 81 217 96 1405 106 1405 107 514 112 1287 113 297 116 754 118 754 123 651 126 651 127 1405 137 754 142 891 143 754
0 393 2 131 4 192 13 268 14 108 17 144 21 144 26 372 31 372 44 131 47 244 50 768 106 576 123 393 126 524 137 1048
0 393 2 131 13 268 14 108 17 144 18 192 21 144 26 372 31 372 44 131 47 244 96 768 123 393 126 524 127 768 137 1048
0 396 3 168 8 92 26 126 33 373 39 373 47 988 53 92 65 988 66 242 72 373 96 1492 106 1492 112 746 116 1114 118 1114 123 504 126 504 127 1492 131 276 137 988 142 1119 143 1114 145 126
0 396 3 168 8 92 26 126 33 373 39 373 47 988 53 368 65 988 66 242 96 1492 106 1492 107 373 112 746 113 373 116 1114 118 1114 123 504 126 504 127 1492 137 988 142 1119 143 1114 145 126
0 403 2 465 9 248 14 20 21 465 27 15 30 263 39 263 46 1860 53 744 54 465 65 400 66 744 87 1315 96 1860 102 65 105 80 106 1860 116 400 118 400 127 1860 143 400
0 404 3 231 5 351 9 130 15 120 17 351 21 351 26 30 47 1053 49 693 53 390 65 1053 83 1323 106 1404 112 120 116 1443 117 1443 118 1443 123 693 127 1053 137 1053 143 1443 145 390
0 405 2 135 13 360 14 192 17 436 21 436 26 312 38 857 44 135 49 540 83 2180 112 1248 123 405 137 1080
0 416 3 780 4 1296 7 1728 9 676 15 624 17 1404 21 1404 26 156 39 507 49 2340 83 897 106 5616 112 624 116 2028 118 2028 123 2340 131 2028 143 2028 145 2028
0 428 3 276 9 169 15 156 16 324 21 432 26 39 47 1053 49 828 65 1053 83 1404 96 1053 106 1053 112 156 116 1560 117 1560 118 1560 123 828 127 1053 131 507 137 1053 143 1560 145 507
0 459 2 153 4 121 12 408 14 508 17 720 21 720 27 400 38 1200 44 153 49 128 59 121 83 3600 106 363 112 1200 123 459 126 484 127 484 137 1224
0 468 3 117 12 507 15 480 20 1340 26 588 30 784 39 784 87 3920 96 351 105 1440 106 351 123 351 126 351 127 351 137 1521
0 478 3 217 8 130 15 160 17 377 19 377 21 377 26 40 44 651 47 1131 49 651 53 520 65 1131 83 1491 96 1131 112 160 116 1651 117 1651 118 1651 127 1131 137 1131 143 1651 145 520
0 484 3 552 9 431 15 207 27 621 32 789 47 711 65 711 96 2367 106 2367 112 3156 116 2004 117 2004 118 2004 123 1656 126 1656 127 2367 131 1293 137 711 142 2367 143 2004 144 1293
0 485 2 231 7 356 9 52 15 48 17 356 21 356 26 12 44 231 47 1068 49 924 53 156 65 1068 83 1176 96 1068 106 1424 112 48 116 1224 117 1224 118 1224 123 693 127 1068 137 1068 143 1224 145 156
0 487 2 225 9 47 15 63 16 252 21 336 27 48 44 225 47 1095 49 819 65 1095 83 1092 96 1176 106 1176 112 144 116 1236 117 1236 118 1236 123 675 126 81 127 1176 131 141 137 1095 143 1236 145 141
0 489 2 327 8 164 14 252 17 336 18 448 21 336 27 352 31 264 39 285 44 327 47 484 53 164 65 484 96 1792 116 1140 118 1140 123 981 126 1308 127 1792 131 492 137 484 143 1140 145 656
0 494 2 390 9 169 13 195 26 585 33 657 38 876 54 390 65 195 96 1560 106 1560 112 2847 116 702 118 702 123 1560 126 1560 127 1560 131 507 137 585 142 1560 143 702 144 507
0 508 3 208 8 108 27 208 31 264 33 429 39 495 47 1300 53 108 65 1300 66 432 81 208 96 1924 106 1924 107 637 113 429 116 1300 118 1300 123 624 126 624 127 1924 131 324 137 1300 142 1287 143 1300
0 528 3 304 9 172 21 571 26 228 30 400 39 400 47 1372 65 1372 66 288 87 1713 96 2284 106 2284 116 1600 118 1600 123 912 126 912 127 2284 131 516 137 1372 143 1600 145 228
0 537 2 410 8 231 15 205 27 615 33 639 38 852 47 277 50 1917 53 231 54 410 65 687 96 1917 106 1917 112 2769 116 1611 118 1611 123 1640 126 1640 131 693 137 277 142 1917 143 1611 144 924
0 548 3 888 9 751 26 666 33 981 38 1308 47 279 65 279 96 2943 106 2943 112 4251 116 2532 118 2532 123 2664 126 2664 127 2943 131 2253 137 279 142 2943 143 2532 144 1587 145 666
0 556 3 184 8 60 27 184 30 264 33 495 39 429 47 1612 53 60 65 1612 66 240 81 184 96 2164 106 2164 107 679 113 495 116 1612 118 1612 123 552 126 552 127 2164 131 180 137 1612 142 1485 143 1612
0 556 3 208 4 400 8 92 14 92 17 300 21 300 39 469 44 624 47 1508 49 532 53 368 59 400 65 1508 83 1407 106 1200 116 1876 118 1876 126 92 127 1600 137 1508 143 1876 145 368
0 585 2 507 4 1056 7 1408 8 312 15 468 17 1144 21 1144 27 156 39 312 44 507 49 2028 53 312 83 936 106 4576 116 1248 118 1248 123 1521 131 936 143 1248 145 1248
0 585 2 507 4 1302 7 1944 8 312 14 156 27 624 30 1040 33 1950 39 1690 53 312 54 507 65 507 71 156 106 5850 116 1755 118 1755 123 2028 126 2028 127 2028 131 936 141 624 142 5850 143 1755 144 1248
0 611 2 705 9 376 14 390 20 1560 27 810 30 936 39 936 53 1128 54 705 65 705 66 378 87 4680 96 2820 105 1560 106 2820 116 1455 118 1455 123 2820 126 2820 127 2820 143 1455 145 750
0 624 2 232 8 24 13 68 21 567 26 300 30 400 39 400 47 1340 53 96 54 232 65 1504 87 1701 96 2268 106 2268 116 1600 118 1600 123 928 126 928 127 2268 137 1544 143 1600 145 96
0 624 3 156 13 676 14 712 20 1737 27 820 30 820 39 820 87 4100 96 468 105 2848 106 468 123 468 126 468 127 468 137 2028
0 628 3 501 9 344 15 387 20 666 27 129 44 1503 47 1353 49 1503 65 1353 83 1998 96 1353 105 2664 106 1353 112 387 116 2385 117 2385 118 2385 127 1353 131 1032 137 1353 143 2385 145 1032
0 628 3 552 9 395 15 207 27 621 38 762 47 1251 65 1251 66 1185 87 2286 96 2907 105 621 106 2907 107 2907 112 3048 116 1251 118 1251 123 1656 126 1656 127 2907 131 1185 137 1251 143 1251
0 638 2 398 9 139 15 199 27 597 31 552 33 897 39 1035 47 1099 54 398 65 1497 96 2691 106 2691 116 1914 118 1914 123 1592 126 1592 127 2691 131 417 137 1099 142 2691 143 1914 144 417
0 654 2 410 8 192 15 205 27 615 33 603 38 804 47 784 53 768 54 410 62 615 65 1194 66 768 96 2424 106 2424 112 2613 116 1194 118 1194 123 1640 126 1640 127 2424 137 784 142 1809 143 1194
0 689 2 795 9 424 15 780 20 2340 27 1320 30 1404 39 1404 44 795 53 1272 66 252 87 7020 96 3180 105 2340 106 3180 116 1020 118 1020 123 2385 126 3180 127 3180 143 1020 145 1020
0 690 2 434 8 204 15 217 27 651 33 639 38 852 47 820 53 816 54 434 61 639 65 1254 96 2556 106 2556 112 2769 116 2070 118 2070 123 1736 126 1736 127 2556 137 820 142 2556 143 2070 144 816
0 692 3 897 9 724 14 207 27 828 38 1164 47 801 65 801 96 3492 106 3492 112 4656 114 3492 116 2973 118 2973 123 2691 126 2691 127 3492 131 2172 137 801 142 3492 143 2973 144 2172
0 705 2 611 8 376 14 380 20 1520 27 688 30 912 39 912 53 1504 54 611 65 611 66 672 87 4560 96 2444 105 1520 106 2444 116 1443 118 1443 123 2444 126 2444 127 2444 143 1443 145 832
0 708 3 501 9 324 14 159 26 336 30 448 33 840 39 728 47 1653 61 636 65 1653 96 3156 106 3156 116 2625 118 2625 123 1503 126 1503 127 3156 131 972 137 1653 142 3156 143 2625 145 972
0 720 2 624 5 2715 8 384 15 312 18 2715 27 936 30 1448 33 2715 39 2353 53 384 54 624 63 8145 65 624 116 2160 118 2160 123 2496 126 2496 127 2496 131 1152 143 2160 144 1536
0 720 2 624 5 2715 8 384 15 312 27 936 30 1448 33 2715 39 2353 53 1536 54 624 65 624 72 2715 106 10860 116 2160 118 2160 123 2496 126 2496 127 2496 142 8145 143 2160 144 1536
0 729 2 555 8 312 13 96 14 384 17 1252 19 1252 21 1252 44 555 47 96 49 2220 53 1248 83 1248 96 96 116 1248 117 1248 118 1248 123 1665 127 96 137 384 143 1248 145 1248
0 736 3 528 9 344 12 129 14 387 20 783 44 1584 47 1188 49 1584 65 1317 83 2349 96 1188 105 3132 106 1188 116 2349 117 2349 118 2349 127 1188 131 1032 137 1704 143 2349 145 1032
0 746 2 410 5 1035 9 121 15 205 27 615 30 736 33 1380 39 1196 47 1465 53 363 54 410 65 1875 106 4140 116 2238 118 2238 123 1640 126 1640 127 3105 137 1465 142 4140 143 2238 144 363
0 752 3 276 9 88 15 189 21 774 27 339 30 351 37 624 39 351 40 468 47 2268 65 2268 66 36 69 624 87 1755 96 3096 105 567 106 3096 123 828 126 828 127 3096 131 264 137 2268 143 2496 145 228
0 757 3 208 8 25 12 793 14 963 17 1284 21 1284 27 680 38 2140 53 100 83 6420 96 624 106 624 112 2140 116 100 118 100 123 624 126 624 127 624 137 2379 143 100 144 100
0 765 2 663 8 408 15 331 20 1420 26 639 30 852 39 852 53 408 54 663 65 663 87 4260 96 2652 105 1420 106 2652 116 2295 118 2295 123 2652 125 427 126 2225 127 2652 131 1224 143 2295 145 1632
0 766 2 398 9 107 15 199 27 597 31 528 33 858 39 990 47 1579 54 398 61 597 65 1977 96 3171 106 3171 116 2298 118 2298 123 1592 126 1592 127 3171 131 321 137 1579 142 3171 143 2298 144 321
0 768 2 256 12 768 15 1568 19 3471 27 1632 30 1632 33 3060 39 2652 54 256 62 4704 96 1024 123 1024 126 1024 127 1024 137 2048 142 9180
0 768 3 768 5 2655 8 768 15 288 27 864 30 1888 33 3540 39 3068 53 768 63 10620 66 3072 106 10620 123 2304 126 2304 127 2304 131 2304
0 768 3 768 5 2871 8 768 15 288 27 864 30 1888 33 3540 39 3068 53 768 61 864 63 11484 66 3072 106 11484 123 2304 126 2304 127 2304 131 2304
0 768 3 768 5 2871 8 768 15 288 27 864 30 1888 33 3540 39 3068 53 768 62 864 66 3072 106 11484 123 2304 126 2304 127 2304 131 2304 142 10620
0 795 2 689 8 424 15 760 20 2280 27 1172 30 1368 39 1368 44 689 53 1696 66 588 87 6840 96 2756 105 2280 106 2756 116 1108 118 1108 123 2067 126 2756 127 2756 143 1108 145 1108
0 800 3 924 9 724 26 693 32 1308 39 981 47 1152 65 1152 96 3924 106 3924 112 4251 116 3324 118 3324 123 2772 126 2772 127 3924 131 2172 137 1152 142 3924 143 3324 144 1479 145 693
0 804 3 408 8 276 21 735 26 306 30 674 36 674 39 674 47 1716 53 276 65 1716 66 798 87 2205 96 2940 106 2940 118 2696 123 1224 126 1224 127 2940 131 828 137 1716 143 2022 145 306
0 813 2 675 8 404 26 712 33 900 38 1200 53 1616 54 675 65 675 96 2700 102 148 106 2700 112 3900 116 2291 118 2291 123 2700 126 2700 127 2700 137 148 142 2700 143 2291 144 1052 145 564
0 832 2 960 5 3105 9 512 15 480 27 1440 30 1952 33 3660 39 3172 53 1536 54 960 61 1440 65 960 106 12420 116 2496 118 2496 123 3840 126 3840 127 3840 142 12420 143 2496 144 1536
0 832 3 1560 4 2844 7 3792 9 1352 15 1521 17 3081 21 3081 27 507 39 1014 49 4680 83 3042 106 12324 116 4056 118 4056 123 4680 131 4056 143 4056 145 4056
0 836 3 897 9 688 14 207 27 828 32 1137 47 1341 62 621 65 1341 96 4032 106 4032 112 4548 116 3405 117 3405 118 3405 123 2691 126 2691 127 4032 131 2064 137 1341 142 3411 143 3405 144 2064
0 843 2 369 8 88 15 132 16 468 21 624 27 44 44 369 47 1808 49 1476 53 88 65 1808 83 2028 96 1808 106 1808 112 132 116 2160 117 2160 118 2160 123 1107 127 1808 131 264 137 1808 143 2160 145 352
0 843 2 416 8 135 15 208 27 624 31 603 39 804 47 1573 53 135 54 416 65 1989 66 540 87 2613 96 3237 105 624 106 3237 107 3237 116 1989 118 1989 123 1664 126 1664 127 3237 131 405 137 1573 143 1989
0 848 3 1590 9 1378 15 1485 20 4455 27 2085 30 2673 39 2673 53 4134 66 1764 87 13365 96 4770 105 4455 106 4770 116 2370 118 2370 123 4770 126 4770 127 4770 143 2370 145 2370
0 863 2 501 9 160 15 180 20 636 27 60 44 501 47 1608 49 2004 65 1608 83 1908 96 1608 105 2544 106 1608 112 180 116 2088 117 2088 118 2088 123 1503 127 1608 131 480 137 1608 143 2088 145 480
0 863 3 512 8 395 15 192 27 576 38 827 47 1521 53 395 65 1521 66 1580 87 2481 96 3057 105 576 106 3057 107 3057 112 3308 116 1521 118 1521 123 1536 126 1536 127 3057 131 1185 137 1521 143 1521
0 884 3 780 9 559 15 516 20 972 26 129 44 2340 47 1755 49 2340 65 1755 83 2916 96 1755 105 3888 106 1755 112 516 116 3432 117 3432 118 3432 127 1755 131 1677 137 1755 143 3432 145 1677
0 884 3 897 9 676 14 207 27 828 38 1128 47 1521 65 1521 66 2028 87 3384 96 4212 105 828 106 4212 107 4212 112 4512 116 1521 118 1521 123 2691 126 2691 127 4212 131 2028 137 1521 143 1521
0 895 2 837 9 404 26 996 33 1116 38 1488 53 1212 54 837 65 837 96 3348 102 636 106 3348 112 4836 116 2049 118 2049 123 3348 126 3348 127 3348 137 636 142 3348 143 2049 144 852 145 360
0 900 3 584 9 359 15 219 27 657 31 762 39 1016 47 2207 65 2207 66 1077 87 3302 96 3959 105 657 106 3959 107 3959 116 2207 118 2207 123 1752 126 1752 127 3959 131 1077 137 2207 143 2207
0 915 2 572 8 267 26 572 31 696 33 1131 39 1305 47 1105 53 267 54 572 65 1677 96 3393 106 3393 116 2745 118 2745 123 2288 126 2288 127 3393 131 801 137 1105 142 3393 143 2745 144 496 145 572
0 922 2 398 9 68 13 199 26 597 31 648 33 1053 39 1215 47 1567 53 204 54 398 65 1766 96 3159 106 3159 116 1970 118 1970 123 1592 126 1592 127 3159 137 2164 142 3159 143 1970 144 204
0 944 3 888 9 652 15 333 27 999 33 1143 38 1524 47 1764 53 1956 61 999 65 1764 96 4428 106 4428 112 4953 116 3720 118 3720 123 2664 126 2664 127 4428 137 1764 142 4428 143 3720 144 1956
0 972 2 408 8 84 15 204 21 951 27 612 30 724 36 724 39 724 44 408 47 2172 53 336 65 2172 66 336 87 2241 96 3804 105 612 106 3804 118 2896 123 1224 126 1632 127 3804 137 2172 143 2172
0 991 2 693 9 272 27 924 33 828 38 1104 47 1464 54 693 65 2157 81 924 96 4236 106 4236 107 1752 112 3588 113 828 116 2973 118 2973 123 2772 126 2772 127 4236 131 816 137 1464 142 2484 143 2973 144 816
0 991 2 981 9 488 12 132 26 1080 32 1308 53 1464 54 981 65 1113 96 3924 106 3924 112 5232 116 2577 117 2577 118 2577 123 3924 126 3924 127 3924 137 528 142 3924 143 2577 144 912 145 552
0 991 2 981 9 488 12 132 26 1080 38 1308 54 981 65 1113 66 912 87 3924 96 3924 106 3924 107 3924 112 5232 116 1665 118 1665 123 3924 126 3924 127 3924 131 1464 137 528 143 1665 145 552
0 1024 3 368 9 112 15 138 18 1052 27 414 33 789 39 789 47 3104 50 4208 65 3104 66 336 72 789 96 4208 112 1578 116 3104 118 3104 123 1104 126 1104 131 336 137 3104 142 2367 143 3104
0 1024 3 1920 7 5859 9 1664 15 2592 27 2784 30 2784 33 5220 39 4524 96 5760 106 15660 116 4992 118 4992 123 5760 126 5760 127 5760 131 4992 141 7776 142 15660 143 4992 145 4992
0 1027 2 897 9 416 14 276 27 1104 38 1140 47 936 53 1248 54 897 65 1833 66 1248 87 3420 96 4524 105 1104 106 4524 107 4524 112 4560 116 1833 118 1833 123 3588 126 3588 127 4524 137 936 143 1833
0 1027 3 676 8 559 15 688 20 1023 26 172 44 2028 47 1521 49 2028 53 559 65 1521 83 3069 96 1521 105 4092 106 1521 112 688 116 3757 117 3757 118 3757 127 1521 131 1677 137 1521 143 3757 145 2236
0 1031 2 477 9 100 27 636 31 552 33 897 39 1035 47 2316 53 300 54 477 65 2793 81 636 96 4224 106 4224 107 1533 113 897 116 3093 118 3093 123 1908 126 1908 127 4224 137 2316 142 2691 143 3093 144 300
0 1056 3 584 9 320 13 219 26 657 31 897 39 1196 47 2135 65 1916 87 3887 96 3887 106 3887 107 3887 116 2876 118 2876 123 1752 126 1752 127 3887 131 960 137 2792 143 2876 144 960
0 1072 3 576 9 308 15 216 21 1149 27 648 30 956 36 956 39 956 47 2868 53 924 65 2868 66 924 87 3447 96 4596 106 4596 118 3824 123 1728 126 1728 127 4596 137 2868 143 2868
0 1103 3 572 8 395 31 824 33 1339 39 1545 47 2301 53 1580 65 2301 66 1580 96 4017 106 4017 110 1716 116 2301 118 2301 123 1716 126 1716 127 4017 137 2301 142 4017 143 2301
0 1104 2 468 8 100 27 624 31 568 33 923 39 1065 47 2444 53 400 54 468 65 2912 81 624 96 4316 106 4316 107 1547 113 923 116 3312 118 3312 123 1872 126 1872 127 4316 137 2444 142 2769 143 3312 144 400
0 1132 3 660 9 377 26 495 30 872 33 1635 39 1417 47 2925 65 2925 96 4905 106 4905 116 4056 118 4056 123 1980 126 1980 127 4905 131 1131 137 2925 142 4905 143 4056 144 636 145 495
0 1148 3 440 8 204 15 165 21 1097 27 495 30 767 37 767 39 767 41 767 47 3068 53 204 65 3068 66 816 69 767 87 2796 96 4388 105 495 106 4388 123 1320 126 1320 127 4388 131 612 137 3068 143 3068
0 1215 2 1053 8 648 14 855 19 2565 27 1119 30 1216 33 2280 39 1976 53 2592 54 1053 61 855 62 2565 65 1053 96 4212 116 3645 118 3645 123 4212 126 4212 127 4212 142 7695 143 3645 144 291 145 2301
0 1236 2 555 8 143 15 176 16 687 21 916 26 44 44 555 47 2581 49 2220 53 143 65 2581 83 2977 96 2581 106 2581 112 176 116 3153 117 3153 118 3153 123 1665 127 2581 131 429 137 2581 143 3153 145 572
0 1284 3 949 9 628 14 219 27 876 31 1128 39 1504 47 2917 65 2917 66 1884 87 4888 96 5764 105 876 106 5764 107 5764 116 2917 118 2917 123 2847 126 2847 127 5764 131 1884 137 2917 143 2917
0 1291 3 676 8 471 14 156 27 624 31 939 39 1252 47 2665 53 471 65 2665 66 1884 87 4069 96 4693 105 624 106 4693 107 4693 116 2665 118 2665 123 2028 126 2028 127 4693 131 1413 137 2665 143 2665
0 1375 3 832 8 651 26 624 31 1119 39 1492 47 2353 53 651 65 2353 66 1980 87 4849 96 4849 106 4849 107 4849 116 2977 118 2977 123 2496 126 2496 127 4849 131 1953 137 2353 143 2977 145 624
0 1377 2 459 4 13 13 1224 14 1228 17 2232 21 2232 27 1240 38 3720 44 459 49 1784 59 13 83 11160 106 39 112 3720 123 1377 126 52 127 52 137 3672
0 1377 2 459 13 1224 14 1228 17 2232 18 13 21 2232 27 1240 38 3720 44 459 49 1784 83 11160 96 52 112 3720 123 1377 126 52 127 52 137 3672
0 1377 2 687 8 228 14 60 26 672 30 896 33 1680 39 1456 47 2532 53 228 54 687 61 240 65 3219 96 5280 106 5280 116 4131 118 4131 123 2748 126 2748 127 5280 131 684 137 2532 142 5280 143 4131 145 912
0 1392 2 960 8 496 12 308 14 540 17 720 18 960 21 720 26 1056 31 1056 39 573 44 960 53 1984 65 308 96 3840 116 2292 118 2292 123 2880 126 3840 127 3840 137 1232 143 2292 145 1984
0 1396 3 585 4 1455 9 236 14 135 27 540 30 776 33 1455 39 1261 47 4065 50 1455 65 4065 106 4365 116 4773 118 4773 123 1755 126 1755 127 4365 131 708 137 4065 142 4365 143 4773 144 708
0 1396 3 585 9 236 14 135 27 540 30 776 33 1455 39 1261 47 4065 53 708 65 4065 72 1455 96 5820 106 5820 116 4773 118 4773 123 1755 126 1755 127 5820 137 4065 142 4365 143 4773 144 708
0 1420 3 1776 9 1421 15 666 27 1998 33 2367 38 3156 47 1773 53 4263 65 1773 96 7101 106 7101 112 10257 116 6036 118 6036 123 5328 126 5328 127 7101 137 1773 142 7101 143 6036 144 4263
0 1424 3 932 8 768 14 924 17 1232 21 1232 27 624 31 468 39 1301 47 2132 53 768 65 2132 83 2031 96 4928 106 4928 116 5204 118 5204 123 2796 126 2796 127 4928 131 2304 137 2132 143 5204 145 3072
0 1439 2 949 9 352 14 292 27 1168 31 1140 39 1520 47 2312 54 949 65 3261 66 1056 87 4940 96 6108 105 1168 106 6108 107 6108 116 3261 118 3261 123 3796 126 3796 127 6108 131 1056 137 2312 143 3261
0 1439 3 740 8 507 15 624 16 1023 21 1364 26 156 47 3029 49 2220 53 507 65 3029 83 4433 96 3029 106 3029 112 624 116 5057 117 5057 118 5057 123 2220 127 3029 131 1521 137 3029 143 5057 145 2028
0 1485 2 651 8 156 15 192 17 1060 19 1060 21 1060 26 48 44 651 47 3180 49 2604 53 624 65 3180 83 3612 96 3180 112 192 116 3804 117 3804 118 3804 123 1953 127 3180 137 3180 143 3804 145 624
0 1485 2 663 8 168 14 204 21 1443 27 816 30 1040 39 1040 41 1040 44 663 47 3120 53 672 65 3120 66 672 87 3513 96 5772 105 816 106 5772 116 3120 123 1989 126 2652 127 5772 137 3120 143 3120
0 1552 3 388 12 768 14 588 17 784 21 784 26 720 31 720 39 685 47 1972 65 2740 96 3136 106 3136 116 2740 118 2740 123 1164 126 1164 127 3136 137 5044 143 2740
0 1573 2 1815 9 968 14 1620 19 4860 27 2304 30 2304 33 4320 39 3744 53 2904 54 1815 61 1620 62 4860 65 543 96 7260 102 1272 116 3447 118 3447 123 7260 126 7260 127 7260 142 14580 143 3447 145 2904
0 1616 3 936 9 532 14 216 21 1749 27 864 30 1396 36 1396 39 1396 47 4188 65 4188 66 1596 87 4383 96 6996 105 864 106 6996 118 5584 123 2808 126 2808 127 6996 131 1596 137 4188 143 4188
0 1648 2 864 9 236 12 48 21 1659 26 900 30 1200 39 1200 47 3180 53 708 54 864 65 4092 87 4977 96 6636 106 6636 116 4800 118 4800 123 3456 126 3456 127 6636 137 3372 143 4800 145 708
0 1703 2 1677 4 3216 7 4288 9 832 12 312 14 936 17 3484 21 3484 39 624 44 1677 49 6708 53 2496 83 1872 106 13936 116 2496 118 2496 123 5031 137 936 143 2496 145 2496
0 1708 3 598 6 1789 8 228 14 138 27 552 30 856 33 1605 39 1391 47 4810 53 228 65 4810 66 912 71 138 96 6604 106 4815 116 4810 118 4810 123 1794 126 1794 127 6604 131 684 137 4810 141 552 142 4815 143 4810
0 1755 2 1521 5 4240 8 936 15 1152 17 3180 18 4240 21 3180 26 288 39 936 44 1521 49 6084 53 936 83 2808 116 3744 118 3744 123 4563 131 2808 143 3744 145 3744
0 1912 3 3585 9 3107 14 1455 20 5820 26 2325 30 3492 39 3492 53 9321 66 1176 87 17460 96 10755 105 5820 106 10755 116 8145 118 8145 123 10755 126 10755 127 10755 143 8145 145 8145
0 1921 2 819 9 134 12 54 15 252 16 1008 21 1344 27 138 44 819 47 4326 49 3276 65 4380 83 4368 96 4326 106 4326 112 414 116 4782 117 4782 118 4782 123 2457 127 4326 131 402 137 4542 143 4782 145 402
0 1996 3 715 8 288 12 165 21 1759 26 660 30 1264 39 1264 47 4891 53 1152 65 5056 66 1152 87 5277 96 7036 106 7036 116 5056 118 5056 123 2145 126 2145 127 7036 137 5551 143 5056
0 2032 3 876 4 1536 9 368 14 276 17 1152 21 1152 39 1743 47 5868 49 2352 59 1536 65 5868 83 5229 106 4608 116 6972 118 6972 123 2628 126 276 127 6144 131 1104 137 5868 143 6972 145 1104
0 2048 2 1344 4 1344 9 496 12 828 14 756 17 1008 21 1008 26 1776 31 1776 39 579 44 1344 50 5376 65 828 106 4032 116 2316 118 2316 123 4032 126 5376 131 1488 137 3312 143 2316 145 1488
0 2151 2 717 4 169 12 1912 14 1612 17 2880 21 2880 26 1200 38 4800 44 717 49 2192 59 169 83 14400 106 507 112 4800 123 2151 126 676 127 676 137 5736
0 2151 2 717 12 1912 14 1612 17 2880 18 169 21 2880 26 1200 38 4800 44 717 49 2192 83 14400 96 676 112 4800 123 2151 126 676 127 676 137 5736
0 2160 3 540 13 2340 14 1248 17 2204 21 2204 26 2028 38 4783 49 1620 83 11020 112 8112 123 1620 137 7020
0 2181 2 1144 8 417 15 572 27 1716 31 1704 33 2769 39 3195 47 3731 53 417 54 1144 65 4875 96 8307 106 8307 116 6543 118 6543 123 4576 126 4576 127 8307 131 1251 137 3731 142 8307 143 6543 144 1668
0 2187 2 1665 5 5008 8 936 13 288 14 1152 17 3756 18 5008 21 3756 39 936 44 1665 47 288 49 6660 53 936 83 2808 116 3744 118 3744 123 4995 127 288 131 2808 137 1152 143 3744 145 3744
0 2188 3 547 4 1644 6 1644 12 157 15 306 17 822 21 822 27 290 39 1660 47 6483 49 1548 59 1644 65 6640 83 4110 106 3288 112 870 116 6640 118 6640 123 1641 126 93 127 6576 137 7111 143 6640
0 2197 2 819 9 65 12 192 15 252 16 1008 21 1344 26 207 44 819 47 4809 49 3276 65 5001 83 4368 96 4809 106 4809 112 828 116 5196 117 5196 118 5196 123 2457 127 4809 131 195 137 5577 143 5196 145 195
0 2197 2 2535 4 5625 7 8280 9 1352 14 780 27 3120 30 4472 33 8385 39 7267 54 2535 65 2535 106 25155 116 6591 118 6591 123 10140 126 10140 127 10140 131 4056 141 2340 142 25155 143 6591 144 4056
0 2197 2 2535 5 5696 6 4272 9 1352 15 1248 17 4628 21 4628 26 312 39 1014 44 2535 49 10140 83 1794 106 18512 112 1248 116 4056 118 4056 123 7605 131 4056 143 4056 145 4056
0 2259 2 753 13 2008 14 948 20 4960 26 2232 30 2976 39 2976 54 753 87 14880 96 3012 105 4960 106 3012 123 3012 125 1168 126 1844 127 3012 137 6024
0 2276 3 600 4 1728 6 1728 9 31 13 141 15 264 17 864 21 864 27 276 39 1716 47 6912 49 1800 59 1728 65 6771 83 4320 106 3456 112 828 116 6864 118 6864 123 1800 127 6912 131 93 137 7335 143 6864 145 93
0 2349 2 783 4 1792 14 12 17 1008 18 1344 21 1008 27 48 30 48 39 1566 44 783 47 6264 49 2976 59 1044 65 6264 83 4554 116 6264 118 6264 123 2349 126 156 127 6420 137 6264 143 6264
0 2469 2 1144 8 321 15 572 27 1716 31 1608 33 2613 39 3015 47 4979 53 321 54 1144 61 1716 65 6123 96 9555 106 9555 116 7407 118 7407 123 4576 126 4576 127 9555 131 963 137 4979 142 9555 143 7407 144 1284
0 2496 2 832 4 5709 7 12708 12 2496 15 5096 27 5304 30 5304 33 9945 39 8619 54 832 63 29835 106 29835 123 3328 126 3328 127 3328 137 6656 141 15288
0 2648 3 1640 8 1304 15 615 27 1845 33 2481 38 3308 47 4368 53 1304 61 1845 65 4368 66 5216 96 9288 106 9288 112 10751 116 4368 118 4368 123 4920 126 4920 127 9288 131 3912 137 4368 142 9288 143 4368
0 2665 2 2691 4 4848 7 6464 9 1352 13 312 14 1248 17 5252 21 5252 39 1014 44 2691 47 312 49 10764 53 4056 83 3042 106 21008 116 4056 118 4056 123 8073 127 312 137 1248 143 4056 145 4056
0 2684 3 684 9 13 13 2899 15 1796 20 7440 26 3348 30 4464 39 4464 87 22320 96 2052 105 7440 106 2052 116 39 118 39 123 2052 125 2052 127 2052 131 39 137 8697 143 39 145 39
0 2764 3 2388 9 1697 26 1791 31 2616 33 4251 39 4905 47 5589 65 5589 96 12753 106 12753 116 10680 118 10680 123 7164 126 7164 127 12753 131 5091 137 5589 142 12753 143 10680 144 3300 145 1791
0 2781 2 927 4 1984 14 40 17 1116 18 1488 21 1116 27 160 39 1854 44 927 47 7416 49 3188 50 1984 65 7416 83 5562 116 7416 118 7416 123 2781 126 520 127 5952 137 7416 143 7416
0 2868 3 717 12 3107 14 2672 17 4176 21 4176 26 1740 38 6960 49 1840 83 20880 96 311 106 311 112 6960 123 2151 126 311 127 311 137 9321
0 2880 2 2496 5 9081 8 1536 15 1248 27 3744 30 5792 33 10860 39 9412 53 1536 54 2496 62 3744 65 2496 66 6144 106 36324 116 2496 118 2496 123 9984 126 9984 127 9984 131 4608 142 32580 143 2496
0 2880 2 2496 5 9081 8 1536 15 1248 27 3744 30 5792 33 10860 39 9412 53 6144 54 2496 61 3744 65 2496 106 36324 116 8640 118 8640 123 9984 126 9984 127 9984 142 36324 143 8640 144 6144
0 2880 2 2496 8 1536 15 1248 19 8145 27 3744 30 5792 33 10860 39 9412 53 6144 54 2496 63 8145 65 2496 96 9984 116 8640 118 8640 123 9984 126 9984 127 9984 142 24435 143 8640 144 6144
0 2924 3 3003 9 2272 14 693 27 2772 32 4656 39 3492 47 4959 63 13968 65 4959 96 13968 106 13968 112 15132 116 11775 118 11775 123 9009 126 9009 127 13968 131 6816 137 4959 143 11775 144 6816
0 2924 3 3003 9 2272 14 693 27 2772 32 4656 39 3492 47 4959 65 4959 96 13968 106 13968 112 15132 116 11775 118 11775 123 9009 126 9009 127 13968 131 6816 137 4959 142 13968 143 11775 144 6816
0 2943 2 993 4 2240 8 12 17 1260 18 1680 21 1260 26 48 30 64 39 1959 44 993 47 7788 49 3780 53 12 59 1260 65 7788 83 5685 116 7836 118 7836 123 2979 126 192 127 7980 131 36 137 7788 143 7836 145 48
0 2943 2 993 4 2240 8 12 17 1260 18 1680 21 1260 26 48 39 1959 44 993 47 7788 49 3780 53 12 59 1260 65 7788 83 5685 112 192 116 7836 118 7836 123 2979 126 192 127 7980 131 36 137 7788 143 7836 145 48
0 2952 2 984 4 2240 12 12 17 1260 18 1680 21 1260 26 48 39 1959 44 984 47 7824 49 3780 59 1260 65 7836 83 5685 112 192 116 7836 118 7836 123 2952 126 156 127 7980 137 7872 143 7836
0 3072 2 1024 7 11427 13 2304 15 4256 27 5856 30 5856 33 10980 39 9516 47 1280 54 1024 96 5376 106 32940 123 4096 126 4096 127 5376 137 8192 141 12768 142 32940
0 3207 2 2665 8 1596 14 820 27 3280 33 3744 38 4992 47 572 53 6384 54 2665 65 3237 96 11232 106 11232 112 16224 116 9621 118 9621 123 10660 126 10660 127 11232 137 572 142 11232 143 9621 144 6384
0 3229 2 2943 9 1400 12 636 26 3420 33 3924 38 5232 54 2943 65 3579 96 11772 106 11772 112 17004 116 7779 118 7779 123 11772 126 11772 127 11772 131 4200 137 2544 142 11772 143 7779 144 3324 145 876
0 3237 3 1482 8 897 15 762 26 1302 30 1736 33 3255 39 2821 47 7605 53 3588 61 2286 65 7605 96 12051 106 12051 116 11193 118 11193 123 4446 126 4446 127 12051 137 7605 142 12051 143 11193 145 3588
0 3280 3 1184 4 3371 6 3371 9 364 15 444 27 1332 30 1696 33 3180 39 2756 47 9932 50 3371 65 9932 106 6742 116 11024 118 11024 123 3552 126 3552 127 10113 131 1092 137 9932 142 6742 143 11024 144 1092
0 3280 3 1184 6 3371 9 364 15 444 27 1332 30 1696 33 3180 39 2756 47 9932 50 13484 61 573 65 9932 96 13484 106 10113 116 11024 118 11024 123 3552 126 3552 131 1092 137 9932 142 10113 143 11024 144 1092
0 3425 3 1664 8 1077 15 624 27 1872 31 2481 39 3308 47 7631 53 1077 65 7631 66 4308 87 10751 96 12623 105 1872 106 12623 107 12623 116 7631 118 7631 123 4992 126 4992 127 12623 131 3231 137 7631 143 7631
0 3601 2 2587 9 1040 14 796 27 3184 31 3168 33 5148 39 5940 47 5096 53 3120 54 2587 65 7683 96 15444 106 15444 116 10803 118 10803 123 10348 126 10348 127 15444 137 5096 142 15444 143 10803 144 3120
0 3621 2 1859 8 652 14 572 27 2288 31 2368 33 3848 39 4440 47 6396 53 652 54 1859 61 2288 65 8255 96 13832 106 13832 116 10863 118 10863 123 7436 126 7436 127 13832 131 1956 137 6396 142 13832 143 10863 144 2608
0 3687 2 1937 5 4680 8 708 14 596 27 2384 30 3328 33 6240 39 5408 47 6292 53 2832 54 1937 65 8229 106 18720 116 11061 118 11061 123 7748 126 7748 127 14040 137 6292 142 18720 143 11061 144 2832
0 3756 3 1632 8 924 15 612 21 3525 27 1836 30 3068 36 3068 39 3068 47 9204 53 3696 65 9204 66 3696 87 10575 96 14100 106 14100 118 12272 123 4896 126 4896 127 14100 137 9204 143 9204
0 3785 3 1859 8 1217 14 429 27 1716 31 2504 33 4069 39 4695 47 8346 53 1217 61 1716 65 8346 66 4868 96 13923 106 13923 116 8346 118 8346 123 5577 126 5577 127 13923 131 3651 137 8346 142 13923 143 8346
0 3831 2 2665 8 1388 14 820 27 3280 33 3552 38 4736 47 3276 53 5552 54 2665 61 3280 65 5941 96 13936 106 13936 112 15392 116 11493 118 11493 123 10660 126 10660 127 13936 137 3276 142 13936 143 11493 144 5552
0 3988 3 2665 8 2224 14 615 27 2460 33 3756 38 5008 47 5733 53 2224 61 2460 65 5733 66 8896 96 13728 106 13728 112 16276 116 5733 118 5733 123 7995 126 7995 127 13728 131 6672 137 5733 142 13728 143 5733
0 4061 3 2288 8 1697 26 1716 31 2984 33 4849 39 5595 47 7683 53 1697 65 7683 66 5072 96 14547 106 14547 116 9399 118 9399 123 6864 126 6864 127 14547 131 5091 137 7683 142 14547 143 9399 145 1716
0 4208 3 1052 13 3072 14 1428 17 1904 21 1904 26 3504 31 3504 39 347 47 4460 65 1388 96 7616 106 7616 116 1388 118 1388 123 3156 126 3156 127 7616 137 13676 143 1388
0 4208 3 1440 4 4305 9 388 15 540 27 1620 30 2008 33 3765 39 3263 47 12900 59 4305 62 1620 65 12900 66 1164 71 3765 106 12915 116 12900 118 12900 123 4320 126 4320 127 17220 131 1164 137 12900 142 11295 143 12900
0 4219 2 2665 5 5940 9 944 14 820 27 3280 30 4224 33 7920 39 6864 47 7160 50 17820 53 2832 54 2665 65 9825 106 23760 116 12657 118 12657 123 10660 126 10660 137 7160 142 23760 143 12657 144 2832
0 4263 2 2665 8 1244 12 820 26 3280 33 4176 38 5568 47 1868 53 1244 54 2665 65 5353 96 12528 106 12528 112 18096 116 10329 118 10329 123 10660 126 10660 127 12528 131 3732 137 5148 142 12528 143 10329 144 4976
0 4304 2 4224 4 4224 9 2092 12 804 14 2376 17 3168 21 3168 27 12 39 1569 44 4224 48 16896 59 4224 83 4707 106 12672 116 6276 118 6276 123 12672 131 6276 137 2412 143 6276 145 6276
0 4479 3 1968 8 1131 26 1476 30 2984 33 5595 39 4849 47 10881 53 1131 65 10881 66 3048 96 16785 106 16785 116 12357 118 12357 123 5904 126 5904 127 16785 131 3393 137 10881 142 16785 143 12357 145 1476
0 5052 3 1794 8 708 14 414 27 1656 30 2600 33 4875 39 4225 47 14118 53 708 65 14118 66 2832 72 4875 96 19500 106 19500 116 14118 118 14118 123 5382 126 5382 127 19500 131 2124 137 14118 142 14625 143 14118
0 5150 3 1334 4 3894 6 3894 8 62 13 320 15 613 17 1947 21 1947 27 631 39 3876 47 15576 49 4002 53 62 59 3894 65 15256 83 9735 106 7788 112 1893 116 15504 118 15504 123 4002 127 15576 131 186 137 16536 143 15504 145 248
0 5356 2 1924 4 5382 6 5382 9 104 14 592 27 2368 30 2472 33 4635 39 4017 47 13832 50 5382 54 1924 65 15756 106 10764 116 16068 118 16068 123 7696 126 7696 127 16146 131 312 137 13832 142 10764 143 16068 144 312
0 5356 2 1924 4 5382 9 104 14 592 27 2368 30 2472 33 4635 39 4017 47 13832 50 5382 53 312 54 1924 62 2241 65 15756 71 465 106 16146 116 16068 118 16068 123 7696 126 7696 127 16146 137 13832 142 13905 143 16068 144 312
0 5356 2 1924 4 5382 9 104 14 592 27 2368 30 2472 33 4635 39 4017 47 13832 50 5382 53 312 54 1924 65 15756 72 2241 106 16146 116 16068 118 16068 123 7696 126 7696 127 16146 137 13832 142 13905 143 16068 144 312
0 5356 2 1924 9 104 14 592 18 5382 27 2368 30 2472 33 4635 39 4017 47 13832 53 312 54 1924 61 465 62 1776 65 15756 96 21528 116 16068 118 16068 123 7696 126 7696 127 21528 137 13832 142 14370 143 16068 144 312
0 5820 3 2652 8 1596 14 612 21 5421 27 2448 30 4576 36 4576 39 4576 47 13728 53 6384 65 13728 66 6384 87 13815 96 21684 105 2448 106 21684 118 18304 123 7956 126 7956 127 21684 137 13728 143 13728
0 6932 3 4776 9 3043 15 1791 27 5373 31 6312 33 10257 39 11835 47 16443 65 16443 96 30771 106 30771 116 25572 118 25572 123 14328 126 14328 127 30771 131 9129 137 16443 142 30771 143 25572 144 9129
0 7800 2 2756 4 7761 6 7761 8 156 14 848 27 3392 30 3600 33 6750 39 5850 47 20020 50 7761 53 156 54 2756 65 22776 106 15522 116 23400 118 23400 123 11024 126 11024 127 23283 131 468 137 20020 142 15522 143 23400 144 624
0 7800 2 2756 4 7761 8 156 14 848 27 3392 30 3600 33 6750 39 5850 47 20020 50 7761 53 156 54 2756 61 3033 65 22776 106 23283 116 23400 118 23400 123 11024 126 11024 127 23283 131 468 137 20020 142 23283 143 23400 144 624
0 7800 2 2756 4 7761 8 156 14 848 27 3392 30 3600 33 6750 39 5850 47 20020 50 7761 53 624 54 2756 62 3033 65 22776 71 489 106 23283 116 23400 118 23400 123 11024 126 11024 127 23283 137 20020 142 20250 143 23400 144 624
0 7800 2 2756 8 156 14 848 18 7761 27 3392 30 3600 33 6750 39 5850 47 20020 53 624 54 2756 61 489 62 2544 65 22776 96 31044 116 23400 118 23400 123 11024 126 11024 127 31044 137 20020 142 20739 143 23400 144 624
0 7872 2 2860 8 236 12 880 21 6933 26 3520 30 5008 39 5008 47 16292 53 944 54 2860 65 20032 66 944 87 20799 96 27732 106 27732 116 20032 118 20032 123 11440 126 11440 127 27732 137 19812 143 20032
0 8084 3 4776 9 2755 15 1791 27 5373 31 6096 33 9906 39 11430 47 20763 61 5373 65 20763 96 35091 106 35091 116 29028 118 29028 123 14328 126 14328 127 35091 131 8265 137 20763 142 35091 143 29028 144 8265
0 8156 3 4920 5 11835 9 2881 15 1845 27 5535 30 8416 33 15780 39 13676 47 20745 65 20745 106 47340 116 29388 118 29388 123 14760 126 14760 127 35505 131 8643 137 20745 142 47340 143 29388 144 8643
0 8475 3 2148 8 39 13 9139 15 5672 20 23460 26 10557 30 14076 39 14076 53 39 87 70380 96 6444 105 23460 106 6444 116 156 118 156 123 6444 125 6444 127 6444 131 117 137 27417 143 156 145 156
0 9360 2 8112 5 33516 6 28179 8 4992 15 4056 27 12168 30 18824 33 35295 39 30589 53 4992 54 8112 63 105885 65 8112 106 105885 116 28080 118 28080 123 32448 126 32448 127 32448 131 14976 141 12168 143 28080 144 19968
0 9368 3 3068 8 968 15 2121 21 9126 27 3775 30 4203 37 7472 39 4203 40 5604 47 27300 53 3872 65 27300 66 1284 69 7472 87 21015 96 36504 105 6363 106 36504 123 9204 126 9204 127 36504 137 27300 143 29888 145 2588
0 10036 3 7761 9 5252 14 1791 27 7164 31 9312 33 15132 39 17460 47 22113 53 15756 65 22113 96 45396 106 45396 116 37869 118 37869 123 23283 126 23283 127 45396 137 22113 142 45396 143 37869 144 15756
0 10039 3 4576 8 2755 15 1716 27 5148 31 6616 33 10751 39 12405 47 23673 53 2755 61 5148 65 23673 66 11020 96 37401 106 37401 116 23673 118 23673 123 13728 126 13728 127 37401 131 8265 137 23673 142 37401 143 23673
0 10124 3 3458 4 9815 8 1236 14 960 27 3138 30 4552 33 8535 39 7397 47 28886 50 9815 53 1236 61 3840 65 28886 66 4242 106 29445 116 29588 118 29588 123 10374 126 10374 127 29445 131 3708 137 28886 142 29445 143 29588 145 702
0 10124 3 3458 4 9815 8 1236 14 960 27 3138 30 4552 33 8535 39 7397 47 28886 50 9815 53 4944 62 3840 65 28886 66 4242 71 960 106 29445 116 29588 118 29588 123 10374 126 10374 127 29445 137 28886 142 25605 143 29588 145 702
0 10124 3 3458 8 1236 14 960 18 9815 27 3138 30 4552 33 8535 39 7397 47 28886 53 4944 61 960 62 2880 65 28886 66 4242 96 39260 116 29588 118 29588 123 10374 126 10374 127 39260 137 28886 142 26565 143 29588 145 702
0 10384 2 10176 4 10176 9 5036 12 1956 14 5724 17 7632 21 7632 26 36 39 3777 44 10176 48 40704 53 15108 59 10176 83 11187 106 30528 112 144 116 15108 118 15108 123 30528 137 5868 143 15108 145 15108
0 10736 3 3084 4 2313 9 400 12 11364 14 13824 17 18432 21 18432 27 9840 38 30720 59 2313 83 92160 106 6939 112 30720 116 1200 118 1200 123 9252 126 9252 127 9252 131 1200 137 34092 143 1200 144 1200
0 10844 3 4503 9 1792 14 1044 21 11292 27 4155 30 5940 37 7920 39 5940 47 31659 53 5376 65 31659 66 5355 69 7920 87 29700 96 45168 105 4176 106 45168 118 23760 123 13509 126 13509 127 45168 137 31659 143 31680 145 21
0 11836 3 7995 5 17460 9 5036 14 1845 27 7380 30 12416 33 23280 39 20176 47 28395 65 28395 106 69840 116 43503 118 43503 123 23985 126 23985 127 52380 131 15108 137 28395 142 69840 143 43503 144 15108
0 13308 3 4416 4 12945 8 1452 15 1656 27 4968 30 6904 33 12945 39 11219 47 38532 50 12945 53 1452 63 38835 65 38532 66 5808 106 38835 116 38532 118 38532 123 13248 126 13248 127 38835 131 4356 137 38532 143 38532
0 13308 3 4416 8 1452 15 1656 27 4968 30 6904 33 12945 39 11219 47 38532 53 1452 65 38532 66 5808 72 12945 96 51780 106 51780 116 38532 118 38532 123 13248 126 13248 127 51780 131 4356 137 38532 142 38835 143 38532
0 14172 3 4416 4 13881 8 1164 15 1656 27 4968 30 6520 33 12225 39 10595 47 42276 50 13881 53 1164 61 4968 63 41643 65 42276 66 4656 106 41643 116 42276 118 42276 123 13248 126 13248 127 41643 131 3492 137 42276 143 42276
0 14172 3 4416 4 13881 8 1164 15 1656 27 4968 30 6520 33 12225 39 10595 47 42276 50 13881 53 1164 62 4968 65 42276 66 4656 106 41643 116 42276 118 42276 123 13248 126 13248 127 41643 131 3492 137 42276 142 36675 143 42276
0 21612 3 5403 4 15296 6 15296 12 2293 15 2284 17 7648 21 7648 26 2320 39 15840 47 61067 49 16092 59 15296 65 63360 83 38240 106 30592 112 9280 116 63360 118 63360 123 16209 126 117 127 61184 137 70239 143 63360
0 22708 3 6600 4 16968 6 16968 9 923 13 1677 15 1884 17 8484 21 8484 26 2148 39 17004 47 66924 49 19800 59 16020 65 65247 83 42420 106 33936 112 8592 116 68016 118 68016 123 19800 127 66924 131 2769 137 71955 143 68016 145 2769
0 26308 3 9412 8 3780 14 2172 21 25363 27 8688 30 13728 37 18304 39 13728 47 73216 53 15120 65 73216 66 15120 69 18304 87 68640 96 101452 105 7449 106 101452 118 54912 123 28236 126 28236 127 101452 137 73216 143 73216
0 29037 3 8205 4 20688 8 1261 12 1880 15 3432 17 11637 18 15516 21 11637 26 2268 39 22419 47 82752 49 24615 53 1261 59 20688 65 84632 83 58185 112 9072 116 89676 118 89676 123 24615 127 82752 131 3783 137 90272 143 89676 145 5044
0 33919 2 13509 9 1652 14 5184 21 34332 27 16284 30 16452 37 21936 39 16452 44 13509 47 83292 53 4956 65 83292 66 504 69 21936 87 82260 96 137328 105 20736 106 137328 118 65808 123 40527 126 54036 127 137328 137 83292 143 87744 145 4452
0 34613 3 17429 8 11701 14 7039 26 11312 30 17528 33 32865 39 28483 47 74464 53 11701 61 28156 65 74464 66 7336 96 126751 106 126751 116 113932 118 113932 123 52287 126 52287 127 126751 131 35103 137 74464 142 126751 143 113932 145 39468
0 36669 2 13875 8 1652 14 5232 21 36256 27 16756 30 17568 39 17568 40 23424 44 13875 47 89524 53 6608 65 89524 66 2436 87 87840 96 145024 105 20928 106 145024 116 93696 123 41625 126 55500 127 145024 137 89524 143 93696 145 4172
0 42196 3 15321 4 46908 9 4772 15 8208 27 18057 30 20640 33 38700 39 33540 47 127593 59 32832 61 24624 65 127593 66 7749 106 140724 116 134160 118 134160 123 45963 126 45963 127 173556 131 14316 137 127593 142 140724 143 134160 145 6567
0 42976 3 17485 8 8988 14 843 21 40729 26 12903 30 23763 37 31684 39 23763 47 110461 53 8988 65 110461 66 19677 69 31684 87 118815 96 162916 105 3372 106 162916 118 95052 123 52455 126 52455 127 162916 131 26964 137 110461 143 126736 145 16275
0 201007 3 60055 4 145648 8 13071 13 9400 15 21872 17 81927 18 109236 21 81927 26 14868 39 156369 47 582592 49 180165 53 13071 59 145648 65 573192 83 409635 112 59472 116 625476 118 625476 123 180165 127 582592 131 39213 137 610792 143 625476 145 52284
1 1 2 1 9 1 21 1 26 1 30 2 36 2 39 2 44 1 66 2 87 3 96 4 106 4 118 8 123 3 126 4 127 4 131 3 143 1 145 1
1 1 2 1 48 4 54 1 65 1 66 4 96 4 98 4 106 4 112 4 114 4 116 1 117 1 118 1 123 4 131 4 142 4 143 1
1 1 8 1 52 3 79 2 87 2 88 3 91 2 96 2 102 3 106 2 107 2 109 1 115 3 116 3 117 3 118 3 123 2 126 2 127 2 131 1
1 1 8 1 52 3 79 2 88 2 91 2 96 2 102 3 106 2 109 1 114 2 115 3 116 3 117 3 118 3 123 2 126 2 127 2 131 1 142 2 163 1
1 1 8 1 55 2 86 2 91 2 96 2 102 3 106 2 109 3 114 2 115 3 116 3 117 3 118 3 122 1 123 2 127 2 131 3 142 2 163 3
1 1 8 1 55 2 87 1 88 1 91 2 96 2 102 3 106 2 107 2 109 4 115 4 116 4 117 4 118 4 123 2 127 2 131 4 132 1 163 2 164 1
1 1 25 1 29 1 91 2 96 2 98 3 102 2 104 2 105 2 106 2 107 2 110 4 112 3 117 3 123 2 126 2 127 2 131 3 137 1
1 1 45 3 47 4 65 3 66 4 91 3 96 4 98 4 106 4 112 4 114 4 116 3 117 3 118 3 127 4 131 4 142 4 143 3
1 1 45 3 53 4 66 4 84 4 91 3 98 4 102 3 112 4 113 4 114 4
1 1 46 3 83 3 91 3 96 3 98 4 104 3 105 3 106 3 107 3 112 1 116 4 117 4 118 4 127 3 131 4 143 4 144 1 145 3
1 1 47 1 68 3 91 2 96 3 98 3 102 1 106 3 110 3 112 3 114 3 116 3 117 3 118 3 123 2 126 2 127 3 131 3 137 1 142 3 143 3
1 1 47 1 68 4 91 3 96 4 98 4 102 1 106 4 110 4 112 4 114 4 116 4 117 4 118 4 122 1 123 3 126 3 127 4 131 4 142 4 143 4
1 1 57 4 84 4 91 3 96 3 98 4 102 5 106 3 107 3 110 4 112 4 113 4 114 4 116 4 117 4 118 4 122 1 123 3 126 3 127 3 131 4 143 4
1 1 66 3 75 3 91 2 96 2 98 3 102 1 104 1 106 2 110 3 112 3 114 2 116 3 117 3 118 3 123 2 126 2 127 2 128 1 131 3 137 1 142 2
1 2 13 1 32 2 47 5 50 9 53 6 57 6 81 3 91 4 96 9 98 6 106 9 107 3 110 8 112 8 116 6 117 6 118 6 123 4 126 4 137 2 142 6 143 6
1 2 13 1 47 3 65 2 66 2 84 3 96 3 98 2 106 3 107 3 110 1 112 3 113 3 114 3 116 2 117 2 118 2 127 3 131 2 137 6 143 2
1 2 45 6 47 6 50 6 53 8 65 6 66 7 81 1 91 6 96 6 98 8 106 6 112 7 114 6 116 7 117 7 118 7 142 6 143 7 145 1
1 2 47 1 52 8 58 6 65 1 83 1 91 6 96 7 98 8 102 7 104 6 105 6 106 7 107 7 116 1 117 1 118 1 123 6 127 7 143 1 162 1
1 2 47 1 57 3 58 6 83 7 91 6 96 7 98 8 102 1 104 6 105 7 106 7 107 7 110 1 112 1 116 8 117 8 118 8 123 6 127 7 131 8 135 1 143 8 145 5
1 2 47 5 48 6 57 8 81 3 91 6 96 11 98 8 102 3 106 11 107 11 110 3 112 3 113 8 114 3 116 8 117 3 118 8 123 6 127 5 131 8 143 8 150 5
1 2 47 7 49 6 57 8 83 7 91 6 96 7 98 8 102 1 104 1 105 7 106 7 107 7 110 1 112 1 116 8 117 8 118 8 123 6 127 7 131 8 143 8
1 3 2 3 8 4 44 12 58 12 83 12 96 12 104 12 105 12 106 12 107 12 116 12 117 12 118 12 127 12 131 12 143 12 145 12
1 3 2 3 9 3 12 1 46 12 86 9 88 3 96 12 106 12 109 9 114 12 115 3 116 3 117 3 118 3 122 3 127 12 131 9 142 12
1 3 2 3 9 3 13 1 46 12 86 9 88 3 96 12 106 12 109 9 114 12 115 3 116 3 117 3 118 3 122 3 127 12 131 9 142 12
1 3 4 2 8 1 33 2 39 2 47 8 50 2 53 1 65 8 66 4 71 2 106 6 112 4 116 8 118 8 127 6 131 3 137 8 142 6 143 8
1 3 4 2 8 1 33 2 39 2 47 8 50 2 53 1 65 8 66 4 106 6 112 4 116 8 118 8 127 6 131 3 137 8 142 6 143 8
1 3 8 1 13 2 47 3 56 1 79 2 86 4 87 4 96 3 106 3 107 3 109 4 115 6 116 6 117 6 118 6 127 3 131 4 137 8 163 6
1 3 8 1 13 2 47 3 56 1 79 2 86 4 96 3 106 3 109 4 114 4 115 6 116 6 117 6 118 6 127 3 131 4 137 8 142 4 163 6
1 3 8 1 13 2 47 3 56 1 79 2 86 4 96 4 106 4 109 4 114 4 115 6 116 6 117 6 118 6 127 4 131 4 137 8 142 4 163 6
1 3 8 1 33 2 39 2 47 8 53 1 65 8 66 4 72 2 96 8 106 8 112 4 116 8 118 8 127 8 131 3 137 8 142 6 143 8
1 3 8 1 33 2 39 2 47 8 53 1 65 8 66 4 96 8 106 8 107 2 112 4 113 2 116 8 118 8 127 8 131 3 137 8 142 6 143 8
1 3 8 3 24 4 46 6 47 3 56 3 86 9 91 6 96 9 102 12 106 9 114 9 115 12 116 12 117 12 118 12 122 12 127 9 131 12 142 9 163 12
1 3 8 3 25 4 46 6 47 3 56 3 86 9 91 6 96 9 102 16 106 9 114 9 115 16 116 16 117 16 118 16 122 16 127 9 131 12 142 9 163 16
1 3 9 4 25 4 46 13 86 12 91 13 96 13 106 13 114 13 115 1 116 1 117 1 118 1 127 13 131 12 142 13
1 3 9 4 46 13 86 12 87 12 91 13 96 13 106 13 107 13 109 12 115 1 116 1 117 1 118 1 127 13 131 12 164 1
1 4 2 3 15 2 46 12 47 3 65 3 66 7 87 9 96 15 98 13 105 6 106 15 107 15 110 2 112 9 116 9 117 9 118 9 122 3 127 15 131 13 143 9 145 6
1 4 2 4 9 4 26 4 31 6 39 1 44 16 66 8 87 16 96 16 106 16 107 16 116 4 118 4 126 16 127 16 131 12 143 4 145 4
1 4 3 2 9 3 12 3 24 3 47 18 79 3 86 12 88 12 96 24 106 24 114 24 115 12 116 12 117 12 118 12 123 6 126 6 127 24 131 9 137 9 142 24
1 4 3 2 9 3 12 3 47 15 79 3 86 9 88 12 96 21 106 21 109 9 114 21 115 12 116 12 117 12 118 12 123 6 126 6 127 21 131 9 137 9 142 21
1 4 8 3 85 5 86 7 88 12 91 5 96 5 102 7 106 5 109 12 114 19 115 12 116 12 117 12 118 12 123 5 126 5 127 5 131 12 132 3 137 4 142 5
1 4 8 4 24 1 52 12 79 8 88 8 91 8 96 8 102 12 106 8 114 8 115 11 116 12 117 12 118 12 123 8 126 8 127 8 131 4 142 8 143 1 163 4
1 4 12 1 33 5 47 12 50 24 53 16 57 16 81 4 91 12 96 24 98 16 106 24 107 9 110 15 112 15 113 5 116 16 117 16 118 16 123 12 126 12 142 15 143 16
1 4 24 3 55 8 88 8 91 8 96 8 98 12 102 12 106 8 114 8 115 9 116 12 117 12 118 12 123 8 127 8 131 12 137 4 142 8 143 3 163 4
1 4 25 3 55 5 88 5 91 5 96 5 98 9 102 12 106 5 114 5 115 12 116 12 117 12 118 12 123 5 127 5 131 9 137 7 142 5 163 7
1 4 47 14 49 12 52 16 65 14 83 13 91 12 96 14 98 16 102 2 104 1 105 13 106 14 107 14 110 1 112 1 116 14 117 14 118 14 123 12 127 14 143 14 162 1
1 5 2 5 9 5 32 7 38 7 54 5 65 5 66 15 96 20 106 20 110 20 112 35 116 5 118 5 123 20 126 20 127 20 131 15 142 20 143 5
1 5 3 1 8 3 12 3 24 4 44 3 56 3 86 3 96 3 106 3 114 3 115 12 116 12 117 12 118 12 126 3 127 3 131 12 137 9 142 3 163 12
1 5 3 1 8 3 12 3 47 9 56 3 86 12 87 12 96 12 106 12 107 12 109 12 115 12 116 12 117 12 118 12 123 3 126 3 127 12 131 12 137 9 163 12
1 5 3 1 8 3 12 3 47 9 56 3 86 12 96 12 106 12 109 12 114 12 115 12 116 12 117 12 118 12 123 3 126 3 127 12 131 12 137 9 142 12 163 12
1 5 8 4 12 3 25 4 44 7 47 21 86 12 88 16 91 7 96 28 106 28 114 28 115 16 116 16 117 16 118 16 126 7 127 28 131 16 132 5 137 4 142 28 145 4
1 5 13 1 14 2 27 5 39 5 47 17 49 2 57 20 87 20 91 15 96 30 98 20 105 10 106 30 107 30 112 15 116 20 118 20 123 15 126 13 127 30 131 20 143 20
1 6 2 1 8 3 31 4 33 5 39 3 47 11 53 3 54 1 65 12 66 12 96 15 106 15 110 4 116 12 118 12 123 4 126 4 127 15 131 9 137 11 142 15 143 12
1 6 2 3 8 5 53 5 54 3 58 12 65 2 66 10 96 12 102 2 104 12 106 12 110 2 112 12 114 12 116 12 117 12 118 12 123 12 127 12 131 15 137 1 142 12 143 12 145 10
1 6 2 7 14 4 46 28 47 3 65 3 66 15 87 15 96 31 98 27 102 4 105 16 106 31 107 31 112 15 116 15 117 15 118 15 122 7 127 31 131 27 143 15 145 12
1 6 4 4 8 2 15 3 17 3 21 3 27 1 39 6 47 16 53 2 59 15 65 16 83 15 106 12 112 3 116 24 118 24 127 16 131 6 137 16 143 24 145 8
1 6 9 8 55 25 79 1 86 1 87 26 88 25 91 26 96 26 102 25 106 26 107 26 109 24 115 25 116 25 117 25 118 25 123 26 126 1 127 26 131 24
1 6 9 8 55 25 79 1 86 1 88 25 91 26 96 26 102 25 106 26 109 24 114 26 115 25 116 25 117 25 118 25 123 26 126 1 127 26 131 24 142 26
1 6 12 1 14 1 25 7 29 7 91 15 96 15 98 21 105 4 106 15 107 15 110 17 123 15 126 15 127 15 131 21 137 3 149 11
1 7 8 7 25 2 52 22 79 14 88 14 91 14 96 14 102 22 106 14 114 14 115 22 116 22 117 22 118 22 123 14 126 14 127 14 131 6 142 14 163 8
1 8 2 1 12 3 47 8 54 1 65 12 66 11 84 12 96 12 98 11 106 12 107 12 110 1 112 12 113 12 114 12 116 12 117 12 118 12 123 4 126 4 127 12 131 11 137 20 143 12
1 8 3 1 9 3 13 6 24 3 44 3 47 6 79 9 86 9 96 9 106 9 114 9 115 18 116 18 117 18 118 18 126 3 127 9 131 9 137 24 142 9 163 18
1 8 3 1 9 3 13 6 47 24 79 9 86 9 88 18 96 27 106 27 109 9 114 27 115 18 116 18 117 18 118 18 123 3 126 3 127 27 131 9 137 24 142 27
1 8 3 1 12 3 47 9 65 12 66 12 84 12 96 12 98 12 106 12 107 12 112 12 113 12 114 12 116 12 117 12 118 12 123 3 126 3 127 12 131 12 137 21 143 12
1 8 3 13 9 15 15 13 58 39 83 39 96 39 105 39 106 39 107 39 116 39 117 39 118 39 123 39 127 39 131 39 143 39 145 39
1 8 3 13 9 15 15 15 19 45 27 18 30 24 33 45 39 39 62 45 66 18 96 39 116 27 118 27 123 39 126 39 127 39 131 45 142 135 143 27 145 27
1 8 3 13 9 15 15 15 49 39 51 42 83 42 96 42 105 42 106 42 107 42 110 3 112 3 116 45 117 45 118 45 123 39 131 45 143 45 145 45
1 8 3 13 9 15 15 15 51 3 58 39 83 42 96 42 105 42 106 42 107 42 110 3 112 3 116 45 117 45 118 45 123 39 127 39 131 45 143 45 145 45
1 8 3 13 9 15 58 39 83 39 96 39 104 39 105 39 106 39 107 39 116 39 117 39 118 39 123 39 127 39 131 39 143 39 145 39
1 8 12 3 14 3 47 18 57 21 87 21 91 15 96 33 98 23 105 12 106 33 107 33 110 21 112 21 116 21 117 21 118 21 123 15 126 15 127 33 131 23 137 9 143 21
1 8 12 3 32 6 47 15 50 30 53 23 57 18 81 12 91 15 96 30 98 23 106 30 107 12 110 24 112 24 116 18 117 18 118 18 123 15 126 15 137 9 142 18 143 18
1 11 3 4 8 9 31 12 39 3 47 12 53 9 65 12 66 36 96 39 106 39 110 12 114 39 116 12 118 12 123 12 126 12 127 39 131 27 137 12 142 39 143 12
1 12 9 16 24 13 46 52 86 52 91 52 96 52 106 52 114 52 127 52 131 39 142 52
1 12 13 1 15 5 27 12 39 12 47 45 49 9 53 48 57 48 87 48 91 36 96 72 98 48 105 24 106 72 107 72 112 36 116 48 118 48 123 36 126 27 127 72 143 48
1 13 2 13 9 13 26 13 33 18 38 24 54 13 65 13 66 26 96 52 106 52 112 78 116 26 118 26 123 52 126 52 127 52 131 39 142 52 143 26 145 13
1 13 3 8 8 15 13 5 26 5 44 5 51 35 56 15 83 40 96 40 104 70 105 40 106 40 107 40 112 20 116 60 117 60 118 60 125 5 127 5 131 60 143 60 145 60
1 13 3 8 8 15 15 15 47 15 56 15 58 24 83 45 96 39 105 45 106 39 107 45 116 60 117 60 118 60 123 24 127 39 131 60 143 60 145 60 163 15
1 13 3 8 8 15 21 6 26 6 30 26 37 24 39 26 43 32 53 15 66 54 87 18 96 24 106 24 118 104 123 24 126 24 127 24 131 45 143 6 145 6
1 13 3 8 8 15 26 6 30 26 36 26 39 26 53 15 66 54 87 24 96 24 106 24 107 24 118 104 123 24 126 24 127 24 131 45 143 6 145 6
1 13 3 8 8 15 26 6 33 18 38 24 53 60 66 54 96 24 106 24 112 78 116 6 118 6 123 24 126 24 127 24 142 24 143 6 145 6
1 13 3 8 8 15 47 15 56 15 58 24 83 60 96 39 104 60 105 60 106 39 107 60 116 60 117 60 118 60 123 24 127 39 131 60 143 60 145 60
1 13 3 8 8 15 53 15 58 30 66 30 96 30 104 30 106 30 112 30 114 30 116 30 117 30 118 30 121 6 123 30 127 30 131 45 142 30 143 30 145 30
1 15 2 3 8 8 12 4 14 12 20 15 44 3 47 17 56 8 65 13 83 45 96 29 105 60 106 29 116 45 117 45 118 45 123 9 125 12 127 29 131 32 137 25 143 45 145 32
1 15 2 4 8 9 26 4 31 12 33 12 39 7 47 20 53 9 54 4 65 24 66 32 96 36 106 36 116 28 118 28 123 16 126 16 127 36 131 27 137 20 142 36 143 28 145 4
1 15 2 4 8 9 26 4 31 12 39 6 44 4 47 20 53 9 65 20 66 32 87 36 96 36 106 36 107 36 116 24 118 24 123 12 126 16 127 36 131 27 137 20 143 24 145 4
1 15 2 4 8 9 26 4 32 12 47 20 53 9 54 4 65 24 66 32 96 36 106 36 112 48 116 28 117 28 118 28 123 16 126 16 127 36 131 27 137 20 142 36 143 28 145 4
1 15 2 4 8 9 26 4 38 12 44 16 47 20 53 36 65 20 66 32 87 36 96 36 106 36 107 36 112 48 116 24 118 24 126 16 127 36 137 20 143 24 145 4
1 15 2 8 8 13 13 1 26 1 44 32 49 32 51 38 83 38 96 38 104 44 105 38 106 38 107 38 112 4 116 42 117 42 118 42 131 42 132 3 143 42 145 42
1 15 2 8 8 13 13 1 26 1 44 32 51 6 58 32 83 38 96 38 104 44 105 38 106 38 107 38 112 4 116 42 117 42 118 42 127 32 131 42 132 3 143 42 145 42
1 16 2 4 9 7 15 2 27 6 30 13 36 13 39 13 44 4 47 39 65 39 66 21 87 49 96 55 105 6 106 55 107 55 118 52 123 12 126 16 127 55 131 21 137 39 143 39
1 16 2 16 5 45 9 16 26 16 30 32 33 60 39 52 53 48 54 16 65 16 66 32 106 180 116 32 118 32 123 64 126 64 127 64 142 180 143 32 145 16
1 16 3 8 9 12 12 12 24 9 44 24 79 12 86 36 87 36 96 24 106 24 107 24 115 39 116 48 117 48 118 48 126 24 127 24 131 36 137 36 143 9 163 48
1 17 2 17 9 17 15 11 20 40 26 18 30 24 39 24 44 17 87 120 96 68 105 40 106 68 116 51 118 51 123 51 125 7 126 61 127 68 131 51 143 51 145 51
1 18 2 2 9 6 13 13 24 6 44 2 47 55 79 21 86 24 87 63 88 39 96 63 106 63 107 63 115 39 116 39 117 39 118 39 123 6 126 8 127 63 131 18 137 52
1 18 2 2 9 6 13 13 24 6 44 8 47 31 79 21 88 39 96 39 106 39 114 39 115 39 116 39 117 39 118 39 126 8 127 39 131 18 137 52 142 39
1 18 2 2 9 6 13 13 44 2 47 13 79 21 86 18 88 3 96 21 106 21 109 18 114 21 115 39 116 39 117 39 118 39 123 6 126 8 127 21 131 18 137 52 142 21 163 36
1 18 2 2 9 6 13 13 44 2 47 49 57 36 79 21 86 18 88 39 96 57 106 57 109 18 114 57 115 39 116 39 117 39 118 39 123 6 126 8 127 57 131 18 137 52 142 57
1 18 4 3 8 6 30 8 33 15 39 13 47 48 50 3 53 6 54 4 63 45 65 52 66 24 96 36 106 45 116 52 118 52 127 45 131 18 137 48 143 52
1 18 8 6 13 16 15 26 20 67 27 30 30 38 39 38 53 24 66 24 87 190 105 78 137 48
1 18 8 6 18 15 30 8 33 15 39 13 47 52 53 2 65 52 66 24 96 60 116 52 118 52 127 60 131 22 132 4 137 48 142 45 143 52
1 20 2 8 9 11 12 13 24 11 44 32 47 64 79 19 86 44 88 52 96 96 106 96 114 96 115 52 116 52 117 52 118 52 126 32 127 96 131 33 137 39 142 96
1 20 2 8 9 11 12 13 44 8 47 53 57 66 79 19 86 33 88 52 96 85 106 85 109 33 114 85 115 52 116 52 117 52 118 52 123 24 126 32 127 85 131 33 137 39 142 85
1 20 2 8 9 11 12 13 44 32 79 19 86 32 96 32 106 32 109 33 114 32 115 52 116 52 117 52 118 52 126 32 127 32 131 33 137 39 142 32 163 52
1 20 3 4 8 12 14 12 17 3 21 12 39 21 44 12 47 48 56 12 65 36 83 63 96 60 105 39 106 60 107 12 116 84 118 84 119 84 126 12 127 60 131 48 137 36 143 84 145 48
1 21 2 4 8 11 12 12 44 4 56 11 79 4 86 44 96 44 106 44 109 44 114 44 115 48 116 48 117 48 118 48 123 12 126 16 127 44 131 44 137 36 142 44 163 48
1 21 2 4 8 11 12 12 44 16 56 12 79 4 86 16 87 16 96 16 106 16 107 16 109 44 115 48 116 48 117 48 118 48 126 16 127 16 131 44 137 36 163 48
1 21 2 5 8 12 32 17 47 31 53 12 54 5 65 36 66 48 96 51 106 51 110 20 112 68 116 36 117 36 118 36 123 20 126 20 127 51 131 36 137 31 142 51 143 36
1 21 2 5 8 12 38 17 47 31 53 48 54 5 63 51 65 36 66 48 96 51 106 51 110 20 112 68 114 51 116 36 118 36 123 20 126 20 127 51 137 31 143 36
1 22 2 10 9 13 13 3 14 12 20 22 44 40 47 30 49 40 65 27 83 66 96 30 105 88 106 30 116 66 117 66 118 66 127 30 131 39 137 39 143 66 145 39
1 26 3 16 8 30 21 12 26 12 30 52 37 3 39 52 41 52 53 30 66 108 74 3 87 36 96 48 106 48 123 48 126 48 127 48 131 90 143 9 145 12
1 26 3 16 8 30 26 12 31 39 39 52 53 30 66 108 87 169 96 48 106 48 107 172 116 12 118 52 123 48 126 48 127 48 131 90 143 12 145 12 149 3 153 156
1 27 8 9 13 27 14 24 17 32 21 32 26 21 38 61 56 9 83 160 112 84 116 36 118 36 131 36 137 72 143 36 145 36
1 27 8 9 21 18 30 12 37 20 39 9 40 15 47 72 53 36 65 72 66 36 69 12 87 54 96 72 97 72 106 72 117 9 119 65 127 72 137 72 143 72
1 27 8 9 21 20 30 12 37 18 39 12 40 6 47 80 53 9 65 72 66 36 69 12 74 6 87 60 96 80 106 80 118 30 119 66 127 80 131 27 137 72 143 66
1 28 2 21 14 4 68 91 87 63 96 79 98 91 102 16 105 16 106 79 107 79 110 91 112 91 116 91 117 91 118 91 122 16 123 79 126 79 127 79 131 91 143 91
1 28 2 21 15 4 68 91 87 63 96 75 98 91 102 12 105 12 106 75 107 75 110 91 112 91 116 91 117 91 118 91 122 12 123 75 126 75 127 75 131 91 143 91
1 28 3 29 9 36 58 87 66 54 96 87 102 33 104 87 106 87 110 33 112 87 114 87 116 54 117 54 118 54 123 87 127 87 131 108 137 33 142 87 143 54 145 54
1 32 2 20 9 23 13 13 53 69 54 20 58 80 65 7 66 28 96 80 104 80 106 80 110 52 112 80 114 80 116 48 117 48 118 48 123 80 127 80 137 39 142 80 143 48 145 41
1 32 3 4 9 12 13 24 24 9 47 96 79 36 86 36 87 108 88 72 96 108 106 108 107 108 115 63 116 72 117 72 118 72 123 12 126 12 127 108 131 36 137 96 143 9
1 32 3 16 9 24 12 9 14 27 20 39 47 36 65 45 83 117 96 84 105 156 106 84 116 117 117 117 118 117 123 48 125 48 127 84 131 72 137 72 143 117 145 72
1 32 3 52 9 60 26 39 30 99 36 99 39 99 66 141 87 156 96 156 106 156 107 156 118 396 123 156 126 156 127 156 131 180 143 39 145 39
1 34 13 9 33 46 47 109 50 211 53 136 57 136 81 27 91 102 96 211 98 136 106 211 107 73 110 138 112 138 113 46 116 136 117 136 118 136 123 102 126 102 142 138 143 136
1 36 8 12 12 32 15 78 17 78 21 78 27 58 38 141 53 48 83 390 112 174 116 48 118 48 137 96 143 48 145 48
1 36 8 12 13 32 15 70 17 70 21 70 27 66 38 137 53 12 83 350 112 198 116 48 118 48 131 36 137 96 143 48 145 48
1 38 9 44 25 44 28 33 49 59 91 138 96 79 102 20 104 20 105 79 106 79 107 79 110 99 123 138 126 79 127 79 131 132 137 20
1 39 2 7 9 15 26 7 33 33 39 33 47 104 53 45 54 7 65 111 66 38 96 132 106 132 107 33 112 66 113 33 116 118 118 118 123 28 126 28 127 132 137 104 142 99 143 118 145 7
1 39 2 7 9 15 26 7 33 33 39 33 47 104 54 7 65 111 66 38 72 33 96 132 106 132 112 66 116 118 118 118 123 28 126 28 127 132 131 45 137 104 142 99 143 118 145 7
1 39 2 13 8 26 15 32 20 37 26 8 44 52 47 39 53 104 65 39 83 111 96 91 105 148 106 91 112 32 116 143 117 143 118 143 125 52 127 91 137 39 143 143 145 104
1 39 2 13 8 26 15 32 20 37 26 8 44 52 47 65 49 52 56 26 65 39 83 111 96 65 105 148 106 65 112 32 116 143 117 143 118 143 127 65 131 104 137 39 143 143 145 104
1 39 2 39 9 39 14 12 21 39 27 48 30 87 36 116 39 87 40 116 44 39 66 117 87 69 96 156 105 48 106 156 123 117 126 156 127 156 131 117
1 39 8 13 12 26 15 42 21 18 26 30 51 72 53 13 65 26 96 72 105 54 106 72 112 78 116 78 117 78 118 78 131 39 137 104 143 78 145 52
1 39 8 13 13 39 15 40 17 40 21 40 26 49 38 99 56 13 83 200 112 196 116 52 118 52 131 52 137 104 143 52 145 52
1 41 3 28 15 30 27 51 68 153 87 84 96 84 98 153 102 39 106 84 107 84 112 153 116 153 117 153 118 153 123 84 126 84 127 84 131 153 137 39 143 153
1 45 2 24 8 39 21 24 26 24 30 76 37 6 39 76 41 76 44 96 53 39 66 132 74 6 87 72 96 96 106 96 126 96 127 96 131 117 143 18 145 24
1 45 2 24 8 39 26 24 30 76 36 76 39 76 44 24 53 39 66 132 87 96 96 96 106 96 107 96 118 304 123 72 126 96 127 96 131 117 143 24 145 24
1 46 2 22 9 28 12 26 25 21 44 88 79 41 87 88 88 88 96 88 106 88 107 88 115 125 116 125 117 125 118 125 126 88 127 88 131 84 137 78 145 21 163 37
1 46 2 22 9 28 12 26 25 21 44 88 79 41 88 125 96 88 106 88 114 88 115 125 116 125 117 125 118 125 126 88 127 88 131 84 137 78 142 88 145 21
1 48 3 10 9 22 27 10 31 24 33 39 39 45 47 136 65 136 66 66 81 10 96 166 106 166 107 49 113 39 116 136 118 136 123 30 126 30 127 166 131 66 137 136 142 117 143 136
1 48 9 12 13 52 15 98 17 98 21 98 27 102 38 199 83 490 112 306 116 36 118 36 131 36 137 156 143 36 145 36
1 51 2 43 9 45 26 43 32 66 47 26 53 135 54 43 65 69 66 92 96 198 106 198 112 264 116 112 117 112 118 112 123 172 126 172 127 198 137 26 142 198 143 112 145 43
1 51 2 43 9 45 26 43 38 66 44 172 47 26 65 26 66 92 87 198 96 198 106 198 107 198 112 264 116 69 118 69 126 172 127 198 131 135 137 26 143 69 145 43
1 51 13 28 14 21 25 40 29 40 91 69 96 69 98 120 105 69 106 69 107 69 110 160 123 69 126 69 127 69 131 120 137 84
1 56 3 43 9 57 32 75 47 96 53 171 65 96 66 171 96 225 106 225 110 129 112 300 116 96 117 96 118 96 123 129 126 129 127 225 137 96 142 225 143 96
1 59 2 23 9 32 12 12 14 36 20 59 44 23 47 69 49 92 65 81 83 177 96 69 105 236 106 69 116 177 117 177 118 177 123 69 127 69 131 96 137 117 143 177 145 96
1 60 2 6 8 26 12 13 14 39 16 45 21 60 44 6 47 104 56 26 65 91 83 195 96 128 106 128 116 195 117 195 118 195 123 18 125 24 127 128 131 104 137 130 143 195 145 104
1 60 2 32 8 52 13 3 27 4 44 128 49 128 51 153 56 9 83 153 96 153 104 178 105 153 106 153 107 153 112 12 116 165 117 165 118 165 131 165 143 165 145 165
1 60 2 32 8 52 15 13 21 26 27 39 30 39 37 52 39 39 44 8 53 52 67 208 69 52 87 78 96 104 106 104 118 156 123 96 126 104 127 104 131 156
1 60 2 48 9 51 13 13 44 48 58 192 83 153 96 192 104 192 105 192 106 192 107 192 116 153 117 153 118 153 123 144 127 192 131 153 137 39 143 153 145 153
1 61 12 21 15 28 47 160 57 181 75 15 87 196 91 120 96 280 98 181 105 84 106 280 107 280 110 211 112 196 116 196 117 196 118 196 123 120 126 120 127 280 131 181 137 63 143 181
1 61 13 28 14 21 47 160 57 132 75 15 87 147 91 71 96 231 98 132 105 84 106 231 107 231 110 162 112 147 116 147 117 147 118 147 123 71 126 71 127 231 131 132 137 112 143 132
1 62 3 19 8 46 15 69 20 66 27 23 47 129 49 57 56 46 65 83 83 198 96 129 105 264 106 129 112 69 116 267 117 267 118 267 123 57 127 129 131 184 137 83 143 267 145 184
1 63 2 12 8 33 12 36 24 44 44 48 56 33 79 12 86 48 96 48 106 48 114 48 115 144 116 144 117 144 118 144 126 48 127 48 131 132 137 108 142 48 163 144
1 64 2 64 5 249 9 64 15 32 27 96 30 160 33 300 39 260 54 64 61 96 63 996 65 64 66 192 106 996 116 64 118 64 123 256 126 256 127 256 131 192 143 64
1 65 3 13 8 39 14 3 27 12 38 48 47 117 53 39 65 117 66 156 87 144 96 156 105 12 106 156 107 156 112 192 116 117 118 117 123 39 126 39 127 156 131 117 137 117 143 117
1 65 3 40 8 75 26 36 31 108 39 72 47 276 65 276 66 288 96 396 102 24 106 396 114 396 116 288 118 288 123 120 126 120 127 396 131 300 132 300 142 396 143 288 145 12
1 69 2 45 9 51 26 45 31 72 33 86 39 42 47 78 53 153 54 45 65 123 66 108 96 258 106 258 116 168 118 168 123 180 126 180 127 258 137 78 142 258 143 168 145 45
1 72 3 43 9 61 27 43 38 78 47 148 53 183 65 148 66 183 81 43 96 277 106 277 107 43 112 312 114 234 116 148 118 148 123 129 126 129 127 277 137 148 142 234 143 148
1 72 8 24 12 48 15 90 20 205 27 78 30 110 37 12 39 110 53 96 65 48 66 96 69 12 87 550 105 270 118 36 137 192 143 48
1 74 3 16 8 46 12 23 14 69 20 81 47 82 56 46 65 59 83 243 96 130 105 324 106 130 116 243 117 243 118 243 123 48 125 48 127 130 131 184 137 128 143 243 145 184
1 78 3 48 8 90 13 30 27 40 51 245 56 90 83 245 96 245 104 490 105 245 106 245 107 245 112 115 116 360 117 360 118 360 131 360 143 360 145 360
1 79 3 35 8 73 14 73 16 81 21 108 47 132 49 32 56 73 65 59 83 351 96 205 106 205 116 351 117 351 118 351 123 105 126 73 127 205 131 292 137 59 143 351 145 292
1 79 3 35 8 73 14 73 16 81 21 108 47 132 56 73 65 59 83 351 96 237 106 237 116 351 117 351 118 351 123 105 125 32 126 73 127 237 131 292 137 59 143 351 145 292
1 80 2 32 9 44 12 52 24 33 44 128 79 76 86 132 87 132 96 128 106 128 107 128 115 175 116 208 117 208 118 208 126 128 127 128 131 132 137 156 143 33 163 208
1 80 2 64 9 68 12 13 44 64 58 256 65 13 83 217 96 256 104 256 105 256 106 256 107 256 116 217 117 217 118 217 123 192 127 256 131 204 137 52 143 217 145 204
1 80 3 121 9 141 13 6 26 6 49 363 51 399 83 399 96 399 104 435 105 399 106 399 107 399 112 24 116 423 117 423 118 423 123 363 131 423 137 18 143 423 145 423
1 80 3 121 9 141 13 6 26 6 51 36 58 363 83 399 96 399 104 435 105 399 106 399 107 399 112 24 116 423 117 423 118 423 123 363 127 363 131 423 137 18 143 423 145 423
1 86 2 26 9 41 15 13 27 39 31 60 39 80 44 104 47 195 65 195 66 123 87 260 96 299 105 39 106 299 107 299 116 195 118 195 126 104 127 299 131 123 137 195 143 195
1 87 2 23 8 52 13 16 14 64 20 87 44 92 47 121 49 92 56 52 65 53 83 261 96 121 105 348 106 121 116 261 117 261 118 261 127 121 131 208 137 117 143 261 145 208
1 87 2 23 8 52 13 16 14 64 20 87 44 92 47 121 56 52 65 53 83 261 96 213 105 348 106 213 116 261 117 261 118 261 125 92 127 213 131 208 137 117 143 261 145 208
1 91 3 20 8 57 32 72 47 156 53 228 65 156 66 228 96 216 106 216 110 60 112 288 116 156 117 156 118 156 123 60 126 60 127 216 137 156 142 216 143 156
1 93 2 8 8 39 15 4 27 12 31 48 33 76 39 84 47 208 53 39 54 8 61 12 65 216 66 156 96 240 106 240 116 216 118 216 123 32 126 32 127 240 131 117 137 208 142 240 143 216
1 96 9 24 12 104 15 222 17 222 21 222 27 178 38 411 83 1110 112 534 116 72 118 72 131 72 137 312 143 72 145 72
1 98 2 18 9 38 15 9 21 83 27 27 30 65 37 65 39 65 41 65 44 18 47 260 65 260 66 114 69 65 87 249 96 332 106 332 123 54 126 72 127 332 131 114 137 260 143 260
1 100 3 52 9 77 26 39 31 87 39 116 47 221 65 221 66 192 87 377 96 377 106 377 107 377 116 260 118 260 123 156 126 156 127 377 131 231 137 221 143 260 145 39
1 103 3 20 8 61 27 20 32 76 47 188 53 61 65 188 66 244 81 20 96 248 106 248 107 20 112 304 116 188 117 188 118 188 123 60 126 60 127 248 131 183 137 188 142 228 143 188
1 106 2 106 9 106 15 125 20 375 27 183 30 225 37 48 39 225 44 106 66 126 69 48 87 1125 96 424 105 375 106 424 118 144 123 318 126 424 127 424 131 318 143 192 145 192
1 108 9 27 13 117 14 84 17 112 21 112 26 96 38 236 83 560 112 384 116 81 118 81 131 81 137 351 143 81 145 81
1 112 3 24 9 52 15 9 21 97 27 27 30 79 37 79 39 79 41 79 47 316 65 316 66 156 69 79 87 291 96 388 106 388 123 72 126 72 127 388 131 156 137 316 143 316
1 116 15 78 21 87 27 17 44 348 55 348 65 348 66 220 83 321 91 348 96 348 98 464 105 234 106 348 112 271 116 592 117 592 118 592 127 348 131 464 143 592 145 244 162 27
1 117 8 39 12 104 15 152 17 152 21 152 26 116 38 306 53 156 83 760 112 464 116 156 118 156 137 312 143 156 145 156
1 117 8 39 12 104 15 152 17 152 21 152 26 116 38 306 56 39 83 760 112 464 116 156 118 156 131 156 137 312 143 156 145 156
1 120 3 13 9 43 27 13 30 56 33 105 39 91 47 364 65 364 66 129 81 13 96 403 106 403 107 88 113 75 116 364 118 364 123 39 126 39 127 403 131 129 137 364 142 315 143 364
1 121 2 13 9 40 14 4 27 16 30 56 33 105 39 91 47 351 53 120 54 13 65 364 66 120 72 88 96 403 106 403 116 364 118 364 123 52 126 52 127 403 137 351 142 315 143 364
1 124 3 80 9 111 15 84 16 63 26 81 30 108 37 144 39 108 47 243 65 243 69 144 87 231 96 483 106 483 107 483 118 432 123 240 126 240 127 483 131 333 137 243 143 576 145 333
1 138 2 86 9 99 15 43 27 129 32 171 47 169 54 86 65 255 66 297 96 513 106 513 112 684 116 255 117 255 118 255 123 344 126 344 127 513 131 297 137 169 142 513 143 255
1 143 2 35 9 62 13 117 14 112 21 84 26 89 44 35 49 140 51 336 83 186 96 336 105 252 106 336 116 186 117 186 118 186 123 105 131 186 137 351 143 186 145 186
1 147 2 8 8 57 15 4 21 96 27 12 30 88 37 88 39 88 41 88 44 8 47 352 53 57 65 352 66 228 74 88 87 288 96 384 106 384 123 24 126 32 127 384 131 171 137 352 143 264
1 149 2 125 9 131 13 26 44 125 49 211 68 393 83 289 96 289 104 78 105 289 106 289 107 289 110 393 112 104 116 393 117 393 118 393 123 375 126 289 127 289 131 393 137 78 143 393
1 152 2 140 9 143 13 13 15 140 21 140 26 48 44 140 49 560 51 560 83 237 96 560 105 420 106 560 112 192 116 429 117 429 118 429 123 420 131 429 137 39 143 429 145 429
1 153 8 51 12 136 14 171 17 228 21 228 27 79 38 380 56 51 83 1140 112 380 116 204 118 204 131 204 137 408 143 204 144 143 145 61
1 156 9 39 13 169 15 140 17 140 21 140 26 204 38 379 83 700 112 816 116 117 118 117 131 117 137 507 143 117 145 117
1 164 3 142 9 183 33 225 38 300 47 249 65 249 66 549 96 675 106 675 110 426 112 975 116 249 118 249 123 426 126 426 127 675 131 549 137 249 142 675 143 249
1 169 3 104 8 195 15 180 26 45 58 312 83 405 96 312 105 405 106 312 107 312 112 180 116 585 117 585 118 585 123 312 127 312 131 585 143 585 145 585
1 176 3 40 9 84 13 123 25 63 47 123 79 180 87 243 88 432 96 243 106 243 107 243 115 432 116 432 117 432 118 432 123 120 126 120 127 243 131 252 137 492 145 63
1 176 3 40 9 84 13 123 25 63 47 123 79 180 88 243 96 243 106 243 114 243 115 432 116 432 117 432 118 432 123 120 126 120 127 243 131 252 137 492 142 243 145 63 163 189
1 177 2 40 8 99 15 20 27 60 32 144 47 272 53 99 54 40 65 312 66 396 96 432 106 432 112 576 116 312 117 312 118 312 123 160 126 160 127 432 131 297 137 272 142 432 143 312
1 180 2 96 5 531 8 156 15 48 27 144 30 352 33 660 39 572 53 156 54 96 61 144 63 2124 65 96 66 624 106 2124 116 96 118 96 123 384 126 384 127 384 131 468 143 96
1 183 2 103 9 123 12 65 53 369 54 103 58 412 65 168 66 217 96 412 104 412 106 412 110 195 112 412 114 412 116 320 117 320 118 320 123 412 127 412 137 260 142 412 143 320 145 152
1 186 2 86 9 111 15 43 27 129 38 180 44 344 47 325 65 325 66 333 87 540 96 669 105 129 106 669 107 669 112 720 116 325 118 325 126 344 127 669 131 333 137 325 143 325
1 186 2 142 9 153 33 237 38 316 47 143 54 142 65 285 66 459 96 711 106 711 110 568 112 1027 116 285 118 285 123 568 126 568 127 711 131 459 137 143 142 711 143 285
1 188 3 121 9 168 12 123 25 126 79 114 87 363 88 618 96 363 106 363 107 363 115 618 116 618 117 618 118 618 123 363 126 363 127 363 131 504 137 369 145 126
1 188 3 121 9 168 12 123 25 126 79 114 88 363 96 363 106 363 114 363 115 618 116 618 117 618 118 618 123 363 126 363 127 363 131 504 137 369 142 363 145 126 163 255
1 188 3 172 9 219 26 129 32 261 47 267 65 267 66 528 96 783 106 783 112 1044 116 396 117 396 118 396 123 516 126 516 127 783 131 657 137 267 142 783 143 396 145 129
1 188 3 172 9 219 26 129 38 261 47 267 65 267 66 528 87 783 96 783 106 783 107 783 112 1044 116 396 118 396 123 516 126 516 127 783 131 657 137 267 143 396 145 129
1 188 3 229 9 276 14 207 20 327 44 687 47 153 49 480 65 153 83 981 96 360 105 1308 106 360 116 981 117 981 118 981 126 207 127 360 131 828 137 153 143 981 145 828
1 192 9 48 12 44 14 84 21 112 27 16 39 159 47 448 65 492 83 448 96 448 105 336 106 448 112 29 116 636 118 636 119 636 127 448 131 144 137 624 143 636 145 144 146 19
1 192 9 48 13 208 15 338 20 801 27 390 30 438 39 438 53 144 66 144 87 2190 105 1014 137 624
1 195 2 104 8 169 26 104 33 228 38 304 53 169 54 104 65 104 66 572 96 416 106 416 112 988 116 208 118 208 123 416 126 416 127 416 131 507 142 416 143 208 145 104
1 200 2 200 4 236 9 200 15 225 17 177 21 177 27 75 39 150 44 200 49 800 51 944 83 450 106 708 116 600 118 600 123 600 131 600 143 600 145 600
1 202 2 26 4 169 9 70 26 26 30 96 33 180 39 156 47 572 50 169 53 210 54 26 65 598 66 184 106 507 116 624 118 624 123 104 126 104 127 507 137 572 142 507 143 624 145 26
1 204 8 68 13 204 14 261 17 348 21 348 27 185 38 580 56 68 83 1740 112 580 116 272 118 272 131 272 137 544 143 272 144 25 145 247
1 208 3 128 5 585 8 240 26 96 30 416 33 780 39 676 53 240 63 2340 66 864 106 2340 116 96 118 96 123 384 126 384 127 384 131 720 143 96 145 96
1 208 3 128 5 585 8 240 26 96 30 416 33 780 39 676 53 240 66 864 106 2340 116 96 118 96 123 384 126 384 127 384 131 720 142 2340 143 96 145 96
1 213 2 40 8 111 15 20 27 60 38 156 44 160 47 368 53 444 65 368 66 444 87 468 96 528 105 60 106 528 107 528 112 624 116 368 118 368 126 160 127 528 137 368 143 368
1 213 2 57 8 128 15 192 20 201 27 64 44 228 47 283 53 512 65 283 83 603 96 511 105 804 106 511 112 192 116 795 117 795 118 795 125 228 127 511 137 283 143 795 145 512
1 213 2 57 8 128 15 192 20 201 27 64 44 228 47 411 49 228 56 128 65 283 83 603 96 411 105 804 106 411 112 192 116 795 117 795 118 795 127 411 131 512 137 283 143 795 145 512
1 216 2 40 9 84 13 143 25 63 44 40 47 143 79 240 87 303 88 492 96 303 106 303 107 303 115 492 116 492 117 492 118 492 123 120 126 160 127 303 131 252 137 572 145 63
1 216 2 40 9 84 13 143 25 63 44 160 47 143 79 240 88 492 96 303 106 303 114 303 115 492 116 492 117 492 118 492 126 160 127 303 131 252 137 572 142 303 145 63
1 217 2 205 9 208 12 13 15 205 21 205 26 61 44 205 49 820 51 820 83 380 96 820 105 615 106 820 112 244 116 624 117 624 118 624 123 615 131 624 137 39 143 624 145 624
1 224 3 52 9 108 14 12 21 195 27 48 30 156 37 156 39 156 41 156 47 624 65 624 66 324 69 156 87 537 96 780 105 48 106 780 123 156 126 156 127 780 131 324 137 624 143 624
1 236 2 60 9 104 12 39 14 117 16 177 21 236 44 240 47 416 49 240 65 455 83 767 96 416 106 416 116 767 117 767 118 767 127 416 131 312 137 572 143 767 145 312
1 236 3 40 8 132 13 15 26 45 32 177 47 411 53 132 65 396 66 528 96 531 106 531 112 708 116 396 117 396 118 396 123 120 126 120 127 531 131 396 137 456 142 531 143 396
1 239 2 239 9 239 14 120 20 480 26 209 30 288 39 288 44 239 66 28 87 1440 96 956 105 480 106 956 116 689 118 689 123 717 126 956 127 956 131 717 143 689 145 689
1 239 3 28 5 172 8 117 15 144 17 172 21 172 26 36 39 246 47 516 49 84 53 117 65 516 83 594 106 688 112 144 116 984 118 984 123 84 127 516 131 351 137 516 143 984 145 468
1 239 3 28 8 117 15 144 17 172 19 172 21 172 26 36 39 246 44 84 47 516 49 84 53 117 65 516 83 738 96 516 116 984 118 984 127 516 131 351 137 516 143 984 145 468
1 243 2 24 8 105 15 12 27 36 30 176 36 176 39 176 44 24 47 528 53 105 65 528 66 420 87 588 96 624 105 36 106 624 107 624 118 704 123 72 126 96 127 624 131 315 137 528 143 528
1 256 3 416 5 1311 9 480 14 96 27 384 30 864 33 1620 39 1404 61 384 63 5244 66 1440 106 5244 123 1248 126 1248 127 1248 131 1440
1 256 9 64 12 208 15 390 20 795 27 338 30 402 37 52 39 402 53 192 65 208 66 192 69 52 87 2010 105 1170 118 156 137 832 143 208
1 258 3 45 8 146 15 219 16 198 21 264 27 73 47 639 49 135 56 146 65 493 83 858 96 639 106 639 112 219 116 1077 117 1077 118 1077 123 135 127 639 131 584 137 493 143 1077 145 584
1 260 3 52 8 156 14 12 27 48 31 192 33 208 39 117 47 468 53 156 65 468 66 624 96 624 106 624 116 468 118 468 123 156 126 156 127 624 131 468 137 468 142 624 143 468
1 260 3 52 8 156 14 12 27 48 31 192 39 117 47 468 53 156 65 468 66 624 87 576 96 624 105 48 106 624 107 624 116 468 118 468 123 156 126 156 127 624 131 468 137 468 143 468
1 261 2 133 9 165 32 316 39 237 47 416 54 133 65 549 66 495 96 948 106 948 110 532 112 1027 116 549 118 549 123 532 126 532 127 948 131 495 137 416 142 948 143 549
1 261 2 133 9 165 33 237 38 316 47 416 54 133 65 549 66 495 96 948 106 948 107 237 110 532 112 1027 113 237 116 549 118 549 123 532 126 532 127 948 131 495 137 416 142 711 143 549
1 264 2 65 8 153 14 20 27 80 32 213 47 379 53 153 54 65 65 444 66 612 96 639 106 639 112 852 116 444 117 444 118 444 123 260 126 260 127 639 131 459 137 379 142 639 143 444
1 268 3 80 9 147 15 30 27 90 30 237 36 237 39 237 47 711 65 711 66 441 87 861 96 951 105 90 106 951 107 951 118 948 123 240 126 240 127 951 131 441 137 711 143 711
1 277 3 68 8 183 33 216 38 288 47 444 53 183 65 444 66 732 96 648 106 648 110 204 112 936 116 444 118 444 123 204 126 204 127 648 131 549 137 444 142 648 143 444
1 282 2 142 9 177 15 71 27 213 33 270 38 360 47 455 54 142 61 213 65 597 66 531 96 1023 106 1023 112 1170 116 597 118 597 123 568 126 568 127 1023 131 531 137 455 142 1023 143 597
1 287 3 16 8 117 15 6 21 186 27 18 30 174 37 174 39 174 41 174 47 696 53 117 65 696 66 468 74 174 87 558 96 744 106 744 123 48 126 48 127 744 131 351 137 696 143 522
1 288 3 133 9 205 27 133 32 312 39 234 47 670 65 670 66 615 81 133 96 1069 106 1069 107 133 112 1014 116 670 118 670 123 399 126 399 127 1069 131 615 137 670 142 936 143 670
1 300 3 104 9 179 15 39 27 117 31 222 39 296 47 767 65 767 66 537 87 962 96 1079 105 117 106 1079 107 1079 116 767 118 767 123 312 126 312 127 1079 131 537 137 767 143 767
1 300 3 217 9 292 14 219 16 327 21 436 47 541 49 432 65 541 83 1417 96 760 106 760 116 1417 117 1417 118 1417 123 651 126 219 127 760 131 876 137 541 143 1417 145 876
1 304 3 56 9 132 26 42 33 261 39 261 47 876 65 876 66 354 72 261 96 1044 106 1044 112 522 116 918 118 918 123 168 126 168 127 1044 131 396 137 876 142 783 143 918 145 42
1 304 3 56 9 132 26 42 33 261 39 261 47 876 65 876 66 354 96 1044 106 1044 107 261 112 522 113 261 116 918 118 918 123 168 126 168 127 1044 131 396 137 876 142 783 143 918 145 42
1 309 2 66 8 169 15 208 16 222 21 296 26 52 44 66 47 494 53 169 65 494 83 962 96 758 106 758 112 208 116 1170 117 1170 118 1170 123 198 125 264 127 758 131 507 137 494 143 1170 145 676
1 309 2 66 8 169 15 208 16 222 21 296 26 52 44 66 47 663 49 264 56 169 65 494 83 962 96 663 106 663 112 208 116 1170 117 1170 118 1170 123 198 127 663 131 676 137 494 143 1170 145 676
1 310 3 32 8 146 12 73 14 219 16 243 21 324 47 542 56 146 65 469 83 1053 96 638 106 638 116 1053 117 1053 118 1053 123 96 125 96 127 638 131 584 137 688 143 1053 145 584
1 312 2 65 8 169 14 20 27 80 38 229 44 260 47 507 53 676 65 507 66 676 87 687 96 767 105 80 106 767 107 767 112 916 116 507 118 507 126 260 127 767 137 507 143 507
1 312 2 312 4 708 7 944 9 312 15 351 17 767 21 767 27 117 39 234 44 312 49 1248 83 351 106 3068 112 351 116 936 118 936 123 936 131 936 143 936 145 936
1 313 3 32 8 147 15 12 27 36 30 232 36 232 39 232 47 696 53 147 65 696 66 588 87 756 96 792 105 36 106 792 107 792 118 928 123 96 126 96 127 792 131 441 137 696 143 696
1 315 2 168 8 273 12 52 15 143 27 221 44 364 47 65 56 273 64 1092 83 429 96 429 105 429 106 429 107 429 112 663 116 1092 117 1092 118 1092 126 364 127 429 143 1092
1 320 3 28 5 244 8 144 15 216 17 244 21 244 27 72 39 327 47 732 49 84 53 144 65 732 83 765 106 976 112 216 116 1308 118 1308 123 84 127 732 131 432 137 732 143 1308 145 576
1 325 2 169 9 208 15 192 20 313 26 48 44 169 47 507 49 676 65 507 83 939 96 507 105 1252 106 507 112 192 116 1131 117 1131 118 1131 123 507 127 507 131 624 137 507 143 1131 145 624
1 325 3 200 8 375 15 75 21 150 27 225 30 261 37 348 39 261 53 375 66 108 67 1392 69 348 87 225 96 600 105 225 106 600 118 1044 123 600 126 600 127 600 131 1125
1 325 3 200 8 375 21 150 26 200 30 276 37 368 39 276 53 375 66 28 67 1472 69 368 87 450 96 600 106 600 118 1104 123 600 126 600 127 600 131 1125
1 327 2 56 8 165 32 272 39 204 47 592 53 165 54 56 65 648 66 660 96 816 106 816 110 224 112 884 116 648 118 648 123 224 126 224 127 816 131 495 137 592 142 816 143 648
1 327 2 56 8 165 33 204 38 272 47 592 53 165 54 56 65 648 66 660 96 816 106 816 107 204 110 224 112 884 113 204 116 648 118 648 123 224 126 224 127 816 131 495 137 592 142 612 143 648
1 327 2 68 8 177 15 34 27 102 33 234 38 312 47 532 53 708 54 68 61 102 65 600 66 708 96 804 106 804 112 1014 116 600 118 600 123 272 126 272 127 804 137 532 142 804 143 600
1 333 8 111 15 32 17 32 21 222 26 8 30 124 37 248 39 124 42 248 47 888 53 111 65 888 66 340 74 248 87 570 96 888 106 888 118 496 127 888 131 333 137 888 143 744 145 104
1 337 3 80 8 219 26 60 38 264 47 552 53 219 65 552 66 816 87 792 96 792 106 792 107 792 112 1056 116 612 118 612 123 240 126 240 127 792 131 657 137 552 143 612 145 60
1 343 3 164 8 333 15 372 16 279 26 216 30 288 37 384 39 288 47 204 53 333 65 204 69 384 96 696 106 696 107 696 118 1152 123 492 126 492 127 696 131 999 137 204 143 1536 145 1332
1 345 2 56 8 171 15 28 27 84 33 216 38 288 47 640 53 171 54 56 65 696 66 684 72 216 96 864 106 864 112 936 116 696 118 696 123 224 126 224 127 864 131 513 137 640 142 648 143 696
1 348 2 53 8 169 13 52 14 208 16 261 21 348 44 53 47 676 49 212 56 169 65 455 83 1131 96 676 106 676 116 1131 117 1131 118 1131 123 159 127 676 131 676 137 663 143 1131 145 676
1 348 2 53 8 169 13 52 14 208 16 261 21 348 44 53 47 676 56 169 65 455 83 1131 96 888 106 888 116 1131 117 1131 118 1131 123 159 125 212 127 888 131 676 137 663 143 1131 145 676
1 351 2 39 8 156 14 12 27 48 31 192 33 283 39 273 47 741 53 156 54 39 61 48 65 780 66 624 96 897 106 897 116 780 118 780 123 156 126 156 127 897 131 468 137 741 142 897 143 780
1 352 2 108 9 169 13 39 14 156 16 264 21 352 44 108 47 676 49 432 65 637 83 1144 96 676 106 676 116 1144 117 1144 118 1144 123 324 127 676 131 507 137 793 143 1144 145 507
1 352 3 65 8 204 12 15 26 60 32 264 47 597 53 204 65 612 66 816 96 792 106 792 112 1056 116 612 117 612 118 612 123 195 126 195 127 792 131 612 137 657 142 792 143 612
1 360 2 192 5 855 8 312 26 192 30 608 33 1140 39 988 53 312 54 192 63 3420 65 192 66 1056 106 3420 116 384 118 384 123 768 126 768 127 768 131 936 143 384 145 192
1 379 2 39 9 124 27 52 30 176 33 330 39 286 47 1105 50 1261 53 372 54 39 65 1144 66 372 96 1261 106 1261 107 271 113 271 116 1144 118 1144 123 156 126 156 137 1105 142 990 143 1144
1 391 3 56 8 205 27 56 33 228 38 304 47 800 53 205 65 800 66 820 81 56 96 968 106 968 107 284 112 988 113 228 116 800 118 800 123 168 126 168 127 968 131 615 137 800 142 684 143 800
1 404 3 130 9 231 14 30 27 120 30 351 36 351 39 351 47 1053 65 1053 66 693 87 1323 96 1443 105 120 106 1443 107 1443 118 1404 123 390 126 390 127 1443 131 693 137 1053 143 1053
1 416 2 416 5 1433 9 416 14 128 27 512 30 928 33 1740 39 1508 54 416 61 512 63 5732 65 416 66 1248 106 5732 116 416 118 416 123 1664 126 1664 127 1664 131 1248 143 416
1 416 2 416 7 1433 9 416 14 128 27 512 30 928 33 1740 39 1508 53 1248 54 416 65 416 66 1248 71 128 96 1664 106 5220 116 416 118 416 123 1664 126 1664 127 1664 141 512 142 5220 143 416
1 416 3 256 5 1305 8 480 15 96 27 288 30 928 33 1740 39 1508 53 480 63 5220 66 1920 106 5220 123 768 126 768 127 768 131 1440
1 416 3 256 5 1377 8 480 15 96 27 288 30 928 33 1740 39 1508 53 480 61 288 63 5508 66 1920 106 5508 123 768 126 768 127 768 131 1440
1 416 3 256 5 1377 8 480 15 96 27 288 30 928 33 1740 39 1508 53 480 62 288 66 1920 106 5508 123 768 126 768 127 768 131 1440 142 5220
1 416 3 676 9 780 26 507 33 891 38 1188 66 1833 96 2028 106 2028 112 3861 116 507 118 507 123 2028 126 2028 127 2028 131 2340 142 2028 143 507 145 507
1 428 3 169 9 276 14 39 27 156 31 324 39 432 47 1053 65 1053 66 828 87 1404 96 1560 105 156 106 1560 107 1560 116 1053 118 1053 123 507 126 507 127 1560 131 828 137 1053 143 1053
1 455 3 208 8 429 13 78 26 234 33 612 38 816 47 78 53 429 66 1716 96 702 106 702 112 2652 123 624 126 624 127 702 131 1287 137 312 142 702
1 464 3 52 4 390 9 168 14 12 27 48 30 216 33 405 39 351 47 1404 50 390 63 1170 65 1404 66 504 106 1170 116 1404 118 1404 123 156 126 156 127 1170 131 504 137 1404 143 1404
1 464 3 52 9 168 14 12 18 390 27 48 30 216 33 405 39 351 47 1404 65 1404 66 504 96 1560 116 1404 118 1404 123 156 126 156 127 1560 131 504 137 1404 142 1170 143 1404
1 464 3 52 9 168 14 12 27 48 30 216 33 405 39 351 47 1404 65 1404 66 504 72 345 96 1560 106 1560 116 1404 118 1404 123 156 126 156 127 1560 131 504 137 1404 142 1215 143 1404
1 468 2 104 9 195 15 68 26 121 30 248 33 465 39 403 47 1183 53 585 54 104 61 204 65 1287 66 260 96 1599 106 1599 116 1612 118 1612 123 416 126 416 127 1599 137 1183 142 1599 143 1612 145 325
1 468 2 104 9 195 15 68 26 121 30 248 33 465 39 403 47 1183 54 104 62 204 65 1287 66 260 96 1599 106 1599 116 1612 118 1612 123 416 126 416 127 1599 131 585 137 1183 142 1395 143 1612 145 325
1 468 9 117 13 507 14 588 17 784 21 784 27 480 38 1340 83 3920 112 1440 116 351 118 351 131 351 137 1521 143 351 145 351
1 478 2 130 9 217 14 40 27 160 30 377 39 377 41 377 44 130 47 1131 65 1131 66 651 87 1491 96 1651 105 160 106 1651 107 1651 116 1131 123 390 126 520 127 1651 131 651 137 1131 143 1131
1 480 3 52 4 403 9 172 30 224 33 420 39 364 47 1456 50 403 65 1456 66 516 106 1209 110 156 116 1456 118 1456 123 156 126 156 127 1209 131 516 137 1456 142 1209 143 1456
1 480 3 56 4 404 6 404 9 176 15 219 17 219 21 219 27 129 39 494 47 1448 59 404 65 1448 83 1095 106 808 112 387 116 1976 118 1976 123 168 126 168 127 1616 131 528 137 1448 143 1976 145 528
1 484 2 52 4 403 9 160 14 16 27 64 30 224 33 420 39 364 47 1404 50 403 54 52 63 1209 65 1456 66 480 106 1209 116 1456 118 1456 123 208 126 208 127 1209 131 480 137 1404 143 1456
1 484 2 52 6 403 9 160 14 16 27 64 30 224 33 420 39 364 47 1404 53 480 54 52 65 1456 66 480 96 1612 106 1209 116 1456 118 1456 123 208 126 208 127 1612 137 1404 142 1209 143 1456
1 484 2 52 9 160 14 16 18 403 27 64 30 224 33 420 39 364 47 1404 53 480 54 52 62 48 65 1456 66 480 96 1612 116 1456 118 1456 123 208 126 208 127 1612 137 1404 142 1161 143 1456
1 484 3 344 9 465 15 129 27 387 32 639 47 885 65 885 66 1395 96 1917 106 1917 112 2556 116 885 117 885 118 885 123 1032 126 1032 127 1917 131 1395 137 885 142 1917 143 885
1 485 3 52 8 231 14 12 27 48 30 356 39 356 41 356 47 1068 53 231 65 1068 66 924 87 1176 96 1224 105 48 106 1224 107 1224 116 1068 123 156 126 156 127 1224 131 693 137 1068 143 1068
1 487 3 47 8 225 15 48 27 63 31 252 39 336 47 1095 53 225 65 1095 66 819 87 1092 96 1236 105 144 106 1236 107 1236 116 1176 118 1176 123 141 126 141 127 1236 131 675 137 1095 143 1176 145 81
1 495 3 36 8 213 15 60 27 56 31 224 33 364 39 420 47 1164 53 213 61 180 65 1164 66 728 96 1272 106 1272 116 1288 118 1288 123 108 126 108 127 1272 131 639 137 1164 142 1272 143 1288 145 124
1 496 2 48 9 160 12 60 14 180 17 304 21 304 39 439 44 48 47 1216 49 192 65 1276 83 1317 96 1216 106 1216 116 1756 118 1756 123 144 127 1216 131 480 137 1456 143 1756 145 480
1 507 3 312 8 585 14 72 21 234 27 288 30 1068 36 1424 39 1068 40 1424 53 585 66 2340 87 414 96 936 105 288 106 936 123 936 126 936 127 936 131 1755
1 556 2 92 9 208 21 469 26 92 30 300 37 400 39 300 44 92 47 1508 65 1508 66 532 69 400 87 1407 96 1876 106 1876 118 1200 123 276 126 368 127 1876 131 624 137 1508 143 1600 145 92
1 560 3 676 9 816 12 156 14 468 17 624 21 507 39 312 58 2028 83 936 96 2028 106 2028 116 1248 118 1248 123 2028 127 2028 131 1248 137 468 143 1248 145 1248
1 585 4 390 8 195 15 16 26 4 30 248 33 465 39 403 47 1560 50 390 53 195 63 1170 65 1560 66 728 106 1170 116 1612 118 1612 127 1170 131 585 137 1560 143 1612 145 52
1 604 3 96 9 247 13 57 14 228 17 400 21 400 39 571 47 1600 49 288 65 1543 83 1713 96 1600 106 1600 116 2284 118 2284 123 288 127 1600 131 741 137 1771 143 2284 145 741
1 624 2 24 8 232 12 68 14 300 17 400 21 400 39 567 44 96 47 1504 56 232 65 1340 83 1701 96 1600 106 1600 116 2268 118 2268 126 96 127 1600 131 928 137 1544 143 2268 145 928
1 624 9 156 12 676 15 820 17 820 21 820 26 712 38 1737 83 4100 112 2848 116 468 118 468 131 468 137 2028 143 468 145 468
1 628 3 344 9 501 15 129 27 387 38 666 47 1353 53 1503 65 1353 66 1503 87 1998 96 2385 105 387 106 2385 107 2385 112 2664 116 1353 118 1353 123 1032 126 1032 127 2385 137 1353 143 1353
1 628 3 395 9 552 15 621 20 762 27 207 44 1185 47 1251 49 1185 65 1251 83 2286 96 1251 105 3048 106 1251 112 621 116 2907 117 2907 118 2907 127 1251 131 1656 137 1251 143 2907 145 1656
1 639 2 8 8 221 14 32 21 424 30 252 37 448 39 252 40 336 44 32 47 1664 53 221 65 1664 66 756 74 448 87 1260 96 1696 105 12 106 1696 126 32 127 1696 131 663 137 1664 143 1344 145 128
1 662 3 136 8 402 15 51 27 153 33 477 38 636 47 1176 53 1608 61 153 65 1176 66 1608 96 1584 106 1584 112 2067 116 1176 118 1176 123 408 126 408 127 1584 137 1176 142 1584 143 1176
1 684 2 4 4 455 8 232 14 16 30 288 33 540 39 468 47 1804 50 455 53 232 54 4 63 1365 65 1808 66 864 106 1365 116 1872 118 1872 123 16 126 16 127 1365 131 696 137 1804 143 1872 145 64
1 684 2 4 6 455 8 232 14 16 30 288 33 540 39 468 47 1804 53 232 54 4 63 1365 65 1808 66 864 96 1820 106 1365 116 1872 118 1872 123 16 126 16 127 1820 131 696 137 1804 143 1872 145 64
1 684 2 4 8 232 14 16 18 455 30 288 33 540 39 468 47 1804 53 232 54 4 65 1808 66 864 96 1820 116 1872 118 1872 123 16 126 16 127 1820 131 696 137 1804 142 1365 143 1872 145 64
1 692 3 559 9 732 14 129 27 516 32 936 47 1131 65 1131 66 2196 96 2808 106 2808 112 3744 116 1131 117 1131 118 1131 123 1677 126 1677 127 2808 131 2196 137 1131 142 2808 143 1131
1 750 2 400 4 724 8 650 15 975 17 543 21 543 27 325 39 650 44 400 49 1600 51 2896 53 650 83 1950 106 2172 116 2600 118 2600 123 1200 131 1950 143 2600 145 2600
1 752 2 752 9 752 14 500 20 2000 27 836 30 1200 39 1200 40 291 44 752 66 1092 87 6000 96 3008 105 2000 106 3008 116 1164 123 2256 126 3008 127 3008 131 2256 143 1164 145 1164
1 771 2 559 9 612 14 172 27 688 32 975 47 689 54 559 65 1248 66 1836 96 2925 106 2925 112 3900 116 1248 117 1248 118 1248 123 2236 126 2236 127 2925 131 1836 137 689 142 2925 143 1248
1 795 2 424 8 689 15 710 20 2130 27 802 30 1278 37 332 39 1278 44 424 53 2756 66 1428 69 332 87 6390 96 1696 105 2130 106 1696 118 996 123 1272 126 1696 127 1696 143 1328 145 1328
1 808 3 299 9 501 31 600 33 975 39 1125 47 2028 50 2925 65 2028 66 1503 96 2925 106 2925 110 897 116 2028 118 2028 123 897 126 897 131 1503 137 2028 142 2925 143 2028
1 832 3 1352 5 3824 6 2868 9 1560 15 1755 17 3107 21 3107 27 585 39 1170 49 4056 83 1755 106 12428 112 1755 116 4680 118 4680 123 4056 131 4680 143 4680 145 4680
1 843 2 88 8 369 15 44 27 132 31 468 39 624 44 352 47 1808 53 369 65 1808 66 1476 87 2028 96 2160 105 132 106 2160 107 2160 116 1808 118 1808 126 352 127 2160 131 1107 137 1808 143 1808
1 843 2 135 8 416 15 624 16 603 21 804 27 208 44 135 47 1573 53 416 65 1573 83 2613 96 2113 106 2113 112 624 116 3237 117 3237 118 3237 123 405 125 540 127 2113 131 1248 137 1573 143 3237 145 1664
1 843 2 135 8 416 15 624 16 603 21 804 27 208 44 135 47 1989 49 540 56 416 65 1573 83 2613 96 1989 106 1989 112 624 116 3237 117 3237 118 3237 123 405 127 1989 131 1664 137 1573 143 3237 145 1664
1 863 2 395 9 512 15 576 20 827 27 192 44 395 47 1521 49 1580 65 1521 83 2481 96 1521 105 3308 106 1521 112 576 116 3057 117 3057 118 3057 123 1185 127 1521 131 1536 137 1521 143 3057 145 1536
1 863 3 160 8 501 15 60 27 180 38 636 47 1608 53 501 62 180 65 1608 66 2004 96 2088 106 2088 112 2544 114 1908 116 1608 118 1608 123 480 126 480 127 2088 131 1503 137 1608 142 1908 143 1608
1 863 3 160 8 501 15 60 27 180 38 636 47 1608 53 501 65 1608 66 2004 87 1908 96 2088 105 180 106 2088 107 2088 112 2544 116 1608 118 1608 123 480 126 480 127 2088 131 1503 137 1608 143 1608
1 871 3 536 8 1005 15 520 17 520 20 2080 26 532 30 1352 37 523 39 1352 53 4020 66 1928 69 523 87 6760 96 1608 106 1608 118 1569 123 1608 126 1608 127 1608 143 2092 145 2092
1 879 2 299 9 444 31 632 33 1027 39 1185 47 1885 50 3081 54 299 65 2184 66 1332 96 3081 106 3081 110 1196 116 2184 118 2184 123 1196 126 1196 131 1332 137 1885 142 3081 143 2184
1 882 2 57 5 765 8 351 30 544 33 1020 39 884 47 2067 53 351 54 57 65 2124 66 1404 106 3060 110 228 116 2124 118 2124 123 228 126 228 127 2295 131 1053 137 2067 142 3060 143 2124
1 884 3 559 9 780 14 129 27 516 38 972 47 1755 65 1755 66 2340 87 2916 96 3432 105 516 106 3432 107 3432 112 3888 116 1755 118 1755 123 1677 126 1677 127 3432 131 2340 137 1755 143 1755
1 884 3 676 9 897 15 828 20 1128 26 207 44 2028 47 1521 49 2028 65 1521 83 3384 96 1521 105 4512 106 1521 112 828 116 4212 117 4212 118 4212 127 1521 131 2691 137 1521 143 4212 145 2691
1 900 3 359 9 584 15 657 16 762 21 1016 27 219 47 2207 49 1077 65 2207 83 3302 96 2207 106 2207 112 657 116 3959 117 3959 118 3959 123 1077 127 2207 131 1752 137 2207 143 3959 145 1752
1 944 3 568 9 804 15 213 27 639 33 999 38 1332 47 1932 61 639 65 1932 66 2412 96 3636 106 3636 112 4329 116 1932 118 1932 123 1704 126 1704 127 3636 131 2412 137 1932 142 3636 143 1932
1 952 3 281 5 1125 9 519 30 800 33 1500 39 1300 47 2532 65 2532 66 1557 106 4500 110 843 116 2532 118 2532 123 843 126 843 127 3375 131 1557 137 2532 142 4500 143 2532
1 963 2 559 9 660 14 172 27 688 38 1011 47 1313 53 1980 54 559 62 516 65 1872 66 1980 72 3033 96 3549 106 3549 112 4044 114 3033 116 1872 118 1872 123 2236 126 2236 127 3549 137 1313 143 1872
1 968 3 1573 9 1815 14 1071 16 1071 26 912 30 1299 39 1299 66 249 87 435 96 4719 106 4719 107 4719 116 5196 118 5196 123 4719 126 4719 127 4719 131 5445 143 5196 145 5196
1 972 2 84 5 724 8 408 15 612 17 724 21 724 27 204 39 951 44 336 47 2172 49 336 53 408 65 2172 83 2853 106 2896 116 3804 118 3804 127 2172 131 1224 137 2172 143 3804 145 1632
1 991 3 488 8 981 13 132 14 1080 20 1308 44 1464 47 1113 49 912 56 981 83 3924 96 1665 105 5232 106 1665 116 3924 117 3924 118 3924 126 552 127 1665 131 3924 137 528 143 3924 145 3924
1 991 3 488 8 981 13 132 14 1080 20 1308 44 1464 47 1113 56 981 83 3924 96 2577 105 5232 106 2577 116 3924 117 3924 118 3924 125 912 126 552 127 2577 131 3924 137 528 143 3924 145 3924
1 997 3 221 8 627 14 51 27 204 33 720 38 960 47 1701 53 627 61 204 65 1701 66 2508 96 2364 106 2364 112 3120 116 1701 118 1701 123 663 126 663 127 2364 131 1881 137 1701 142 2364 143 1701
1 1012 3 59 9 312 12 33 15 84 21 804 27 120 30 432 37 768 39 432 40 576 47 3039 65 3072 66 936 69 768 87 2160 96 3216 105 252 106 3216 123 177 126 177 127 3216 131 936 137 3171 143 3072
1 1024 3 1664 5 4455 9 1920 26 1248 30 3168 33 5940 39 5148 63 17820 66 4512 106 17820 116 1248 118 1248 123 4992 126 4992 127 4992 131 5760 143 1248 145 1248
1 1024 3 1664 5 4455 9 1920 26 1248 30 3168 33 5940 39 5148 66 4512 106 17820 116 1248 118 1248 123 4992 126 4992 127 4992 131 5760 142 17820 143 1248 145 1248
1 1027 2 559 9 676 14 172 27 688 38 1023 44 2236 47 1521 65 1521 66 2028 87 3069 96 3757 105 688 106 3757 107 3757 112 4092 116 1521 118 1521 126 2236 127 3757 131 2028 137 1521 143 1521
1 1027 3 416 8 897 15 1104 20 1140 26 276 47 1833 49 1248 56 897 65 936 83 3420 96 1833 105 4560 106 1833 112 1104 116 4524 117 4524 118 4524 123 1248 127 1833 131 3588 137 936 143 4524 145 3588
1 1056 3 320 9 584 12 219 14 657 16 897 21 1196 44 960 47 1916 65 2135 83 3887 96 2876 106 2876 116 3887 117 3887 118 3887 125 960 127 2876 131 1752 137 2792 143 3887 145 1752
1 1068 2 476 8 832 21 351 26 468 30 624 37 832 39 624 53 832 67 3328 69 832 87 1053 96 1404 102 468 106 1404 118 2496 123 1404 126 1404 127 1404 131 2496 137 468
1 1072 3 308 5 956 9 576 15 648 17 956 21 956 27 216 39 1149 47 2868 49 924 65 2868 83 2799 106 3824 112 648 116 4596 118 4596 123 924 127 2868 131 1728 137 2868 143 4596 145 1728
1 1072 3 308 7 956 9 576 15 648 17 956 21 956 27 216 39 1149 47 2868 49 924 65 2868 83 3447 96 2868 106 3824 116 4596 118 4596 123 924 127 2868 131 1728 137 2868 143 4596 145 1728
1 1072 3 1742 9 2010 15 990 17 990 20 3960 26 1554 30 2574 37 1131 39 2574 66 1506 69 1131 87 12870 96 5226 106 5226 118 3393 123 5226 126 5226 127 5226 131 6030 143 4524 145 4524
1 1080 2 104 4 897 9 348 15 52 27 156 30 504 33 945 39 819 47 3172 50 897 54 104 63 2691 65 3276 66 1044 106 2691 116 3276 118 3276 123 416 126 416 127 2691 131 1044 137 3172 143 3276
1 1080 2 104 9 348 15 52 27 156 30 504 33 945 39 819 47 3172 53 1044 54 104 65 3276 66 1044 72 753 96 3588 106 3588 116 3276 118 3276 123 416 126 416 127 3588 137 3172 142 2835 143 3276
1 1236 2 143 8 555 14 44 27 176 31 687 39 916 44 572 47 2581 53 555 65 2581 66 2220 87 2977 96 3153 105 176 106 3153 107 3153 116 2581 118 2581 126 572 127 3153 131 1665 137 2581 143 2581
1 1261 3 776 8 1455 15 1380 19 4140 27 1236 30 2208 33 4140 39 3588 53 1455 62 4140 66 2916 96 2328 116 2904 118 2904 123 2328 126 2328 127 2328 131 4365 142 12420 143 2904 145 2904
1 1284 3 628 9 949 15 876 16 1128 21 1504 26 219 47 2917 49 1884 65 2917 83 4888 96 2917 106 2917 112 876 116 5764 117 5764 118 5764 123 1884 127 2917 131 2847 137 2917 143 5764 145 2847
1 1291 2 471 9 676 15 624 16 939 21 1252 26 156 44 471 47 2665 49 1884 65 2665 83 4069 96 2665 106 2665 112 624 116 4693 117 4693 118 4693 123 1413 127 2665 131 2028 137 2665 143 4693 145 2028
1 1296 2 1296 9 1296 14 1125 19 3375 27 1353 30 1600 33 3000 39 2600 53 3888 54 1296 61 1125 62 3375 65 1296 66 741 96 5184 116 4443 118 4443 123 5184 126 5184 127 5184 142 10125 143 4443 145 3147
1 1324 3 923 9 1254 14 213 27 852 33 1458 38 1944 47 2457 61 852 65 2457 66 3762 96 5226 106 5226 112 6318 116 2457 118 2457 123 2769 126 2769 127 5226 131 3762 137 2457 142 5226 143 2457
1 1352 3 832 5 4005 8 1560 14 192 27 768 30 2848 33 5340 39 4628 53 1560 66 6240 106 16020 123 2496 126 2496 127 2496 131 4680 142 16020
1 1352 3 832 5 4197 8 1560 14 192 27 768 30 2848 33 5340 39 4628 53 1560 61 768 63 16788 66 6240 106 16788 123 2496 126 2496 127 2496 131 4680
1 1404 3 864 8 1620 14 1035 19 3105 27 519 30 1472 33 2760 39 2392 53 1620 61 1035 62 3105 66 2859 96 2592 116 3621 118 3621 123 2592 126 2592 127 2592 131 4860 142 9315 143 3621 145 3621
1 1424 2 768 9 932 15 624 16 468 21 1301 26 924 30 1232 39 1232 44 768 47 2132 65 2132 87 2031 96 5204 106 5204 116 4928 118 4928 123 2304 126 3072 127 5204 131 2796 137 2132 143 4928 145 2796
1 1439 2 507 9 740 14 156 27 624 31 1023 39 1364 44 2028 47 3029 65 3029 66 2220 87 4433 96 5057 105 624 106 5057 107 5057 116 3029 118 3029 126 2028 127 5057 131 2220 137 3029 143 3029
1 1439 3 352 8 949 15 1168 16 1140 21 1520 26 292 47 3261 49 1056 56 949 65 2312 83 4940 96 3261 106 3261 112 1168 116 6108 117 6108 118 6108 123 1056 127 3261 131 3796 137 2312 143 6108 145 3796
1 1455 2 776 8 1261 15 1420 19 4260 27 1508 30 2272 33 4260 39 3692 53 1261 54 776 62 4260 65 776 66 2292 96 3104 116 3528 118 3528 123 3104 126 3104 127 3104 131 3783 142 12780 143 3528 145 2752
1 1456 3 1352 9 1716 13 507 26 1521 33 2592 38 3456 47 507 66 5148 96 4563 106 4563 112 11232 123 4056 126 4056 127 4563 131 5148 137 2028 142 4563
1 1485 2 156 8 651 14 48 27 192 30 1060 39 1060 41 1060 44 156 47 3180 53 651 65 3180 66 2604 87 3612 96 3804 105 192 106 3804 107 3804 116 3180 123 468 126 624 127 3804 131 1953 137 3180 143 3180
1 1485 2 168 5 1040 8 663 15 816 17 1040 21 1040 26 204 39 1443 44 168 47 3120 49 672 53 663 65 3120 83 3513 106 4160 112 816 116 5772 118 5772 123 504 127 3120 131 1989 137 3120 143 5772 145 2652
1 1516 2 156 4 1261 9 496 30 704 33 1320 39 1144 47 4420 50 1261 54 156 65 4576 66 1488 106 3783 110 624 116 4576 118 4576 123 624 126 624 127 3783 131 1488 137 4420 142 3783 143 4576
1 1578 2 430 9 717 14 204 26 379 30 824 33 1545 39 1339 47 3731 53 2151 54 430 61 816 65 4161 66 956 96 5451 106 5451 116 5356 118 5356 123 1720 126 1720 127 5451 137 3731 142 5451 143 5356 145 1195
1 1578 2 430 9 717 14 204 26 379 30 824 33 1545 39 1339 47 3731 54 430 62 816 65 4161 66 956 71 204 96 5451 106 5451 116 5356 118 5356 123 1720 126 1720 127 5451 131 2151 137 3731 142 4635 143 5356 145 1195
1 1616 3 208 4 1365 9 612 26 156 30 768 33 1440 39 1248 47 4836 50 1365 63 4095 65 4836 66 1680 106 4095 116 4992 118 4992 123 624 126 624 127 4095 131 1836 137 4836 143 4992 145 156
1 1616 3 208 4 1365 9 612 26 156 30 768 33 1440 39 1248 47 4836 50 1365 65 4836 66 1680 106 4095 116 4992 118 4992 123 624 126 624 127 4095 131 1836 137 4836 142 4095 143 4992 145 156
1 1616 3 532 5 1396 9 936 15 864 17 1396 21 1396 26 216 39 1749 47 4188 49 1596 65 4188 83 4383 106 5584 112 864 116 6996 118 6996 123 1596 127 4188 131 2808 137 4188 143 6996 145 2808
1 1640 2 168 4 1364 6 1364 9 536 15 687 17 687 21 687 27 453 39 1598 44 168 47 4784 59 1364 65 4784 83 3435 106 2728 112 1359 116 6392 118 6392 123 504 126 672 127 5456 131 1608 137 4784 143 6392 145 1608
1 1728 3 176 9 608 12 228 14 684 17 1088 21 1088 39 1601 47 4352 49 528 65 4580 83 4803 96 4352 106 4352 116 6404 118 6404 123 528 127 4352 131 1824 137 5264 143 6404 145 1824
1 1755 2 936 8 1521 14 288 21 936 27 1152 30 3180 36 4240 39 3180 40 4240 44 936 53 1521 66 6084 87 1656 96 3744 105 1152 106 3744 123 2808 126 3744 127 3744 131 4563
1 1852 3 980 9 1443 13 1353 14 2352 21 1764 27 1020 49 2940 51 7056 83 4329 96 7056 105 5292 106 7056 116 4329 117 4329 118 4329 123 2940 131 4329 137 4059 143 4329 145 4329
1 1976 3 2197 9 2691 12 507 26 2028 33 3735 38 4980 65 507 66 8073 96 6591 106 6591 112 16185 116 507 118 507 123 6591 126 6591 127 6591 131 8073 137 2028 142 6591 143 507
1 1996 2 288 9 715 13 165 14 660 17 1264 21 1264 39 1759 44 1152 47 5056 49 1152 65 4891 83 5277 96 5056 106 5056 116 7036 118 7036 127 5056 131 2145 137 5551 143 7036 145 2145
1 2032 3 368 9 876 21 1743 26 276 30 1152 37 1536 39 1152 47 5868 65 5868 66 2352 69 1536 87 5229 96 6972 106 6972 118 4608 123 1104 126 1104 127 6972 131 2628 137 5868 143 6144 145 276
1 2048 3 3328 7 11601 9 3840 15 1248 27 3744 30 7584 33 14220 39 12324 63 42660 66 11520 96 9984 106 42660 123 9984 126 9984 127 9984 131 11520 141 3744
1 2259 8 753 12 2008 14 2232 17 2976 21 2976 26 948 38 4960 56 753 83 14880 112 4960 116 3012 118 3012 131 3012 137 6024 143 3012 144 1168 145 1844
1 2295 2 1224 8 1989 15 1520 20 4560 26 1604 30 2736 37 1541 39 2736 44 1224 53 7956 66 1792 69 1541 87 13680 96 4896 105 4560 106 4896 118 4623 123 3672 126 4896 127 4896 143 6164 145 6164
1 2298 2 598 9 1023 15 299 27 897 31 1440 33 2340 39 2700 47 5525 53 3069 54 598 61 897 65 6123 66 3069 96 7917 106 7917 116 6123 118 6123 123 2392 126 2392 127 7917 137 5525 142 7917 143 6123
1 2436 2 995 8 1807 12 832 15 676 26 1300 44 2028 56 1807 64 7228 83 2028 96 2028 105 2028 106 2028 107 2028 112 5200 116 7228 117 7228 118 7228 126 2028 127 2028 137 1521 143 7228
1 2444 3 1504 8 2820 14 1380 20 5520 27 1044 30 3312 39 3312 40 1119 53 2820 66 6804 87 16560 96 4512 105 5520 106 4512 116 4476 123 4512 126 4512 127 4512 131 8460 143 4476 145 4476
1 2665 3 1352 8 2691 12 312 26 1248 33 3636 38 4848 53 2691 65 312 66 10764 96 4056 106 4056 112 15756 116 312 118 312 123 4056 126 4056 127 4056 131 8073 137 1248 142 4056 143 312
1 2684 3 13 9 684 12 2899 14 3348 17 4464 21 4464 27 1796 38 7440 83 22320 96 39 106 39 112 7440 116 2052 118 2052 123 39 126 39 127 39 131 2052 137 8697 143 2052 144 2052
1 2764 3 1196 9 1887 26 897 31 2088 33 3393 39 3915 47 6591 65 6591 66 4764 96 10179 106 10179 116 7488 118 7488 123 3588 126 3588 127 10179 131 5661 137 6591 142 10179 143 7488 145 897
1 2820 2 1504 8 2444 14 1420 20 5680 27 1532 30 3408 39 3408 40 1037 44 1504 53 9776 66 5628 87 17040 96 6016 105 5680 106 6016 116 4148 123 4512 126 6016 127 6016 143 4148 145 4148
1 2912 3 1792 8 3360 12 840 15 6615 17 3603 21 3603 27 3045 49 5376 51 14412 56 840 83 13440 96 14412 106 14412 116 13440 117 13440 118 13440 123 5376 131 13440 132 2520 143 13440 145 13440
1 2936 2 980 9 1469 13 2119 14 3136 21 2352 27 1780 44 980 49 3920 51 9408 96 9408 105 7056 106 9408 112 4407 116 4407 117 4407 118 4407 123 2940 131 4407 137 6357 143 4407 145 4407
1 2943 2 12 8 993 14 48 21 1959 30 1260 37 2240 39 1260 40 1680 44 12 47 7788 53 993 65 7788 66 3780 69 1260 87 5877 96 7836 106 7836 123 36 126 48 127 7836 131 2979 137 7788 143 7980 145 192
1 3012 9 753 12 3263 14 3249 17 4332 21 4332 26 1635 38 7220 83 21660 112 7220 116 2259 118 2259 131 2259 137 9789 143 2259 144 680 145 1579
1 3087 2 843 5 3555 9 1404 30 2528 33 4740 39 4108 47 7293 54 843 65 8136 66 4212 106 14220 110 3372 116 8136 118 8136 123 3372 126 3372 127 10665 131 4212 137 7293 142 14220 143 8136
1 3106 2 1846 9 2161 14 568 27 2272 33 3069 38 4092 47 4095 54 1846 61 2272 65 5941 66 6483 96 11479 106 11479 112 13299 116 5941 118 5941 123 7384 126 7384 127 11479 131 6483 137 4095 142 11479 143 5941
1 3107 3 1912 8 3585 14 1560 20 6240 26 1044 30 3744 37 1821 39 3744 53 3585 66 7056 69 1821 87 18720 96 5736 105 6240 106 5736 118 5463 123 5736 126 5736 127 5736 131 10755 143 7284 145 7284
1 3232 3 5252 9 6060 14 1980 17 2640 20 10560 26 3444 30 6864 37 2841 39 6864 66 6816 69 2841 87 34320 96 15756 106 15756 118 8523 123 15756 126 15756 127 15756 131 18180 143 11364 145 11364
1 3425 2 1077 9 1664 15 1872 16 2481 21 3308 27 624 44 1077 47 7631 49 4308 65 7631 83 10751 96 7631 106 7631 112 1872 116 12623 117 12623 118 12623 123 3231 127 7631 131 4992 137 7631 143 12623 145 4992
1 3456 3 5616 9 6480 14 4365 19 13095 27 4161 30 6208 33 11640 39 10088 61 4365 62 13095 66 6141 96 16848 116 13299 118 13299 123 16848 126 16848 127 16848 131 19440 142 39285 143 13299 145 13299
1 3585 2 1912 8 3107 14 1520 20 6080 26 1532 30 3648 37 1903 39 3648 44 1912 53 12428 66 4816 69 1903 87 18240 96 7648 105 6080 106 7648 118 5709 123 5736 126 7648 127 7648 143 7612 145 7612
1 3756 2 924 5 3068 9 1632 15 1836 17 3068 21 3068 27 612 39 3525 44 3696 47 9204 49 3696 65 9204 83 8739 106 12272 112 1836 116 14100 118 14100 127 9204 131 4896 137 9204 143 14100 145 4896
1 3831 2 884 8 2161 14 272 27 1088 33 2748 38 3664 47 5796 53 2161 54 884 61 1088 65 6680 66 8644 96 9332 106 9332 112 11908 116 6680 118 6680 123 3536 126 3536 127 9332 131 6483 137 5796 142 9332 143 6680
1 4048 3 416 6 3393 9 1428 15 156 27 468 30 1896 33 3555 39 3081 47 12324 63 10179 65 12324 66 4284 96 13572 106 10179 116 12324 118 12324 123 1248 126 1248 127 13572 131 4284 137 12324 143 12324
1 4048 3 416 9 1428 15 156 18 3393 27 468 30 1896 33 3555 39 3081 47 12324 62 468 65 12324 66 4284 96 13572 116 12324 118 12324 123 1248 126 1248 127 13572 131 4284 137 12324 142 9711 143 12324
1 4048 3 416 9 1428 15 156 27 468 30 1896 33 3555 39 3081 47 12324 65 12324 66 4284 72 2907 96 13572 106 13572 116 12324 118 12324 123 1248 126 1248 127 13572 131 4284 137 12324 142 10665 143 12324
1 4107 2 728 8 2097 14 224 27 896 33 2556 38 3408 47 7312 53 2097 54 728 65 8040 66 8388 72 2556 96 10224 106 10224 112 11076 116 8040 118 8040 123 2912 126 2912 127 10224 131 6291 137 7312 142 7668 143 8040
1 4124 2 780 9 1616 27 1040 31 1992 33 3237 39 3735 47 10868 53 4848 54 780 65 11648 66 4848 81 1040 96 13988 106 13988 107 4277 113 3237 116 11648 118 11648 123 3120 126 3120 127 13988 137 10868 142 9711 143 11648
1 4680 2 2496 5 11925 8 4056 14 768 27 3072 30 8480 33 15900 39 13780 53 4056 54 2496 65 2496 66 16224 106 47700 116 2496 118 2496 123 9984 126 9984 127 9984 131 12168 142 47700 143 2496
1 4680 2 2496 7 12693 8 4056 14 768 27 3072 30 8480 33 15900 39 13780 53 4056 54 2496 61 768 63 48468 65 2496 66 16224 96 9984 106 48468 116 2496 118 2496 123 9984 126 9984 127 9984 131 12168 141 2304 143 2496
1 4860 2 2592 8 4212 14 3195 19 9585 27 2391 30 4544 33 8520 39 7384 53 4212 54 2592 61 3195 62 9585 65 2592 66 6459 96 10368 116 12981 118 12981 123 10368 126 10368 127 10368 131 12636 142 28755 143 12981 145 10389
1 4992 3 8112 9 9360 14 4365 19 17460 27 6657 30 12416 33 23280 39 20176 50 24336 60 4365 66 17277 96 24336 116 10803 118 10803 123 24336 126 24336 131 28080 140 13095 142 69840 143 10803 145 10803
1 5820 2 1596 5 4576 9 2652 15 2448 17 4576 21 4576 26 612 39 5421 44 1596 47 13728 49 6384 65 13728 83 13815 106 18304 112 2448 116 21684 118 21684 123 4788 127 13728 131 7956 137 13728 143 21684 145 7956
1 6016 3 9776 9 11280 14 5820 20 23280 27 7836 30 13968 37 3861 39 13968 66 18396 69 3861 87 69840 96 29328 105 23280 106 29328 118 11583 123 29328 126 29328 127 29328 131 33840 143 15444 145 15444
1 7228 3 1664 9 3471 15 1140 26 1533 30 3864 33 7245 39 6279 47 20163 61 3420 65 20163 66 5460 96 25155 106 25155 116 25116 118 25116 123 4992 126 4992 127 25155 131 10413 137 20163 142 25155 143 25116 145 4953
1 7228 3 1664 9 3471 15 1140 26 1533 30 3864 33 7245 39 6279 47 20163 62 3420 65 20163 66 5460 96 25155 106 25155 116 25116 118 25116 123 4992 126 4992 127 25155 131 10413 137 20163 142 21735 143 25116 145 4953
1 7872 2 236 8 2860 13 880 14 3520 17 5008 21 5008 39 6933 44 236 47 20032 49 944 56 2860 65 16292 83 20799 96 20032 106 20032 116 27732 118 27732 123 708 127 20032 131 11440 137 19812 143 27732 145 11440
1 8084 3 2392 9 4413 15 897 27 2691 31 5328 33 8658 39 9990 47 21489 61 2691 65 21489 66 13239 96 28665 106 28665 116 21489 118 21489 123 7176 126 7176 127 28665 131 13239 137 21489 142 28665 143 21489
1 8475 2 39 9 2148 12 9139 14 10557 17 14076 21 14076 27 5672 38 23460 44 39 83 70380 96 156 106 156 112 23460 116 6444 118 6444 123 117 126 156 127 156 131 6444 137 27417 143 6444 144 6444
1 8800 3 356 9 2556 13 396 15 777 21 6942 27 1143 30 3699 37 6576 39 3699 40 4932 47 26700 65 26304 66 7668 69 6576 87 18495 96 27768 105 2331 106 27768 123 1068 126 1068 127 27768 131 7668 137 27888 143 26304
1 9172 2 884 9 2956 15 973 21 7618 27 1503 30 3987 37 7088 39 3987 40 5316 44 884 47 26936 65 26936 66 7452 69 7088 87 19935 96 30472 105 2919 106 30472 123 2652 126 3536 127 30472 131 8868 137 26936 143 28352 145 1416
1 10844 3 1792 4 7920 9 4503 15 4155 17 5940 21 5940 26 1044 39 11292 47 31659 49 5355 59 7920 65 31659 83 29700 106 23760 112 4176 116 45168 118 45168 123 5376 126 21 127 31680 131 13509 137 31659 143 45168 145 13509
1 11572 3 3887 9 6780 14 897 27 3588 31 7776 33 12636 39 14580 47 29835 61 3588 65 29835 66 20340 96 41496 106 41496 116 29835 118 29835 123 11661 126 11661 127 41496 131 20340 137 29835 142 41496 143 29835
1 12851 2 3887 9 6128 14 1196 27 4784 31 8184 33 13299 39 15345 47 29133 53 18384 54 3887 61 4784 65 33020 66 18384 96 44681 106 44681 116 33020 118 33020 123 15548 126 15548 127 44681 137 29133 142 44681 143 33020
1 26308 2 3780 4 18304 9 9412 15 8688 17 13728 21 13728 26 2172 39 25363 44 3780 47 73216 49 15120 59 18304 65 73216 83 68640 106 54912 112 7449 116 101452 118 101452 123 11340 127 73216 131 28236 137 73216 143 101452 145 28236
1 33919 3 1652 8 13509 15 16284 17 16452 18 21936 21 16452 26 5184 39 34332 44 4956 47 83292 49 504 53 13509 65 83292 83 82260 96 87744 112 20736 116 137328 118 137328 126 4452 127 87744 131 40527 137 83292 143 137328 145 54036
1 36669 2 1652 4 23424 8 13875 15 16756 17 17568 21 17568 26 5232 39 36256 44 1652 47 89524 49 2436 53 13875 59 23424 65 89524 83 87840 106 70272 112 20928 116 145024 118 145024 123 4956 126 4172 127 93696 131 41625 137 89524 143 145024 145 55500
1 38676 3 5599 9 15268 14 3108 21 32824 27 4563 30 17208 37 30592 39 17208 40 22944 47 114499 65 114499 66 37935 69 30592 87 86040 96 131296 105 12432 106 131296 123 16797 126 16797 127 131296 131 45804 137 114499 143 122368 145 7869
1 50725 3 812 4 31824 8 17991 13 1484 15 23056 17 23868 21 23868 26 7248 39 49444 47 127296 49 2436 53 17991 59 31824 65 125812 83 119340 106 95472 112 28992 116 197776 118 197776 123 2436 127 127296 131 53973 137 131748 143 197776 145 71964
1 122749 2 16797 9 43285 14 11676 21 102883 27 18504 30 52389 37 93136 39 52389 40 69852 44 16797 47 344344 65 344344 66 101655 69 93136 87 261945 96 411532 105 46704 106 411532 123 50391 126 67188 127 411532 131 129855 137 344344 143 372544 145 28200
2 1 8 1 46 4 86 3 88 1 96 4 102 1 106 4 109 3 114 4 115 1 116 1 117 1 118 1 122 1 127 4 131 3 142 4
2 3 8 2 15 3 17 3 21 3 27 1 39 2 44 3 53 8 58 12 83 3 96 12 106 12 112 3 116 8 118 8 123 9 127 12 143 8 145 8
2 4 4 3 8 5 27 4 30 4 33 3 39 5 50 3 53 20 68 20 106 9 116 20 118 20 123 12 126 12 127 9 142 9 143 20
2 5 12 1 15 5 21 5 26 2 44 20 55 20 65 17 66 2 83 20 96 20 98 15 105 15 106 20 112 10 116 30 117 30 118 30 127 20 131 15 143 30 145 13
2 12 9 9 27 16 30 16 33 21 39 23 53 80 54 12 65 12 68 80 81 16 96 48 106 48 107 16 116 92 118 92 120 53 123 48 126 48 127 48 142 32 143 92
2 16 8 13 15 16 17 16 21 16 26 4 39 13 44 64 53 13 58 64 83 23 96 64 106 64 112 16 116 52 118 52 127 64 131 39 143 52 145 52
2 52 12 24 15 45 27 39 39 39 46 208 47 60 54 52 57 156 87 156 96 268 98 156 105 112 106 268 107 268 112 117 116 156 118 156 127 268 131 156 143 156
2 116 15 17 27 78 39 87 44 464 47 348 49 220 57 348 87 321 96 592 98 348 105 271 106 592 107 592 112 234 116 348 118 348 126 244 127 592 131 348 143 348 163 27
3 1 48 4 66 4 96 4 98 4 106 4 112 4 114 4 121 1 123 4 131 4 142 4
3 3 14 1 27 3 68 12 87 9 96 9 98 12 102 4 105 4 106 9 107 13 112 9 116 12 117 12 118 12 122 4 123 9 126 9 127 9 131 12 143 12 163 3
3 25 12 2 15 11 27 25 39 25 47 92 49 17 57 100 87 100 96 150 98 100 105 50 106 150 107 150 112 75 116 100 118 100 123 75 126 58 127 150 131 100 143 100
3 200 12 2 15 150 21 150 26 39 44 600 55 600 65 594 66 319 83 600 96 600 98 800 105 450 106 600 112 475 116 1075 117 1075 118 1075 127 600 131 800 143 1075 145 481
4 1 6 3 15 2 49 2 50 1 80 6 85 6 91 6 98 6 109 6 115 6 116 6 117 6 118 6 123 6 126 4 127 3 131 6 141 8
4 2 7 18 15 13 18 6 32 6 49 13 50 2 80 21 89 21 91 21 98 21 109 21 115 39 116 39 117 39 118 39 123 21 126 8 127 6 131 21 141 52 142 18 161 39
4 3 6 5 14 3 18 1 32 1 50 3 80 9 85 12 89 4 91 16 98 16 109 16 115 12 116 12 117 12 118 12 123 16 126 12 127 9 131 16 141 9 142 3
4 4 7 3 9 4 19 5 32 5 58 16 60 5 85 12 91 16 104 20 109 12 115 20 116 20 117 15 118 20 123 16 127 16 128 4 131 12 142 20 150 5 161 8
4 4 7 4 9 4 18 4 32 3 50 4 58 14 80 2 85 14 91 16 104 14 109 12 115 14 116 14 117 11 118 14 123 16 126 2 127 12 131 12 142 12 150 3
4 4 7 21 14 12 33 11 50 4 71 11 80 4 85 48 89 33 91 16 98 16 106 33 109 81 115 48 116 48 117 48 118 48 123 16 126 16 127 12 131 16 141 47 142 33
4 4 7 72 15 50 33 21 49 71 50 4 61 21 80 66 85 87 91 87 98 87 106 84 109 87 115 150 116 150 117 150 118 150 123 87 126 16 127 12 131 87 141 200 142 84 161 63
4 4 9 3 18 3 32 3 85 9 88 12 91 12 109 9 115 12 116 9 117 9 118 9 123 12 126 12 127 12 131 9 142 9 152 3 161 3
4 4 14 1 33 4 48 16 71 1 85 3 91 16 98 16 106 12 109 16 115 4 116 4 117 4 118 4 123 16 128 4 131 16 142 12 165 12
4 4 32 3 48 16 85 4 89 12 91 16 98 16 104 4 106 9 109 16 115 4 116 4 117 4 118 4 123 16 128 4 131 16 142 9
4 7 6 9 33 4 48 28 85 15 89 12 91 28 98 28 104 15 106 12 109 28 115 16 116 16 117 16 118 16 123 28 128 7 131 28 141 8 142 12
4 7 9 7 33 3 48 28 64 5 85 7 89 9 91 28 104 7 106 9 109 16 115 7 116 12 117 12 118 12 123 28 128 7 131 16 142 9 143 5
4 8 7 20 14 13 18 11 32 11 50 8 80 19 89 32 91 32 98 32 109 32 115 52 116 52 117 52 118 52 123 32 126 32 127 24 131 32 141 39 142 33 161 52
4 11 6 21 14 12 33 4 50 11 71 4 80 32 85 32 89 12 91 44 98 44 106 12 109 44 115 48 116 48 117 48 118 48 123 44 126 44 127 33 131 44 141 40 142 12 161 16
4 12 7 16 9 12 33 13 48 48 61 13 85 25 91 48 104 25 106 52 109 36 115 25 116 25 117 25 118 25 123 48 128 12 131 36 142 52 165 11
4 12 7 16 33 13 48 48 53 48 61 13 85 25 89 23 91 48 98 48 104 25 106 52 109 48 115 25 116 25 117 25 118 25 123 48 128 12 142 52
4 12 7 63 14 36 19 33 32 44 50 12 53 272 60 33 80 12 85 144 89 176 91 48 98 48 109 320 115 144 116 144 117 144 118 144 120 272 123 48 126 48 127 36 131 48 141 108 142 132
4 15 6 13 9 15 18 8 32 6 50 15 58 42 80 18 85 42 89 3 91 60 104 42 109 45 115 42 116 42 117 36 118 42 123 60 126 18 127 45 131 45 142 24 150 6
4 21 6 31 8 28 18 8 32 8 56 28 64 11 80 56 85 69 89 32 91 84 104 69 109 101 115 69 116 80 117 80 118 80 123 84 124 28 126 56 127 84 128 21 131 101 141 48 142 24 143 11
4 23 6 41 14 24 33 7 50 23 61 7 80 68 85 92 91 92 98 92 106 28 109 92 115 96 116 96 117 96 118 96 123 92 126 92 127 69 131 92 141 72 142 28 161 4
4 28 6 33 32 16 48 112 85 48 89 64 91 112 98 112 104 48 106 48 109 112 115 48 116 48 117 48 118 48 123 112 128 28 131 112 141 20 142 48
4 33 6 63 14 36 19 12 32 16 50 33 60 12 80 96 85 144 89 64 91 208 98 208 109 208 115 144 116 144 117 144 118 144 123 208 126 132 127 99 131 208 141 108 142 48
4 36 7 189 9 320 14 108 19 99 32 132 50 36 60 99 80 36 85 432 89 528 91 1280 109 960 115 432 116 432 117 432 118 432 123 1280 126 144 127 108 131 960 141 324 142 396
4 48 7 164 14 100 33 77 50 48 61 77 80 92 85 192 91 192 98 192 106 308 109 192 115 400 116 400 117 400 118 400 123 192 126 192 127 144 131 192 141 300 142 308 161 208
4 52 6 60 9 39 19 32 32 32 58 142 60 32 80 14 85 117 91 156 104 142 109 117 115 142 116 142 117 110 118 142 123 156 126 14 127 156 131 117 142 128 150 32 161 25
4 52 6 60 9 39 19 32 32 34 85 117 88 136 91 156 109 117 115 136 116 136 117 122 118 136 123 156 125 20 126 136 127 156 131 117 139 20 140 20 142 116 150 14 161 19
4 64 7 120 9 63 19 104 32 78 85 189 88 252 91 252 104 60 109 189 115 312 116 312 117 234 118 312 123 252 126 252 127 252 128 60 131 189 142 312 150 78 161 123
4 76 6 96 8 107 18 33 32 33 52 107 80 197 85 189 89 132 91 304 104 189 109 321 115 296 116 296 117 296 118 296 123 304 124 107 126 197 127 304 128 76 131 321 134 107 141 113 142 99
4 92 6 144 9 92 14 100 33 33 61 33 80 268 85 400 91 368 106 132 109 276 115 400 116 400 117 400 118 400 123 368 126 368 127 368 128 92 131 276 141 208 142 132
4 120 6 160 8 160 18 50 33 47 52 160 80 311 85 339 89 141 91 480 104 330 109 480 115 499 116 499 117 499 118 499 123 480 124 160 126 320 127 480 128 120 131 480 134 160 141 210 142 150 151 9
4 199 6 345 8 316 19 84 32 112 49 84 50 199 52 316 60 84 80 480 85 500 89 448 91 880 104 500 109 948 115 816 116 816 117 816 118 816 123 880 124 316 126 480 127 597 131 948 134 316 141 500 142 336
5 1 7 5 14 3 19 3 32 4 60 3 89 3 91 3 98 3 109 3 115 12 116 12 117 12 118 12 123 3 126 3 127 3 131 3 141 9 142 12 161 12
5 1 7 5 14 3 33 3 53 21 71 3 85 12 89 9 91 3 98 3 106 9 109 21 115 12 116 12 117 12 118 12 120 18 123 3 126 3 127 3 141 12 142 9
5 1 7 8 15 6 18 3 32 3 49 6 80 9 89 9 91 9 98 9 109 9 115 18 116 18 117 18 118 18 123 9 126 3 127 3 131 9 141 24 142 9 161 18
5 2 7 4 14 3 18 3 32 3 80 3 89 6 91 6 98 6 109 6 115 12 116 12 117 12 118 12 123 6 126 6 127 6 131 6 141 9 142 9 161 12
5 4 6 4 9 3 19 4 32 3 64 9 85 9 88 12 91 12 109 9 115 12 116 12 117 9 118 12 123 12 126 12 127 12 142 12 150 3 161 3
5 4 7 12 9 3 14 8 33 7 61 7 80 4 85 9 91 12 106 28 109 9 115 32 116 32 117 32 118 32 123 12 126 12 127 12 131 9 141 24 142 28 161 23
5 4 7 12 14 8 33 7 53 12 61 7 80 4 85 32 91 12 98 12 106 28 109 12 115 32 116 32 117 32 118 32 123 12 126 12 127 12 141 24 142 28
5 4 7 20 9 3 14 12 33 12 71 12 85 9 91 12 106 36 109 9 115 48 116 48 117 48 118 48 123 12 126 12 127 12 131 9 141 48 142 36 161 39
5 4 7 68 15 48 33 21 49 69 53 81 61 21 80 60 85 144 91 81 98 81 106 84 109 81 115 144 116 144 117 144 118 144 123 81 126 12 127 12 141 192 142 84
5 6 6 8 14 6 18 4 32 3 80 12 85 6 89 12 91 18 98 18 109 18 115 24 116 24 117 21 118 24 123 18 126 18 127 18 131 18 141 18 142 12 150 3 161 18
5 6 6 18 15 13 19 2 32 2 49 15 60 2 80 31 85 25 89 8 91 33 98 33 109 33 115 39 116 39 117 37 118 39 123 33 126 18 127 18 131 33 141 52 142 8 150 2 161 14
5 6 7 6 9 13 32 10 58 18 64 12 89 40 91 52 104 18 106 30 109 40 115 18 116 30 117 30 118 30 120 13 123 18 127 18 131 40 142 30 143 12 161 18
5 8 7 13 9 6 19 15 32 15 64 18 88 60 91 24 102 36 104 15 115 39 116 57 117 45 118 57 122 36 123 24 126 24 127 24 140 15 142 60 143 18 150 15 153 3 161 39
5 12 6 32 15 24 18 4 32 3 49 24 80 60 85 48 89 12 91 60 98 60 109 60 115 72 116 72 117 69 118 72 123 60 126 36 127 36 131 60 141 96 142 12 150 3 161 24
5 16 7 272 9 81 15 192 33 84 49 276 61 84 80 240 85 576 91 324 106 336 109 243 115 576 116 576 117 576 118 576 123 324 126 48 127 48 131 243 141 768 142 336
5 19 6 20 8 31 18 14 32 14 52 31 80 26 85 37 89 56 91 57 104 37 109 93 115 68 116 68 117 68 118 68 123 57 124 31 126 26 127 57 131 93 134 31 141 37 142 42
5 21 6 20 8 27 18 16 33 12 52 27 80 24 85 45 89 36 91 63 104 33 109 81 115 72 116 72 117 72 118 72 123 63 124 27 126 36 127 63 131 81 134 27 141 33 142 48 151 12
5 24 6 72 9 33 15 52 33 8 49 60 71 8 80 124 85 108 89 24 91 132 106 24 109 132 115 156 116 156 117 156 118 156 120 33 123 132 126 72 127 72 131 132 141 216 142 24 161 48
5 24 6 72 9 35 15 52 19 8 33 8 49 68 60 8 61 8 80 124 85 156 91 140 109 105 115 156 116 156 117 156 118 156 123 140 126 72 127 72 131 105 141 208 142 32
5 33 6 60 14 39 19 24 32 32 60 24 80 60 85 99 91 99 98 99 109 99 115 156 116 156 117 156 118 156 123 99 126 99 127 99 131 99 141 117 142 96 161 57
5 34 6 94 15 65 19 14 33 14 49 79 53 181 60 14 80 153 85 209 91 181 98 181 109 181 115 209 116 209 117 209 118 209 123 181 126 102 127 102 141 260 142 56 151 14
5 44 6 80 9 33 14 52 33 32 71 32 80 80 85 208 89 96 91 132 106 96 109 304 115 208 116 208 117 208 118 208 120 33 123 132 126 132 127 132 131 304 141 188 142 96
5 48 6 128 9 63 15 96 18 16 33 12 49 108 61 12 64 189 80 240 85 189 91 252 109 189 115 288 116 288 117 288 118 288 123 252 126 144 127 144 141 384 142 48 161 99
5 52 7 32 9 39 18 60 32 39 85 117 88 156 91 156 109 117 115 156 116 156 117 117 118 156 123 156 126 156 127 156 131 117 142 156 150 39 161 39
5 60 6 32 9 39 18 52 32 39 85 117 88 156 91 156 109 117 115 156 116 156 117 117 118 156 123 156 126 156 127 156 131 117 142 156 150 39 161 39
5 68 6 80 9 51 19 64 32 64 58 204 60 64 85 153 91 204 104 256 109 153 115 256 116 256 117 192 118 256 123 204 127 204 131 153 141 52 142 256 150 64 161 103
5 71 6 116 14 65 19 56 33 56 53 213 60 56 80 92 85 316 91 213 98 213 109 213 115 316 116 316 117 316 118 316 123 213 126 213 127 213 141 195 142 224 151 56
5 72 6 176 15 129 18 28 33 21 49 129 53 345 80 324 85 408 91 345 98 345 109 345 115 408 116 408 117 408 118 408 123 345 126 216 127 216 141 516 142 84 151 21
5 83 6 120 8 124 18 53 32 53 56 124 80 125 85 284 89 212 91 249 104 284 109 496 115 284 116 284 117 284 118 284 123 249 124 124 126 125 127 249 131 496 141 284 142 159
5 92 6 144 9 69 14 100 33 56 61 56 80 176 85 400 91 276 106 224 109 207 115 400 116 400 117 400 118 400 123 276 126 276 127 276 131 207 141 300 142 224
5 104 7 64 9 78 15 78 18 120 32 39 58 312 80 78 85 234 91 312 109 234 115 234 116 234 117 195 118 234 123 312 127 312 131 234 142 156 150 39
5 120 6 64 9 90 15 90 18 104 32 45 58 360 80 90 85 270 91 360 109 270 115 270 116 270 117 225 118 270 123 360 127 360 131 270 142 180 150 45
5 159 6 188 14 129 18 112 33 84 53 477 80 264 85 600 91 477 98 477 109 477 115 600 116 600 117 600 118 600 123 477 126 477 127 477 141 387 142 336 151 84
5 199 6 292 8 433 19 168 32 224 49 168 52 433 60 168 80 164 85 403 89 896 91 765 104 403 109 1299 115 836 116 836 117 836 118 836 123 765 124 433 126 164 127 597 131 1299 134 433 141 403 142 672
6 1 9 1 33 1 58 4 85 3 91 4 96 4 104 4 106 3 109 3 115 4 116 4 117 4 118 4 123 4 127 4 131 3 142 3 161 1
6 1 32 1 53 5 85 4 88 4 89 1 91 4 96 4 98 4 106 3 109 5 115 4 116 4 117 4 118 4 120 1 123 4 126 4 127 4 142 3
6 1 33 1 53 4 58 4 85 4 91 4 96 4 98 4 104 4 106 3 109 4 115 4 116 4 117 4 118 4 123 4 127 4 142 3
6 1 33 1 53 5 85 4 88 3 91 4 96 4 98 4 106 3 109 5 115 5 116 5 117 5 118 5 120 1 123 4 126 4 127 4 142 3 163 1
6 3 8 5 18 3 32 5 52 5 85 15 88 20 91 15 96 15 102 5 109 15 115 15 116 15 117 15 118 15 123 15 126 15 127 15 131 15 142 9
6 4 32 3 53 16 58 14 80 2 85 14 89 2 91 16 96 16 98 16 104 14 106 12 109 16 115 14 116 14 117 11 118 14 123 16 126 2 127 16 142 12 150 3
6 10 8 11 19 5 33 5 56 11 85 29 89 15 91 25 96 25 104 15 109 44 115 29 116 29 117 29 118 29 123 25 124 11 126 14 127 25 131 44 140 5 141 10 142 20 151 5 163 9
6 12 8 13 19 9 32 12 56 13 85 37 88 33 89 15 91 39 96 39 102 4 104 8 109 52 115 37 116 37 117 37 118 37 123 39 124 9 125 1 126 29 127 39 131 52 139 1 140 9 142 36
6 16 9 16 15 3 33 12 48 64 61 9 85 12 89 36 91 64 96 64 106 48 109 48 115 12 116 12 117 12 118 12 123 64 131 48 142 48 151 3
6 21 8 17 19 10 32 10 52 17 58 51 60 10 80 17 85 57 91 51 96 51 102 17 104 74 109 51 115 57 116 57 117 47 118 57 123 51 127 51 131 51 141 23 142 40 150 10
6 21 8 35 18 21 32 40 56 35 64 15 85 105 88 140 89 20 91 105 96 105 102 35 109 125 115 105 116 120 117 120 118 120 123 105 126 105 127 105 131 125 142 63 143 15
6 27 8 31 19 21 32 28 52 31 85 93 88 112 91 90 96 90 102 31 104 12 109 93 115 93 116 93 117 93 118 93 123 90 125 9 126 81 127 90 131 93 139 9 140 21 142 84
6 33 8 55 18 33 33 50 52 55 64 35 85 130 88 150 91 165 96 165 102 20 109 130 115 165 116 200 117 200 118 200 123 165 124 35 126 130 127 165 131 130 134 35 142 99 143 35
6 100 8 157 19 75 33 76 52 157 85 243 89 228 91 325 96 325 104 75 109 471 115 400 116 400 117 400 118 400 123 325 124 157 126 168 127 325 131 471 134 157 140 75 142 300 151 72 163 96
6 113 8 104 19 33 32 44 56 104 80 108 85 240 89 176 91 212 96 212 104 240 109 416 115 240 116 240 117 240 118 240 123 212 124 104 126 108 127 212 131 416 140 33 141 207 142 132
6 132 8 91 19 47 32 39 48 273 52 91 85 117 89 156 91 273 96 273 102 91 104 208 109 273 115 117 116 117 117 117 118 117 123 273 131 273 141 208 142 117
6 160 8 120 18 50 33 39 56 120 80 207 85 363 89 117 91 360 96 360 104 330 109 480 115 363 116 363 117 363 118 363 123 360 124 120 126 240 127 360 131 480 141 330 142 150 151 33
7 1 8 2 18 1 32 1 52 2 85 2 89 4 91 3 96 3 104 1 109 6 115 4 116 4 117 4 118 4 123 3 124 2 126 1 127 3 131 6 134 2 141 1 142 3 163 1
7 1 32 1 53 4 85 3 88 3 91 3 96 3 98 3 106 4 109 4 115 3 116 3 117 2 118 3 120 1 123 3 126 3 127 3 142 4 150 1 165 1
7 2 8 2 32 1 56 2 85 4 89 4 91 6 96 2 104 4 106 4 109 8 115 4 116 4 117 3 118 4 123 6 124 2 127 2 131 8 141 4 142 4 150 1
7 3 15 2 33 1 49 9 71 1 80 2 85 6 89 3 91 9 98 9 106 3 109 9 115 6 116 6 117 6 118 6 123 9 131 9 141 9 142 3
7 4 33 3 53 16 85 12 88 5 89 4 91 5 96 5 98 5 104 7 106 9 109 16 115 12 116 12 117 12 118 12 120 11 123 5 126 5 127 5 141 7 142 9
7 8 8 13 19 3 32 4 52 13 85 23 89 16 91 39 96 1 102 12 104 23 109 39 115 24 116 24 117 24 118 24 123 39 124 1 127 1 131 39 134 1 140 3 141 20 142 12 163 12
7 9 15 6 19 3 32 4 49 9 60 3 80 6 89 16 91 16 98 16 109 16 115 18 116 18 117 18 118 18 123 16 131 16 141 24 142 12 161 18
7 15 8 19 18 10 32 10 56 19 85 36 89 40 91 25 96 25 104 30 109 76 115 36 116 36 117 36 118 36 123 25 124 19 126 6 127 25 131 76 141 30 142 30 163 6
7 16 9 5 33 12 58 20 89 15 91 20 96 20 104 48 106 36 109 15 115 48 116 48 117 48 118 48 123 20 127 20 131 15 141 28 142 36 161 48
7 28 8 40 19 21 33 21 52 40 64 120 85 57 89 63 91 35 96 35 102 13 104 49 109 120 115 84 116 84 117 84 118 84 123 35 124 27 126 8 127 35 134 27 140 21 141 28 142 84 151 21
7 35 8 37 18 20 33 20 56 37 85 88 89 60 91 45 96 45 104 80 109 148 115 88 116 88 117 88 118 88 123 45 124 37 126 8 127 45 131 148 141 80 142 60 163 8
7 47 8 49 19 28 33 28 56 49 85 112 89 84 91 37 96 37 102 20 104 104 109 196 115 112 116 112 117 112 118 112 123 37 124 29 126 8 127 37 131 196 140 28 141 76 142 112 151 28
7 71 8 115 18 76 33 57 52 115 85 174 89 171 91 233 96 233 104 56 109 345 115 289 116 289 117 289 118 289 123 233 124 115 126 118 127 233 131 345 134 115 141 56 142 228 151 57 163 61
8 1 46 3 86 4 87 4 91 3 96 3 102 1 106 3 107 3 109 4 115 4 116 4 117 4 118 4 127 3 131 4 132 1 163 4
8 3 25 4 28 3 49 3 91 9 96 6 102 3 104 3 105 6 106 6 107 6 110 9 113 6 118 6 123 9 126 6 127 6 131 12 132 3 150 6
8 4 18 3 33 4 56 4 64 6 85 10 88 12 91 12 96 12 102 2 109 10 115 10 116 16 117 16 118 16 123 12 124 2 126 10 127 12 131 10 142 9 143 6
8 9 24 12 29 16 91 27 96 27 102 9 104 9 105 9 106 27 107 37 110 36 123 27 126 27 127 27 130 10 131 36 132 9 149 28
8 9 25 12 29 12 30 9 49 5 91 27 96 22 102 9 104 17 105 22 106 22 107 22 110 39 123 27 126 22 127 22 131 36 132 9
8 27 12 9 15 12 25 435 28 232 34 377 49 621 91 1278 96 657 98 1197 105 657 106 657 107 657 110 696 123 1278 126 657 127 657 131 1305 132 27 152 1131
8 39 13 23 15 23 25 52 29 52 49 24 91 117 96 93 105 93 106 93 107 93 110 208 123 117 126 93 127 93 131 156 132 39
8 45 12 15 14 15 25 60 28 32 34 52 49 6 91 72 96 66 105 66 106 66 107 66 110 96 123 72 126 66 127 66 131 180 132 45
8 114 12 69 15 92 25 152 29 152 49 33 91 342 96 309 105 309 106 309 107 309 110 608 123 342 126 309 127 309 131 456 132 114
8 180 13 45 15 45 25 240 28 128 34 208 49 69 91 273 96 204 105 204 106 204 107 204 110 384 123 273 124 45 126 159 127 204 131 720 132 180
8 720 13 180 14 135 25 960 28 512 34 832 49 591 91 1722 96 1131 105 1131 106 1131 107 1131 110 1536 123 1722 124 180 126 951 127 1131 131 2880 132 720
9 1 28 1 34 1 49 3 91 6 96 3 98 2 105 3 106 3 107 3 109 5 110 3 123 6 126 3 127 3 131 5 152 3
9 1 85 4 88 4 91 4 96 4 106 4 109 3 114 4 115 4 116 4 117 4 118 4 123 4 126 4 127 4 131 3 142 4
9 3 33 4 85 9 88 12 91 12 96 12 97 16 104 4 106 12 109 9 115 16 116 16 117 16 118 16 123 12 126 12 127 12 131 9 141 4 142 12 161 7
9 9 24 9 29 12 49 8 91 36 96 28 105 8 106 28 107 28 110 28 123 36 126 28 127 28 131 27 149 20
9 12 25 12 29 12 30 9 49 19 91 48 96 29 104 10 105 29 106 29 107 29 110 39 123 48 126 29 127 29 131 36
9 13 13 4 15 4 25 13 29 13 49 20 91 52 96 32 105 32 106 32 107 32 110 52 123 52 126 32 127 32 131 39
9 14 25 14 28 9 41 7 49 28 91 56 96 28 105 28 106 28 107 28 110 28 113 28 123 56 126 28 127 28 131 42 147 1 150 28 154 6
9 19 12 6 15 8 25 19 29 19 49 26 91 76 96 50 105 50 106 50 107 50 110 76 123 76 126 50 127 50 131 57
10 2 14 1 23 2 71 3 79 3 95 6 96 6 101 10 102 10 103 6 106 6 115 3 116 9 118 9 142 6 143 6 150 9 151 6
10 2 14 2 71 3 73 9 79 6 95 9 96 9 101 8 102 8 103 9 106 9 108 6 115 6 116 12 118 12 142 9 143 6 150 3
10 2 15 1 23 2 71 3 79 4 95 7 96 7 101 10 102 10 103 7 106 7 115 4 116 10 118 10 142 7 143 6 150 10 151 7
10 4 14 1 22 3 71 6 79 3 95 9 96 9 101 13 102 13 103 9 106 9 109 3 115 6 116 15 118 15 142 9 143 9 150 15 151 9
10 4 15 1 22 3 71 6 79 4 95 10 96 10 101 13 102 13 103 10 106 10 109 3 115 7 116 16 118 16 142 10 143 9 150 16 151 10
10 6 15 8 71 9 73 50 79 32 95 41 96 41 101 24 102 24 103 41 106 41 108 18 115 32 116 50 118 50 142 41 143 18
11 1 15 1 71 2 73 8 79 4 95 6 96 6 101 3 102 3 103 6 106 6 108 4 115 4 116 8 118 8 142 6 143 4
11 1 22 1 71 2 95 2 96 2 101 2 102 2 103 2 106 2 109 1 115 1 116 4 118 4 120 3 142 2 143 3 150 4 151 2
11 3 14 1 23 4 71 6 79 3 95 9 96 9 101 13 102 13 103 9 106 9 115 3 116 15 118 15 142 9 143 12 150 15 151 9
11 3 15 1 23 4 71 6 79 4 95 10 96 10 101 13 102 13 103 10 106 10 115 4 116 16 118 16 142 10 143 12 150 16 151 10
11 4 14 3 71 8 73 17 79 9 95 17 96 17 101 12 102 12 103 17 106 17 108 16 115 9 116 25 118 25 142 17 143 16 150 8
12 1 14 3 27 8 39 8 47 28 49 8 53 32 57 32 87 32 91 32 96 52 98 32 105 20 106 52 107 52 112 24 116 32 118 32 123 32 126 24 127 52 143 32
12 1 15 4 27 8 38 6 47 13 53 17 57 17 87 18 91 17 96 30 98 17 105 12 106 30 107 30 112 24 116 17 118 17 123 17 126 17 127 30 143 17
12 1 49 1 51 4 53 1 57 1 87 3 91 1 96 4 98 1 104 4 105 1 106 4 107 4 110 3 112 3 116 1 117 1 118 1 123 1 143 1
12 2 14 15 21 20 44 43 55 43 65 37 83 80 91 43 96 43 98 43 105 60 106 43 116 80 117 80 118 80 127 43 130 37 131 43 143 80 145 43
12 2 15 1 26 5 38 5 47 5 53 13 57 13 87 15 91 13 96 18 98 13 105 3 106 18 107 18 112 20 116 13 118 13 123 13 126 13 127 18 143 13
12 3 14 1 26 8 47 12 57 24 87 32 91 24 96 36 98 24 105 4 106 36 107 36 112 32 116 32 117 32 118 32 123 24 126 24 127 36 131 24 143 32
12 5 14 12 20 12 27 1 55 27 65 12 83 36 91 27 96 27 98 27 105 48 106 27 112 3 116 39 117 39 118 39 123 27 127 27 131 27 143 39 145 27
12 5 25 26 29 16 34 30 49 29 91 78 96 49 98 78 104 20 105 49 106 49 107 49 110 64 123 78 126 49 127 49 131 78
12 7 14 7 25 16 28 12 31 16 49 10 91 48 96 38 98 48 105 38 106 38 107 38 110 52 123 48 126 38 127 38 131 48
12 11 14 25 20 25 26 2 55 58 65 25 83 75 91 58 96 58 98 58 105 100 106 58 112 8 116 83 117 83 118 83 123 58 127 58 131 58 143 83 145 58
12 16 15 52 20 39 26 25 55 117 65 69 83 86 91 117 96 117 98 117 105 156 106 117 112 100 116 186 117 186 118 186 123 117 127 117 131 117 143 186 145 117
12 21 15 28 25 76 28 57 31 76 49 72 91 228 96 156 98 228 105 156 106 156 107 156 110 247 123 228 126 156 127 156 131 228
12 25 15 192 20 144 27 89 55 387 65 312 83 432 91 387 96 387 98 387 105 576 106 387 112 267 116 699 117 699 118 699 123 387 127 387 131 387 143 699 145 387
12 27 14 48 27 84 38 73 47 192 57 219 87 179 91 219 96 411 98 219 105 192 106 411 107 411 112 252 116 219 118 219 123 219 126 219 127 411 131 219 137 81 143 219 164 40
12 39 15 2 26 150 39 200 47 325 53 481 57 481 87 800 91 481 96 806 98 481 105 6 106 806 107 806 112 600 116 481 118 481 123 481 126 481 127 806 143 481
13 1 15 2 20 2 26 1 55 6 65 2 83 4 91 6 96 6 98 6 105 6 106 6 112 4 116 8 117 8 118 8 123 6 127 6 131 6 143 8 145 6 162 2
13 1 15 8 20 6 27 4 55 17 65 13 83 18 91 17 96 17 98 17 105 24 106 17 112 12 116 30 117 30 118 30 123 17 127 17 131 17 143 30 145 17
13 1 15 8 21 8 26 3 44 24 55 24 56 3 65 20 83 32 91 24 96 24 98 24 105 24 106 24 112 12 116 44 117 44 118 44 127 24 130 8 131 24 143 44 145 24
13 1 26 3 39 4 47 8 53 11 57 11 87 16 91 8 96 16 98 8 106 16 107 16 112 12 116 16 118 16 120 3 123 8 126 8 127 16 143 16
13 1 47 5 49 4 51 3 53 4 57 4 87 4 91 4 96 8 98 4 104 3 105 4 106 8 107 8 110 4 112 4 116 4 117 4 118 4 122 4 123 4 127 5 143 4
13 2 14 5 20 5 27 1 55 13 65 5 83 15 91 13 96 13 98 13 105 20 106 13 112 3 116 18 117 18 118 18 123 13 127 13 131 13 143 18 145 13
13 3 14 8 26 1 44 24 55 24 65 12 83 32 91 24 96 24 98 24 105 32 106 24 107 32 112 4 116 36 117 36 118 36 127 24 130 8 131 24 143 36 145 24
13 5 15 5 38 16 47 24 53 39 57 39 87 48 91 39 96 63 98 39 105 15 106 63 107 63 110 64 112 64 116 39 118 39 123 39 126 39 127 63 143 39
13 11 14 2 26 25 38 25 47 25 57 58 87 75 91 58 96 83 98 58 105 8 106 83 107 83 112 100 116 58 118 58 123 58 126 58 127 83 131 58 143 58
13 14 25 44 28 33 31 44 49 45 91 132 96 87 98 132 104 42 105 87 106 87 107 87 110 143 123 132 126 87 127 87 131 132
13 16 14 25 27 52 38 39 47 69 57 117 87 86 91 117 96 186 98 117 105 100 106 186 107 186 112 156 116 117 118 117 123 117 126 117 127 186 131 117 143 117
13 25 25 143 29 88 34 165 49 177 91 429 96 252 98 429 104 75 105 252 106 252 107 252 110 352 123 429 126 252 127 252 131 429
13 39 14 150 21 200 27 2 44 481 55 481 65 325 83 800 91 481 96 481 98 481 105 600 106 481 112 6 116 806 117 806 118 806 127 481 131 481 143 806 145 481
14 1 24 7 26 7 28 7 49 14 82 11 91 32 96 18 98 32 99 11 105 18 106 18 107 18 123 32 126 18 127 18 131 21
14 1 28 3 31 4 49 6 82 4 91 16 96 10 98 16 99 4 105 10 106 10 107 10 109 12 110 13 123 16 126 10 127 10 131 12
14 1 29 2 31 2 49 3 82 4 91 10 96 7 98 10 99 4 105 7 106 7 107 7 109 6 110 10 123 10 126 7 127 7 131 6
14 1 29 4 30 3 49 6 82 4 91 16 96 10 98 16 99 4 105 10 106 10 107 10 109 12 110 13 123 16 126 10 127 10 131 12
14 1 49 2 51 3 91 2 96 3 98 2 105 3 106 3 107 3 109 3 110 3 111 3 113 3 123 2 131 2
14 1 49 7 51 3 82 4 91 7 96 3 98 7 99 4 105 8 106 3 107 8 109 3 110 3 111 3 112 3 123 7 131 3
14 2 46 14 49 3 82 8 91 14 96 11 98 14 99 8 105 11 106 11 107 11 109 6 110 6 111 6 127 11 131 6
14 3 27 7 29 7 49 7 82 5 91 26 96 19 98 26 99 5 105 19 106 19 107 19 109 21 123 26 126 19 127 19 131 21
14 8 26 60 28 47 41 39 49 124 82 92 91 280 96 156 98 280 99 92 105 156 106 156 107 156 109 188 113 156 123 280 126 156 127 156 131 188 147 39 150 156
14 11 26 56 29 42 49 91 82 100 91 226 96 135 98 226 99 100 105 135 106 135 107 135 109 126 123 226 126 135 127 135 131 126
14 11 27 42 28 56 49 91 82 2 91 226 96 135 98 226 99 2 105 135 106 135 107 135 109 224 123 226 126 135 127 135 131 224
15 1 28 3 31 4 49 6 82 3 91 15 96 9 98 15 99 3 105 9 106 9 107 9 109 12 110 13 123 15 126 9 127 9 131 12
15 1 29 2 31 2 49 3 82 3 91 9 96 6 98 9 99 3 105 6 106 6 107 6 109 6 110 10 123 9 126 6 127 6 131 6
15 1 29 4 30 3 49 6 82 3 91 15 96 9 98 15 99 3 105 9 106 9 107 9 109 12 110 13 123 15 126 9 127 9 131 12
15 1 46 7 49 2 82 3 91 7 96 5 98 7 99 3 105 5 106 5 107 5 109 4 110 4 111 4 127 5 131 4
15 1 49 5 51 4 82 3 91 5 96 4 98 5 99 3 105 4 106 4 107 4 109 2 110 2 111 2 123 5 131 2
15 2 25 7 29 7 49 14 82 6 91 34 96 20 98 34 99 13 105 20 106 20 107 20 108 7 110 28 123 34 126 20 127 20 131 21
15 3 24 14 28 14 49 21 82 9 91 51 96 30 98 51 99 9 105 30 106 30 107 30 110 42 123 51 126 30 127 30 131 42
15 3 25 16 27 9 28 12 49 15 91 39 96 24 98 39 99 25 105 24 106 24 107 24 108 25 113 24 120 25 123 39 126 24 127 24 131 39
15 4 28 28 41 17 49 56 70 17 82 12 91 124 96 68 98 124 99 12 105 68 106 68 107 68 109 112 110 84 113 68 123 124 126 68 127 68 131 112 150 68
15 5 28 18 41 17 49 36 76 17 82 15 91 87 96 51 98 87 99 15 105 51 106 51 107 51 109 72 110 71 113 51 123 87 126 51 127 51 131 72 150 51
15 23 24 42 29 56 49 63 82 69 91 195 96 132 98 195 99 69 105 132 106 132 107 132 110 224 123 195 126 132 127 132 131 126
18 13 31 8 33 13 39 15 47 24 53 28 57 24 91 28 96 52 98 28 110 28 116 28 118 28 123 28 126 28 127 52 142 39 143 28 144 4
18 15 30 8 33 15 39 13 47 36 53 36 57 36 91 24 96 60 97 45 98 24 110 24 116 52 118 52 120 12 123 24 126 24 127 60 142 45 143 52
19 5 30 4 39 4 47 8 53 13 57 13 91 7 96 15 97 20 98 7 102 5 104 5 110 12 114 20 116 16 118 16 120 6 123 7 126 7 127 15 140 5 142 20 143 16
19 117 31 96 33 156 39 180 47 106 53 245 57 223 91 245 96 351 98 245 102 117 104 117 110 362 116 245 118 245 123 245 126 245 127 351 140 117 142 468 143 245 144 22
24 1 28 1 49 1 91 3 96 2 98 3 105 1 106 2 107 2 110 2 123 3 126 2 127 2 131 3 149 1
24 1 30 1 49 1 91 3 96 2 98 3 102 1 104 1 105 2 106 2 107 2 110 3 111 4 123 3 126 2 127 2 131 3 137 1
24 3 29 3 34 3 49 2 91 9 96 7 98 9 105 2 106 7 107 7 110 7 123 9 126 7 127 7 131 9 149 5
24 3 29 4 31 2 91 9 96 9 98 9 104 3 105 3 106 9 107 9 110 12 123 9 126 9 127 9 131 9 149 6
24 6 29 8 49 18 51 25 91 18 96 25 98 18 104 25 105 18 106 25 107 25 110 25 123 18 131 18 149 7
24 8 29 9 41 5 49 4 91 24 96 20 98 24 104 16 105 20 106 20 107 20 110 36 113 20 123 24 126 20 127 20 131 24 150 20 154 5
24 9 28 9 31 12 49 5 91 27 96 22 98 27 104 17 105 22 106 22 107 22 110 39 123 27 126 22 127 22 131 27
24 13 28 15 35 8 49 11 91 39 96 28 98 39 105 11 106 28 107 28 110 28 123 39 126 28 127 28 131 39 149 17
24 15 28 13 34 8 49 17 91 45 96 28 98 45 105 17 106 28 107 28 110 28 123 45 126 28 127 28 131 45 149 11
25 1 28 1 35 1 49 1 91 3 96 2 98 3 105 1 106 2 107 2 110 2 123 3 126 2 127 2 131 3 149 1 152 3
25 1 49 3 51 3 91 3 96 3 98 3 102 3 104 3 105 3 106 3 107 3 110 3 111 3 123 3 131 3 137 3
25 4 26 3 28 3 49 10 82 3 91 19 96 9 98 19 99 19 105 10 106 9 107 9 108 16 113 10 118 10 123 19 126 9 127 9 150 10
25 4 28 3 30 3 49 6 91 12 96 6 98 12 105 6 106 6 107 6 110 6 117 9 123 12 126 6 127 6 131 12
26 1 68 3 87 3 91 3 96 3 98 3 106 3 107 3 112 4 116 4 117 4 118 4 123 3 126 3 127 3 131 3 143 3
28 1 30 1 49 2 91 4 96 2 98 4 105 2 106 2 107 2 109 4 110 2 117 3 123 4 126 2 127 2 131 4
29 1 35 1 91 2 96 2 98 2 106 2 107 2 109 2 110 2 123 2 126 2 127 2 131 2 149 2 152 3
30 1 33 1 38 1 47 1 57 2 91 2 96 3 98 2 102 1 104 1 106 3 110 3 116 3 118 3 123 2 126 2 127 3 128 1 131 2 142 3 143 3
30 3 32 5 38 4 47 3 57 12 91 12 96 15 98 12 102 9 104 9 106 15 110 21 112 12 116 12 118 12 123 12 126 12 127 15 131 12 140 9 142 15 143 12
30 3 38 4 45 12 47 8 57 8 91 12 96 8 98 12 102 12 104 5 106 8 110 5 114 8 116 12 118 12 127 8 131 12 140 5 142 8 143 12 144 4 163 7
30 8 33 15 39 13 45 45 47 45 57 45 91 45 96 45 98 45 102 45 106 45 110 45 116 52 118 52 127 45 131 45 142 45 143 52 146 21
30 13 32 15 39 8 47 17 57 17 91 28 96 45 98 28 106 45 110 28 116 28 118 28 123 28 126 28 127 45 131 28 142 45 143 28 144 11
31 1 38 1 53 2 91 2 96 2 98 2 106 2 110 2 114 2 116 2 118 2 123 2 126 2 127 2 142 2 143 2 144 2 153 1
31 1 39 1 45 4 47 4 57 4 91 4 96 4 98 4 102 4 106 4 110 4 114 4 116 4 118 4 127 4 131 4 142 4 143 4
31 3 32 3 39 3 47 2 57 2 91 7 96 9 98 7 106 9 110 7 116 7 118 7 123 7 126 7 127 9 131 7 142 9 143 7 144 5
32 1 53 7 58 3 85 3 89 4 91 3 96 3 98 3 104 3 106 3 109 7 115 3 116 3 117 3 118 3 120 4 123 3 127 3 142 3
44 1 55 1 68 1 91 1 96 1 98 1 102 1 104 1 105 1 106 1 107 1 110 1 112 1 116 1 117 1 118 1 127 1 131 1 143 1
44 1 58 1 83 1 91 1 96 1 98 1 104 1 105 1 106 1 107 1 116 1 117 1 118 1 127 1 131 1 143 1 145 1
44 1 83 1 91 1 96 1 98 1 99 1 105 1 106 1 107 1 115 1 116 1 117 1 118 1 125 1 127 1 160 1
45 2 47 2 57 2 87 1 91 2 96 2 98 2 102 2 104 1 105 1 106 2 107 2 110 1 112 1 116 2 117 2 118 2 127 2 131 2 143 2 163 1
46 1 83 1 91 1 96 1 98 1 104 1 105 1 106 1 107 1 116 1 117 1 118 1 127 1 131 1 143 1 145 1
46 1 86 1 91 1 96 1 98 1 106 1 109 1 114 1 115 1 116 1 117 1 118 1 127 1 131 1 142 1 163 1
46 1 87 1 91 1 96 1 98 1 106 1 107 1 112 1 116 1 117 1 118 1 127 1 131 1 143 1 144 1
46 1 91 1 96 1 98 1 106 1 107 1 109 1 115 1 116 1 117 1 118 1 127 1 131 1 164 1
47 1 49 1 91 1 96 1 98 1 99 1 101 1 105 1 106 1 107 1 123 1 127 1
47 1 57 3 58 3 87 2 91 3 96 4 98 3 102 2 104 2 105 2 106 4 107 4 110 2 112 2 116 3 117 3 118 3 123 3 127 4 131 3 139 1 143 3
48 1 66 1 91 1 96 1 98 1 106 1 107 1 112 1 113 1 114 1 123 1 131 1
48 1 91 1 96 1 98 1 106 1 109 1 114 1 123 1 131 1 142 1 165 1
49 1 51 1 83 1 91 1 96 1 98 1 104 1 105 1 106 1 107 1 116 1 117 1 118 1 123 1 131 1 143 1 145 1
49 1 51 1 91 1 96 1 98 1 102 1 104 1 105 1 106 1 107 1 109 1 110 1 111 1 112 1 117 1 118 1 123 1 131 1
49 1 51 1 91 1 96 1 98 1 104 1 105 1 106 1 107 1 109 1 110 1 111 1 123 1 131 1
49 1 64 1 83 1 91 1 98 1 105 1 107 1 116 1 117 1 118 1 123 1 143 1
50 1 85 1 88 1 91 1 96 1 98 1 106 1 107 1 109 1 113 1 114 1 115 1 116 1 117 1 118 1 123 1 126 1 131 1
51 1 87 1 96 1 102 1 104 1 106 1 107 1 110 1 112 1 117 1 132 1
51 1 96 1 102 1 104 1 106 1 110 1 112 1 114 1 137 1 142 1
52 1 55 2 65 2 83 2 91 2 96 2 98 2 102 1 104 2 105 2 106 2 107 2 110 1 112 1 116 3 117 3 118 3 123 2 127 2 131 1 143 3 145 1
53 1 55 1 68 1 91 1 96 1 98 1 102 1 104 1 106 1 110 1 112 1 114 1 116 1 117 1 118 1 123 1 127 1 128 1 142 1 143 1
53 1 58 1 85 1 89 1 91 1 96 1 98 1 104 1 106 1 109 1 114 1 115 1 116 1 117 1 118 1 123 1 127 1 142 1
55 1 57 1 91 1 96 1 98 1 102 1 106 1 110 1 112 1 114 1 116 1 117 1 118 1 123 1 127 1 131 1 142 1 143 1
55 1 65 1 66 1 87 1 91 1 96 1 98 1 106 1 107 1 112 1 116 1 117 1 118 1 123 1 127 1 131 1 143 1
55 1 65 1 66 1 91 1 96 1 98 1 106 1 112 1 114 1 116 1 117 1 118 1 123 1 127 1 131 1 142 1 143 1
55 1 68 1 91 1 96 1 98 1 102 1 106 1 110 1 112 1 114 1 116 1 117 1 118 1 123 1 127 1 131 1 142 1 143 1
55 1 91 1 96 1 98 1 99 1 101 1 102 1 106 1 107 1 123 1 127 1 162 1
55 2 57 2 83 1 91 2 96 2 98 2 102 2 104 1 105 1 106 2 107 2 110 1 112 1 116 2 117 2 118 2 123 2 127 2 131 2 143 2 162 1
55 2 57 2 87 1 91 2 96 2 98 2 102 2 104 1 105 1 106 2 107 2 110 1 112 1 116 2 117 2 118 2 123 2 127 2 131 2 143 2 163 1
58 1 91 1 96 1 98 1 99 1 101 1 102 1 104 1 105 1 106 1 107 1 123 1 127 1
58 1 91 1 96 1 98 1 102 1 104 1 105 1 106 1 107 1 109 1 110 1 111 1 112 1 117 1 118 1 123 1 127 1 131 1
58 1 91 1 96 1 98 1 104 1 105 1 106 1 107 1 109 1 110 1 111 1 123 1 127 1 131 1
61 2 79 1 95 2 96 2 99 2 101 1 102 1 103 2 104 2 106 2 108 1 115 1 116 2 118 2 120 2 142 2 143 1 150 2 159 1
62 1 80 1 85 1 91 1 96 1 97 1 98 1 104 1 106 1 109 1 115 1 116 1 117 1 118 1 123 1 126 1 127 1 131 1
62 2 71 2 79 1 95 2 96 2 99 2 101 1 102 1 103 2 104 2 106 2 108 1 115 1 116 2 118 2 120 2 143 1 150 2 159 1
64 1 87 1 91 1 96 1 98 1 106 1 107 1 110 1 112 1 116 1 117 1 118 1 123 1 126 1 127 1 143 1
64 1 91 1 96 1 98 1 106 1 110 1 112 1 114 1 116 1 117 1 118 1 123 1 126 1 127 1 142 1 143 1
66 1 75 1 87 1 90 1 91 1 96 1 98 1 106 1 107 1 110 1 112 1 116 1 117 1 118 1 123 1 126 1 127 1 131 1
68 1 87 1 91 1 96 1 98 1 106 1 107 1 110 1 112 1 116 1 117 1 118 1 123 1 126 1 127 1 131 1 143 1
75 1 83 1 90 1 102 1 104 1 105 1 107 1 110 1 116 1 117 1 118 1 137 1
78 1 85 1 91 1 96 1 98 1 99 1 104 1 105 1 106 1 107 1 108 1 109 1 115 1 116 1 117 1 118 1 123 1 126 1 127 1 163 1
78 1 86 1 87 1 91 1 96 1 98 1 99 1 106 1 107 1 108 1 109 1 115 1 116 1 117 1 118 1 123 1 126 1 127 1 163 1
78 1 88 1 91 1 96 1 98 1 99 1 106 1 108 1 114 1 116 1 117 1 118 1 123 1 126 1 127 1 142 1 143 1
78 1 91 1 96 1 98 1 99 1 104 1 105 1 106 1 107 1 108 1 109 1 110 1 111 1 112 1 117 1 123 1 126 1 127 1 153 1
78 1 91 1 96 1 98 1 99 1 104 1 105 1 106 1 107 1 108 1 109 1 110 1 111 1 113 1 118 1 119 1 123 1 126 1 127 1 150 1
79 1 80 1 82 1 91 1 96 1 98 1 99 1 104 1 105 1 106 1 107 1 115 1 116 1 117 1 118 1 123 1 126 1 127 1
79 1 82 1 87 1 88 1 91 1 96 1 98 1 99 1 106 1 107 1 115 1 116 1 117 1 118 1 123 1 126 1 127 1
79 1 82 1 88 1 91 1 96 1 98 1 99 1 106 1 114 1 115 1 116 1 117 1 118 1 123 1 126 1 127 1 142 1
79 1 87 1 89 1 91 1 96 1 98 1 106 1 107 1 109 1 115 1 116 1 117 1 118 1 123 1 126 1 127 1 131 1
79 1 89 1 91 1 96 1 98 1 99 1 106 1 107 1 108 1 109 1 113 1 114 1 115 1 116 1 117 1 118 1 123 1 126 1 127 1
79 1 89 1 91 1 96 1 98 1 106 1 109 1 114 1 115 1 116 1 117 1 118 1 123 1 126 1 127 1 131 1 142 1
79 3 82 2 83 3 91 2 96 2 98 2 99 2 104 2 105 3 106 2 107 2 115 3 116 3 117 3 118 3 123 2 125 1 126 1 127 2
80 1 81 1 85 1 91 1 96 1 98 1 106 1 107 1 109 1 115 1 116 1 117 1 118 1 123 1 126 1 127 1 131 1
80 1 81 1 95 1 96 1 106 1 107 1 115 1 116 1 117 1 118 1 157 1 161 1
80 1 85 1 91 1 96 1 98 1 104 1 105 1 106 1 107 1 109 1 115 1 116 1 117 1 118 1 123 1 126 1 127 1 131 1
80 1 86 1 87 1 91 1 96 1 98 1 106 1 107 1 109 1 115 1 116 1 117 1 118 1 123 1 126 1 127 1 131 1
80 1 86 1 91 1 96 1 98 1 99 1 106 1 108 1 109 1 114 1 115 1 116 1 117 1 118 1 123 1 126 1 127 1 142 1
80 1 86 1 91 1 96 1 98 1 106 1 109 1 114 1 115 1 116 1 117 1 118 1 123 1 126 1 127 1 131 1 142 1
83 1 91 1 96 1 98 1 99 1 105 1 106 1 107 1 108 1 116 1 117 1 118 1 119 1 123 1 125 1 127 1 143 1
83 1 91 1 96 1 98 1 105 1 106 1 107 1 109 1 115 1 116 1 117 1 118 1 123 1 125 1 127 1 131 1
83 2 85 1 91 1 96 1 98 1 104 1 105 2 106 1 107 2 109 1 115 1 116 1 117 1 118 1 123 1 125 1 127 1 131 1
84 1 85 1 91 1 96 1 98 1 106 1 107 1 109 1 113 1 115 1 116 1 118 1 123 1 126 1 127 1 131 1 150 1
84 1 89 1 91 1 96 1 98 1 106 1 107 1 109 1 113 1 114 1 115 1 116 1 117 1 118 1 123 1 126 1 127 1 131 1 161 1
84 1 95 1 96 1 106 1 107 1 113 1 115 1 116 1 118 1 150 1 157 1 161 1
85 1 87 1 88 1 91 1 96 1 98 1 99 1 106 1 107 1 108 1 109 1 115 1 116 1 117 1 118 1 123 1 126 1 127 1
85 1 87 1 88 1 91 1 96 1 98 1 106 1 107 1 109 1 115 1 116 1 117 1 118 1 123 1 126 1 127 1 131 1
85 1 88 1 91 1 96 1 98 1 106 1 109 1 114 1 115 1 116 1 117 1 118 1 123 1 126 1 127 1 131 1 142 1
85 1 95 1 96 1 99 1 101 1 102 1 103 1 104 1 106 1 108 1 109 1 115 1 116 1 118 1 120 1 142 1 150 1 151 1
87 1 91 1 96 1 98 1 99 1 106 1 107 1 108 1 110 1 112 1 116 1 117 1 118 1 119 1 123 1 126 1 127 1 143 1
88 1 95 1 96 1 106 1 107 1 113 1 114 1 115 1 116 1 117 1 118 1 157 1 161 1
91 1 92 1 93 1 96 1 98 1 99 1 104 1 105 1 106 1 107 1 127 1 159 1
91 1 92 1 93 1 96 1 98 1 106 1 107 1 109 1 111 1 127 1 131 1 149 1
91 1 92 1 93 1 96 1 98 1 106 1 109 1 114 1 127 1 131 1 142 1 165 1
91 1 92 1 95 1 96 1 98 1 99 1 106 1 107 1 108 1 113 1 116 1 118 1 143 1 150 1 156 1
91 1 92 1 95 1 96 1 98 1 106 1 107 1 109 1 111 1 131 1 149 1 156 1
91 1 92 1 95 1 96 1 98 1 106 1 107 1 109 1 113 1 115 1 116 1 118 1 131 1 150 1 156 1
91 1 92 1 95 1 96 1 98 1 106 1 109 1 114 1 131 1 142 1 156 1 165 1
91 1 92 1 98 1 99 1 100 1 101 1
91 1 94 1 95 1 96 1 98 1 106 1 107 1 109 1 111 1 123 1 131 1 149 1
91 1 94 1 98 1 99 1 103 1 104 1 123 1 159 1
91 1 94 1 98 1 103 1 109 1 111 1 123 1 131 1 138 1
91 1 96 1 98 1 99 1 105 1 106 1 107 1 108 1 113 1 116 1 118 1 123 1 125 1 127 1 143 1 150 1
91 1 96 1 98 1 99 1 105 1 106 1 107 1 113 1 115 1 116 1 118 1 123 1 125 1 127 1 150 1 160 1
91 1 96 1 98 1 99 1 106 1 108 1 110 1 112 1 114 1 116 1 117 1 118 1 123 1 126 1 127 1 142 1 143 1
91 1 96 1 98 1 105 1 106 1 107 1 109 1 113 1 115 1 116 1 118 1 123 1 125 1 127 1 131 1 150 1
91 1 96 1 98 1 105 1 106 1 107 1 112 1 113 1 114 1 116 1 117 1 118 1 123 1 125 1 127 1 131 1 143 1 144 1
93 1 94 1 100 1 101 1 108 1 109 1 113 1 114 1 158 1 165 1
93 1 94 1 100 1 102 1 103 1 104 1
93 1 94 1 103 1 108 1 109 1 111 1 138 1 155 1
93 1 96 1 100 1 101 1 102 1 106 1 108 1 116 1 118 1 127 1 142 1 143 1 150 1 151 1
93 1 96 1 106 1 107 1 108 1 109 1 111 1 127 1 149 1 155 1
93 1 96 1 106 1 108 1 109 1 111 1 115 1 116 1 118 1 127 1 142 1 148 1 150 1 155 1
93 1 96 1 106 1 108 1 109 1 114 1 127 1 142 1 155 1 165 1
95 1 96 1 101 1 106 1 107 1 108 1 109 1 111 1 136 1 149 1
95 1 96 1 101 1 106 1 108 1 109 1 111 1 115 1 116 1 118 1 136 1 142 1 148 1 150 1
"

private def treeData : String := "
622690 1203
1245380 1213
1736870 1205
4916868 1214
4359846 1206
7145228 1216
7210824 1219
13437708 1218
15403588 1212
4030894 1196
6653742 1197
6719278 1204
6784810 1200
12946222 1198
13077290 1202
19905322 1199
23575338 1201
32913672 1309 1195 1305 1189 1179
21905224 1220
21839628 1217
18692940 1215
22952937 1306 1193 1281 1282 1158 1235 1231 1294 1037 1243 1039 1036 1294 1046 1243 1043 1044 1231 1294 1041 1243 1040 1038 1294 1042 1243 1043 1045 1282 1158 1160
33340206 1310 1269 1137 1306 1305 1187 1309 1142 1178 1175 1265 1309 1303 1306 1192 1173 1168 1182 1131
27049774 1209
33338286 1265 1303 1306 1308 1309 1190 1180 1186 1308 1309 1172 1171 1177 1308 1310 1306 1166 1174 1167 1128 1133
16574382 1270 1303 1235 1272 1080 1249 1251 1115 1076 1251 1078 1077 1272 1090 1249 1251 1115 1086 1251 1088 1087 1169 1157
19708846 1207
29161390 1308 1194 1184
24965039 1303 1270 1235 1265 1272 1079 1249 1247 1261 1245 1075 1112 1083 1085 1247 1084 1082 1081 1265 1272 1090 1249 1261 1245 1092 1247 1112 1093 1291 1094 1095 1245 1096 1091 1089 1157 1170
3965422 1268 1272 1270 1134 1155 1270 1134 1155 1152
32815999 1310 1305 1188 1306 1309 1192 1178 1176 1309 1229 1221 1306 1192 1268 1273 9 1245 1223 1265 1233 152 29 199 1233 95 140 1223 1265 1233 196 29 207 1233 188 180 41 1306 1192 1268 1273 487 1223 1265 1233 587 512 910 1233 532 512 488 1221 1306 1192 1268 1223 1265 1233 47 29 72 1245 1233 37 54 1233 220 215 12 1306 1192 1268 1233 1278 1223 1265 584 506 522 1223 1265 585 506 522 1278 1223 1265 579 507 545 1223 1265 578 507 545 540 1183
28622703 1268 1221 1278 1305 17 1269 14 1274 1233 1253 127 1266 13 1259 198 44 1253 62 1266 24 1259 192 44 1162 1223 1269 2 1305 1266 32 1274 1233 19 30 1162 1266 1 1274 1233 1229 1247 1253 171 1259 440 250 1253 61 1259 258 1251 1225 1287 1265 86 259 912 174 362 1247 1253 352 1259 424 144 1253 64 1259 351 1251 1225 1287 1265 86 134 914 106 358 1229 1247 1253 77 1259 121 75 1253 61 1259 258 1251 1225 1287 1265 86 259 912 174 362 1247 1253 158 1259 297 94 1253 64 1259 351 1251 1225 1287 1265 86 134 914 106 358 1162 1269 34 1305 1274 1229 1287 74 118 1233 213 177 1162 1274 1229 1287 1247 1253 275 1259 137 284 1253 184 1259 280 1251 302 298 98 1247 1253 222 1259 301 263 1253 143 1259 239 1251 1287 81 208 230 1162 1278 1305 496 1269 503 1274 1233 1253 553 525 1253 498 604 1162 1287 1269 1136 1305 1274 1266 492 1223 1233 543 499 1233 546 499 1162 1274 1266 500 1223 1233 1229 1253 589 1259 738 514 1253 1259 529 714 1259 715 1247 608 1251 750 887 1229 1247 1253 589 1259 738 514 1253 589 1259 738 514 1253 1259 529 714 1259 715 1247 608 1251 750 887 1247 1233 1229 1253 748 1259 866 514 1253 685 1259 857 725 1229 1253 704 1259 760 514 1253 685 1259 844 725 1229 1253 657 1259 751 514 1259 639 1253 721 1251 664 620 1162 495 1278 1148 1290 1287 1150 1151 1287 1150 1151
32814063 1308 1310 1278 1306 1309 1191 1180 1174 1306 1309 1191 1180 1174 1309 1229 1221 1306 1191 1268 1273 8 1265 1245 1223 1233 150 28 1233 168 139 1223 1233 195 28 1233 187 179 65 40 1306 1191 1268 1273 486 1265 1223 1233 588 510 1233 531 510 1017 489 1221 1306 1191 1268 1265 1223 1245 1233 45 28 1233 246 28 1245 1233 36 53 1233 219 214 22 11 1306 1191 1268 1265 1223 1245 1233 645 576 1233 618 699 1245 1233 574 601 1233 683 676 518 539 1181 1185
32810991 1272 1270 1139 1156 1270 1251 1245 1102 1249 1113 1229 1021 1032 1245 1249 1107 1104 1249 1233 1235 1055 1058 1071 1221 58 490 1156
27574190 1211
23378862 1210
30735359 1310 1306 1274 1253 1227 1309 988 1281 1270 1225 1269 942 1233 1235 1239 924 943 922 1235 1239 924 943 922 1233 1235 1239 962 972 1239 966 963 1235 1239 962 972 1239 966 963 992 1159 1309 1005 1281 1270 1225 1269 931 1239 1235 934 923 1235 938 1010 1233 1235 1239 956 953 1239 955 1010 1235 1239 956 953 1239 955 1010 1125 1159 1227 1309 990 1281 1270 1225 1269 932 1235 1282 941 935 922 1239 1235 985 980 1235 979 973 989 1159 1309 1008 1281 1270 1282 1225 1269 937 1235 945 928 1235 959 961 1235 1225 1269 930 927 954 1007 1147 1159 1253 1229 1273 1239 1227 1309 991 1225 949 968 1004 1227 1309 998 1281 1270 1269 1002 1225 952 986 996 1159 1009 1239 1227 1309 997 1225 940 981 1011 1227 1309 994 1001 1006 1225 1239 1227 1309 929 1269 942 1270 1235 924 922 939 1309 929 1269 931 1270 1235 934 923 926 1227 1309 947 1281 1270 1269 942 1235 943 922 946 1159 1309 948 1281 1270 1269 931 1235 944 1010 925 1159 1239 1227 1309 977 1235 962 1270 966 984 1309 976 1235 956 1270 955 983 1227 1309 957 1281 1270 1235 972 963 978 1159 1309 965 1281 1270 1235 953 1010 964 1159 1229 1273 1239 1227 1309 999 1225 951 969 1016 1227 1000 1013 1239 1227 1309 1019 1003 1014 1227 993 1015 1227 1309 1030 1270 1235 1282 1225 950 982 1225 1269 932 935 974 1282 1233 1269 995 1239 1225 922 975 1281 1225 922 971 1159 1269 995 1239 1225 922 975 1281 1225 922 971 1159 1225 1269 932 922 970 987 1309 1030 1270 1282 1281 1225 1269 936 1235 945 928 1235 958 967 1159 1281 1225 1269 933 1235 927 1007 1235 960 1007 1159 1012 1176 1309 1245 1282 1229 1221 1268 1306 111 1273 9 1265 1233 1223 151 96 1223 29 89 120 84 1306 523 1268 1273 524 1265 1223 1233 634 511 1233 530 511 515 526 1221 1306 1029 1268 1265 1223 1233 46 29 1233 37 55 35 43 1306 1029 1268 1265 1223 1233 583 577 1233 521 544 555 526 1229 1221 1268 1306 111 1273 9 1265 1233 1223 151 96 1223 29 89 120 84 1306 523 1268 1273 524 1265 1223 1233 634 511 1233 530 511 515 526 1221 1306 1029 1268 1265 1223 1233 46 29 1233 37 55 35 43 1306 1029 1268 1265 1223 1233 583 577 1233 521 544 555 526 1282 1229 1221 1306 42 1268 1273 9 1265 1233 1223 196 96 1223 29 180 124 39 1306 523 1268 1273 542 1265 1233 533 511 516 527 1221 1306 1029 1268 1265 1233 1278 1223 92 56 1223 126 119 1278 1223 29 55 1223 29 55 21 23 1306 1029 1268 1265 1223 1233 619 700 1233 684 677 517 527 1229 1221 1306 42 1268 1273 9 1265 1233 1223 196 96 1223 29 180 124 39 1306 523 1268 1273 542 1265 1233 533 511 516 527 1221 1306 1029 1268 1265 1233 1278 1223 92 56 1223 126 119 1278 1223 29 55 1223 29 55 21 23 1306 1029 1268 1265 1223 1233 619 700 1233 684 677 517 527 1183
26542079 1274 1268 1278 1251 1259 1266 1119 1253 1118 1117 1253 1121 1266 1120 1239 1098 1099 1259 1122 1266 1123 1253 1124 1239 1097 1100 1221 1223 1272 1144 1266 0 1281 1235 1229 1269 33 1282 1247 1253 160 1259 334 1251 372 347 1253 116 1259 434 1251 1284 1225 452 173 1225 452 173 430 1247 1253 160 1259 334 1251 277 347 1253 116 1259 423 1251 1225 1227 451 305 431 245 1269 175 1284 1253 1247 254 212 1247 1282 1259 345 1251 48 242 1259 345 1251 48 242 1259 257 1251 1225 1227 445 401 439 429 1247 1253 254 1259 345 93 1253 212 1259 257 1251 1225 447 439 429 1282 1269 91 1284 1233 1229 1247 1253 160 1259 334 1251 277 347 1253 217 1259 314 1251 1225 131 415 406 1247 1253 254 1259 345 1251 48 242 1253 20 1259 225 1251 1225 131 335 326 1229 1247 1253 160 1259 334 1251 277 347 1253 217 1259 314 1251 1225 131 415 406 1247 1253 254 1259 345 1251 48 242 1253 20 1259 225 1251 1225 131 335 326 1233 1229 1247 1253 160 1259 334 251 1253 217 1259 314 1251 1225 131 415 406 1247 1253 254 1259 345 93 1253 20 1259 225 1251 1225 131 335 326 1229 1247 1253 160 1259 334 76 1253 217 1259 314 1251 1225 131 415 406 1247 1253 254 1259 345 93 1253 20 1259 225 1251 1225 131 335 326 1269 91 1284 1233 1229 1247 1253 160 1259 334 1251 277 347 1253 217 1259 300 1251 1239 1225 130 318 416 397 1247 1253 254 1259 345 1251 48 242 1253 20 1259 197 1251 1225 1227 129 407 322 311 1229 1247 1253 160 1259 334 1251 277 347 1253 217 1259 300 1251 1227 1225 129 459 422 397 1247 1253 254 1259 345 1251 48 242 1253 20 1259 197 1251 1225 1227 129 422 322 311 1233 1229 1247 1253 160 1259 334 251 1253 217 1259 300 1251 1225 202 319 397 1247 1253 254 1259 345 93 1253 20 1259 197 1251 1225 202 322 311 1229 1247 1253 160 1259 334 76 1253 217 1259 300 1251 1225 202 319 397 1247 1253 254 1259 345 93 1253 20 1259 197 1251 1225 202 322 311 1235 1282 1269 102 1229 1247 1253 160 1259 334 1251 372 347 1253 116 1259 434 1251 1239 454 365 430 1247 1253 254 1259 345 1251 48 242 1253 212 1259 257 1251 1239 448 383 429 1269 102 1229 1247 1253 160 1259 334 1251 277 347 1253 116 1259 423 1251 1225 453 431 245 1247 1253 254 1259 345 1251 48 242 1253 212 1259 257 1251 1225 446 439 429 1233 1290 1287 1229 1247 1253 160 1259 334 1251 277 347 1253 217 1259 312 1251 1225 1282 1284 1269 33 131 132 85 414 397 1247 1253 254 1259 345 1251 48 243 1253 20 1259 197 1251 1239 66 327 311 3 1287 88 3 1229 1247 1253 160 1259 334 1251 277 347 1287 1253 217 1259 312 1251 1225 1282 1284 1269 33 131 132 85 414 397 3 1247 1253 254 1259 345 1251 48 348 1287 1253 20 1259 197 1251 1225 1282 1284 1269 91 131 132 85 322 311 3 1270 1229 1290 1287 1282 1281 1284 1272 1144 1269 5 1235 1253 176 1247 1259 136 1251 479 436 1259 435 1251 1225 463 204 433 1253 176 1247 1259 136 1251 425 436 1259 408 1251 1225 472 329 462 1272 1144 1269 5 1235 1253 176 1247 1259 136 283 1259 435 1251 443 433 1253 176 1247 1259 136 283 1259 408 1251 471 462 1235 1269 5 1247 1253 176 1259 136 1251 479 436 1253 176 1259 435 1251 1239 465 141 433 1269 5 1247 1253 176 1259 136 1251 425 436 1253 176 1259 408 1251 1225 473 330 462 1281 1235 1272 1144 1269 5 1253 176 1259 256 1284 1251 1247 442 1227 387 206 361 1247 283 1251 443 361 1272 1144 1269 5 1253 176 1259 256 1284 1247 1251 442 436 1251 1225 470 328 361 1247 283 1251 471 361 1235 1269 5 1247 1253 176 1259 136 1251 442 436 1253 176 1259 256 1251 1225 464 205 361 1269 5 1247 1253 176 1259 136 1251 442 436 1253 176 1259 256 1251 1225 473 330 361 98 1287 97 98 1281 1235 1259 1269 57 1284 1247 223 315 1247 223 315 1269 115 1284 1247 1253 332 1282 1251 317 411 1251 363 411 1253 417 1251 1225 374 469 461 1247 1253 332 262 1253 418 1251 375 461 1282 1269 113 1284 1253 1247 222 293 1247 1259 223 1251 363 411 1259 349 1251 1227 427 355 456 1239 1287 1253 169 1259 272 1247 262 354 114 1247 216 200 1269 113 1284 1253 1247 222 293 1247 1259 223 1251 363 411 1259 376 1251 1225 1227 426 355 457 450 1239 1287 1253 169 1259 272 1247 262 354 114 1247 216 200 1235 1282 1269 83 1247 1253 222 1287 1259 223 1251 317 411 69 1253 337 1259 315 1251 1225 374 469 461 1269 83 1247 1253 222 1287 1259 223 1251 363 411 69 1253 337 1259 315 1251 1225 374 469 461 1272 1144 1247 1290 1287 1253 222 1259 223 1251 363 411 70 135 1290 1287 1253 293 1259 376 1251 1225 1282 481 438 457 450 103 194 1233 1290 1287 1282 1281 1229 182 185 1229 182 185 1281 1229 182 185 1229 182 185 100 101 1281 1282 1269 34 1229 193 178 1269 34 1229 193 178 1282 1269 34 1229 193 178 1269 34 1229 193 178 1290 1287 1266 491 1281 1223 1282 1269 485 1229 1270 1247 1235 1253 568 1284 1259 690 1251 1225 789 749 566 1259 690 513 1253 568 1284 1259 690 1251 1225 781 749 566 1259 690 513 1235 1253 716 1284 1259 882 1251 1227 790 889 746 1259 882 513 1253 678 1284 1259 739 1251 1225 580 679 653 1259 739 513 536 1270 1247 1253 622 1235 1284 1259 557 1251 848 638 1259 557 609 1284 1259 557 1251 764 638 1259 557 609 1235 1253 795 1284 1259 875 1251 1225 770 753 903 1259 875 1251 665 903 1253 667 1284 1259 719 1251 1225 829 635 863 1259 719 1251 830 863 1233 680 600 1269 485 1284 1229 1235 1259 590 1253 737 1251 1247 1225 789 749 1225 789 888 535 1259 590 1253 737 1251 1225 580 807 535 1235 1253 1259 529 714 1259 682 1251 1247 1225 692 573 1227 771 754 806 1253 1259 529 714 1259 682 1251 1225 847 874 806 1270 1229 1235 1253 589 1247 1259 690 513 1259 886 513 1253 589 1247 1259 690 513 1259 743 513 1235 1253 1259 529 714 1259 682 1247 609 1251 665 806 1253 1259 529 714 1247 1259 557 609 1259 682 1251 830 806 1233 1229 536 680 1229 536 600 1282 1269 918 1229 1270 1235 1253 652 1247 1284 1259 562 1251 1225 580 694 637 1259 562 513 1284 1259 818 1251 1225 580 838 712 1259 818 513 1253 652 1247 1284 1259 562 1251 1225 781 694 637 1259 562 513 1284 1259 788 1251 1225 580 756 776 1259 788 513 564 1270 1247 1235 1253 685 1284 1259 758 1251 1225 850 820 868 1259 758 724 1253 685 1284 1259 758 1251 894 868 1259 758 724 1235 1253 792 1284 1259 836 1251 1225 761 709 902 1259 836 1251 763 902 1253 773 1284 1259 811 1251 1227 883 860 897 1259 811 1251 885 897 599 1269 918 1229 1270 1235 1253 652 1259 718 1251 1247 1225 508 695 1225 508 837 554 1253 652 1259 718 1284 1251 1247 1225 781 694 1225 580 755 554 513 564 1270 1235 1253 625 1259 674 1251 1247 1225 851 821 1239 762 891 797 1253 625 1259 674 1251 1225 768 812 797 599 1223 1282 1269 485 1229 1270 1247 1253 568 1259 690 1284 1235 1251 1225 789 749 566 1251 1225 781 749 566 513 1235 1253 716 1259 882 1251 1239 791 890 746 1253 678 1259 739 1251 1239 582 843 653 536 1270 1247 1253 622 1235 1259 557 1251 848 638 1259 557 1251 764 638 1235 1253 795 1259 875 1251 1239 772 835 903 1253 667 1259 719 1251 1225 847 874 863 1233 680 600 1269 485 1284 1229 1235 1247 1253 568 1259 690 1251 1225 789 749 566 1253 716 1259 590 1251 1225 789 888 535 1247 1253 568 1259 690 1251 1225 781 749 566 1253 678 1259 590 1251 1225 580 807 535 1235 1247 1253 622 1259 557 1251 849 638 1253 795 1259 682 1251 1225 770 874 806 1247 1253 622 1259 557 1251 765 638 1253 667 1259 682 1251 1225 829 874 806 1270 1229 1235 1247 1253 568 1259 690 513 1253 716 1259 886 513 1247 1253 568 1259 690 513 1253 678 1259 743 513 1235 1247 1253 622 1259 557 609 1259 813 1253 795 1251 665 806 1247 1253 622 1259 557 609 1253 667 1259 682 1251 830 806 1233 1229 536 680 1229 536 600 1282 1269 918 1229 1270 1235 1247 1253 652 1259 562 1251 1225 509 695 637 1253 652 1259 818 1251 1239 582 839 712 1247 1253 652 1259 562 1251 1225 509 695 637 1259 803 1251 1253 652 1239 582 832 554 564 1270 1247 1235 1253 685 1259 758 1251 1225 851 821 868 1253 685 1259 758 1251 894 868 1235 1253 792 1259 836 1251 1239 762 879 902 1253 773 1259 811 1251 1239 884 548 897 599 1269 918 1229 1270 1235 1247 1253 652 1259 562 1251 1225 508 695 637 1253 652 1259 718 1251 1225 508 837 712 1247 1253 652 1259 562 1251 1225 508 695 637 1259 803 1251 1253 652 1225 508 757 554 564 1270 1235 1247 1253 685 1259 758 1251 1225 851 821 868 1253 792 1259 674 1251 1225 768 812 797 1247 1253 685 1259 758 1251 895 868 1253 773 1259 674 1251 1225 768 812 797 599 494 1287 497 494 1278 1148 1290 1287 1150 1146 1287 1150 1146 1162
28637183 1308 1268 1278 1270 1266 1129 1274 1233 1272 1049 1235 1290 1247 1052 1259 1060 1047 1221 90 552 1290 1247 1259 1051 1061 1259 1048 1223 1265 917 916 920 1221 147 631 1272 1066 1235 1290 1247 1259 1070 1065 1259 1072 1221 228 534 1221 148 632 1259 1069 1247 1065 1221 25 556 1161 1135 1290 1235 1223 1221 1272 1143 1266 51 1274 1247 1233 1287 1229 1259 172 1251 1241 109 455 278 1259 353 1251 1241 109 385 165 63 1229 1259 78 1251 1241 403 307 145 1259 159 1251 1241 403 167 266 1229 1287 1259 122 1251 1241 316 1265 1261 480 381 162 264 67 1287 1259 356 1251 1241 306 1265 1257 240 478 285 378 211 1161 1287 1265 1272 1143 1229 1274 1247 1259 569 1251 1257 617 1241 880 1288 825 1261 787 616 567 1259 729 1251 1261 1241 869 1257 855 872 845 831 1161 1247 1259 623 1251 1241 705 1257 484 779 520 1259 822 1251 1261 1241 794 1257 612 909 767 841 537 597 1247 1221 1287 1274 1229 1272 1143 1259 276 1251 1241 241 1257 333 482 369 1272 1143 1259 224 1251 1241 389 299 261 1161 6 1287 1272 1143 1229 1274 1259 741 1251 1257 561 1241 876 1288 736 1261 596 592 593 1161 1259 686 1251 1237 814 1257 603 1241 877 859 656 1114 1221 1287 1274 1233 1229 1259 271 1272 1143 1251 1241 203 1257 449 476 368 1259 344 1272 1143 1251 1241 203 1257 384 468 367 1229 1259 271 1272 1143 1251 1241 308 1257 449 476 368 1259 344 1272 1143 1251 1241 308 1257 384 468 367 1161 128 1287 1272 1143 1229 1274 1259 636 1251 1261 1241 865 1257 778 595 774 713 1161 1259 808 1251 1257 752 1241 893 1261 907 702 759 919 1223 1221 1272 1143 1266 52 1274 1247 1229 1287 1259 161 1251 1241 325 235 265 1114 1259 255 1251 1241 234 167 166 1287 1229 1259 232 1251 1265 1241 331 1257 350 49 163 339 1259 149 1251 1265 1241 313 1257 269 49 107 248 31 1161 1287 1265 1272 1143 1229 1274 1247 1259 569 1251 1257 617 1241 862 1288 825 1261 596 616 567 1259 696 1251 1257 708 1241 796 1288 629 1261 596 669 799 1161 1247 1259 623 1251 1241 575 1237 840 1257 484 779 520 1259 681 1251 1257 572 1241 658 1261 900 655 649 519 598 1247 1221 1233 1287 1229 1274 1259 276 1272 1143 1251 1241 291 391 369 1161 1272 1143 1259 224 1251 1241 291 299 261 6 1272 1143 1229 1274 1259 233 1251 1241 458 227 238 1161 1259 233 1251 1241 410 227 359 1287 1272 1143 1229 1274 1259 741 1251 1237 1233 1257 561 742 1257 561 742 1257 561 1241 805 1288 736 1263 740 560 593 1161 1259 686 1251 1237 1257 603 666 1257 603 1241 828 859 656 1114 1221 1287 1274 1229 1272 1143 1259 342 1251 1241 138 1257 432 1261 460 364 428 1272 1143 1259 310 1251 1241 340 1257 360 1261 323 273 346 1161 110 1287 1272 1143 1233 1274 1229 1259 804 1251 1257 731 1241 640 1288 735 1261 596 720 775 1259 785 1251 1257 717 1241 710 1261 819 660 722 1161 1274 1229 1259 804 1251 1257 731 1241 581 1288 735 1261 596 720 775 1259 785 1251 1257 717 1241 689 1261 899 660 722 1161 615 1287 1163 1164 1265 1278 1154 1287 1149 1164 1132 1268 1221 1278 1270 15 16 1270 1290 1265 1274 1229 1247 1233 1272 125 1223 1235 1241 80 1237 79 1239 1259 395 1251 1225 419 279 373 190 1241 267 1237 366 1239 1259 60 1225 421 388 380 1235 1241 133 1237 38 1259 413 1251 1225 303 209 382 1241 357 1237 379 1239 1259 68 1225 477 123 292 1272 7 1223 1235 1241 80 1237 79 1239 1259 287 1251 1225 419 398 282 320 1241 267 1237 366 1239 1259 236 1225 420 388 380 1235 1241 133 1237 38 1259 396 1251 1225 303 4 437 1241 357 1237 379 1239 1259 154 1225 483 123 292 1233 1272 7 1223 1235 1241 80 1237 79 1225 1259 290 1269 252 1239 412 190 99 1241 231 1237 338 1225 1259 87 1269 146 1227 59 304 244 1235 1241 133 1237 38 1259 324 1251 1225 303 209 377 1241 218 1237 170 1225 1259 226 1227 399 108 82 1223 1235 1241 80 1272 7 1237 79 1239 1259 371 1251 1225 405 398 296 320 1241 231 1237 338 1272 7 1225 1259 156 1269 146 1227 59 304 244 1235 1241 133 1272 7 1237 38 1259 157 1251 1225 303 4 377 1241 218 1237 170 1272 7 1225 1259 247 1227 444 108 82 1247 1233 1272 142 1223 1235 1241 237 1237 164 1225 1259 394 1269 466 1251 1227 59 386 393 117 1241 155 1237 400 1227 1259 60 1225 59 402 294 1235 1241 321 1237 183 1225 1259 413 392 186 1241 343 1237 289 1225 1259 68 1227 474 288 286 1272 10 1223 1235 1241 274 1237 104 1225 1259 287 1269 181 1251 1227 59 409 281 229 1241 155 1237 249 1227 1259 189 1225 59 402 294 1235 1241 221 1237 183 1225 1259 396 392 201 1241 343 1237 289 1225 1259 153 1227 475 288 286 1233 1272 10 1223 1235 1241 237 1237 104 1225 1259 290 1269 441 1227 59 386 117 1241 341 1237 390 1225 1259 87 1269 191 1227 59 210 268 1235 1241 321 1237 183 1225 1259 467 392 186 1241 309 1237 260 1225 1259 226 1227 399 336 253 1272 10 1223 1235 1241 274 1237 104 1225 1259 370 1269 181 1227 59 409 229 1241 341 1237 295 1225 1259 156 1269 270 1227 59 210 268 1235 1241 221 1237 183 1225 1259 157 392 201 1241 309 1237 260 1225 1259 247 1227 404 336 253 1141 26 27 18 1278 1270 504 502 1273 1270 528 501 1290 1265 1229 1233 1223 1235 1247 1241 565 1237 627 1259 861 783 1241 565 1237 627 1259 672 783 1247 1274 1241 610 1272 613 1237 726 1259 662 1270 1225 906 846 915 864 1274 1241 697 1237 800 1259 605 1270 1225 1272 793 538 815 911 732 1247 1235 1241 641 1237 728 1259 861 586 1270 1241 823 1237 842 1259 663 1274 1239 905 707 1141 675 1235 1241 641 1237 728 1259 672 586 1270 1241 633 1237 711 1272 870 1274 1259 605 1225 538 733 1141 559 1223 1247 1272 1270 570 571 1270 1235 1241 650 1237 744 1259 594 896 1241 611 1237 727 1259 614 1274 1225 906 846 1141 505 1272 1270 628 505 1235 1241 651 1237 745 1259 693 1270 896 505 1270 1241 698 1237 801 1274 1259 606 1225 538 815 1141 505 1247 1272 558 1270 1235 1241 816 1237 643 1259 594 586 1241 823 1237 842 1259 614 1274 1225 908 706 1141 563 1272 642 1235 1241 817 1237 644 1259 693 586 1270 1241 633 1237 711 1274 1259 606 1225 538 733 1141 559 1233 1223 1270 1235 1247 1241 626 1237 703 1259 873 777 1241 626 1237 703 1259 898 777 1247 1241 734 1272 701 1237 834 1259 784 1225 904 892 1241 802 1237 878 1259 654 1225 1272 691 1227 853 730 881 646 1235 1247 1241 602 1237 824 1259 873 1270 854 780 1241 602 1237 824 1259 867 688 1272 1270 549 550 1270 1247 1241 809 1237 833 1259 784 1225 901 852 1241 786 1237 810 1259 654 1227 1225 769 798 827 547 1223 1270 1287 1235 1247 1241 591 1272 668 1237 747 1259 659 858 1241 591 1272 871 1237 747 1259 766 858 1247 1241 734 1272 671 1237 834 1259 673 1225 904 892 1241 802 1237 878 1259 621 1225 1272 691 1227 853 730 881 670 630 1247 1272 1270 647 648 1270 1235 1241 687 1237 723 1259 659 782 1241 809 1237 833 1259 673 1225 901 852 551 1235 1270 1241 687 1272 856 1237 723 1259 766 782 551 1270 1241 786 1237 810 1259 621 1225 1272 549 1227 769 827 826 547 493 1165 1278 1153 1290 1265 1273 1145 1287 1272 1270 1138 1127 1233 1247 1235 1241 1056 1050 1241 1057 1223 913 921 1235 1241 1053 1050 1241 1059 1221 71 661 1247 1235 1068 1241 1062 1064 1235 1241 1067 1074 1241 1063 1221 105 661 1126 1130 1165
7657454 1272 1270 1140 1157 1270 1255 1245 1249 1109 1103 1249 1233 1235 1229 1024 1028 1229 1022 1028 1235 1229 1027 1028 1229 1026 1028 1233 1054 1073 1245 1249 1108 1116 1249 1110 1116 1157
24424447 1270 1245 1249 1101 1272 1105 1261 1229 1020 1031 1106 1249 1272 1111 1229 1018 1261 1221 50 607 1034 1272 1111 1233 1235 1221 73 541 1229 1025 1035 1235 1221 112 624 1229 1023 1033 1157
23902638 1208
"

run_cmd Lean.Elab.Command.liftCoreM do
  let entries ← numbers rowData
  let facts := entries.map (fun x => x.extract 0 3)
  let rows := entries.map (fun x => x.extract 3 x.size)
  let sums ← padded rows (← numbers sumData)
  Dual.generate rows sums
  Tree.generate facts sums (← numbers treeData)

end T20.Compact

namespace T20

theorem a622690 : ∀ m : Model, Hit m.absent 622690 :=
  b622690

theorem a1245380 : ∀ m : Model, Hit m.absent 1245380 :=
  b1245380

theorem a1736870 : ∀ m : Model, Hit m.absent 1736870 :=
  b1736870

theorem a2490760 : ∀ m : Model, Hit m.absent 2490760 :=
  permute_hit 1 b622690 (by unfold Carries; decide +kernel)

theorem a3473740 : ∀ m : Model, Hit m.absent 3473740 :=
  permute_hit 1 b1736870 (by unfold Carries; decide +kernel)

theorem a3965422 : ∀ m : Model, Hit m.absent 3965422 :=
  b3965422

theorem a4030894 : ∀ m : Model, Hit m.absent 4030894 :=
  b4030894

theorem a4096366 : ∀ m : Model, Hit m.absent 4096366 :=
  permute_hit 1 b4030894 (by unfold Carries; decide +kernel)

theorem a4161838 : ∀ m : Model, Hit m.absent 4161838 :=
  permute_hit 4 b32913672 (by unfold Carries; decide +kernel)

theorem a4359846 : ∀ m : Model, Hit m.absent 4359846 :=
  b4359846

theorem a4916868 : ∀ m : Model, Hit m.absent 4916868 :=
  b4916868

theorem a5342754 : ∀ m : Model, Hit m.absent 5342754 :=
  permute_hit 2 b1736870 (by unfold Carries; decide +kernel)

theorem a5768768 : ∀ m : Model, Hit m.absent 5768768 :=
  permute_hit 2 b1245380 (by unfold Carries; decide +kernel)

theorem a6653742 : ∀ m : Model, Hit m.absent 6653742 :=
  b6653742

theorem a6719278 : ∀ m : Model, Hit m.absent 6719278 :=
  b6719278

theorem a6784810 : ∀ m : Model, Hit m.absent 6784810 :=
  b6784810

theorem a7112558 : ∀ m : Model, Hit m.absent 7112558 :=
  permute_hit 5 b21905224 (by unfold Carries; decide +kernel)

theorem a7145228 : ∀ m : Model, Hit m.absent 7145228 :=
  b7145228

theorem a7210824 : ∀ m : Model, Hit m.absent 7210824 :=
  b7210824

theorem a7657454 : ∀ m : Model, Hit m.absent 7657454 :=
  b7657454

theorem a8181678 : ∀ m : Model, Hit m.absent 8181678 :=
  permute_hit 5 b22952937 (by unfold Carries; decide +kernel)

theorem a8719692 : ∀ m : Model, Hit m.absent 8719692 :=
  permute_hit 1 b4359846 (by unfold Carries; decide +kernel)

theorem a9276718 : ∀ m : Model, Hit m.absent 9276718 :=
  permute_hit 1 b6719278 (by unfold Carries; decide +kernel)

theorem a9342254 : ∀ m : Model, Hit m.absent 9342254 :=
  permute_hit 1 b6653742 (by unfold Carries; decide +kernel)

theorem a9407786 : ∀ m : Model, Hit m.absent 9407786 :=
  permute_hit 1 b6784810 (by unfold Carries; decide +kernel)

theorem a9833736 : ∀ m : Model, Hit m.absent 9833736 :=
  permute_hit 3 b1736870 (by unfold Carries; decide +kernel)

theorem a10284526 : ∀ m : Model, Hit m.absent 10284526 :=
  permute_hit 1 b7657454 (by unfold Carries; decide +kernel)

theorem a10685508 : ∀ m : Model, Hit m.absent 10685508 :=
  permute_hit 1 b4916868 (by unfold Carries; decide +kernel)

theorem a11111586 : ∀ m : Model, Hit m.absent 11111586 :=
  permute_hit 1 b7210824 (by unfold Carries; decide +kernel)

theorem a11176998 : ∀ m : Model, Hit m.absent 11176998 :=
  permute_hit 1 b7145228 (by unfold Carries; decide +kernel)

theorem a11308462 : ∀ m : Model, Hit m.absent 11308462 :=
  permute_hit 4 b21905224 (by unfold Carries; decide +kernel)

theorem a11537536 : ∀ m : Model, Hit m.absent 11537536 :=
  permute_hit 3 b1245380 (by unfold Carries; decide +kernel)

theorem a12381550 : ∀ m : Model, Hit m.absent 12381550 :=
  permute_hit 4 b22952937 (by unfold Carries; decide +kernel)

theorem a12946222 : ∀ m : Model, Hit m.absent 12946222 :=
  b12946222

theorem a13011758 : ∀ m : Model, Hit m.absent 13011758 :=
  permute_hit 1 b12946222 (by unfold Carries; decide +kernel)

theorem a13077290 : ∀ m : Model, Hit m.absent 13077290 :=
  b13077290

theorem a13405038 : ∀ m : Model, Hit m.absent 13405038 :=
  permute_hit 5 b21839628 (by unfold Carries; decide +kernel)

theorem a13437708 : ∀ m : Model, Hit m.absent 13437708 :=
  b13437708

theorem a13503304 : ∀ m : Model, Hit m.absent 13503304 :=
  permute_hit 5 b7145228 (by unfold Carries; decide +kernel)

theorem a13930286 : ∀ m : Model, Hit m.absent 13930286 :=
  permute_hit 4 b18692940 (by unfold Carries; decide +kernel)

theorem a14781090 : ∀ m : Model, Hit m.absent 14781090 :=
  permute_hit 4 b7145228 (by unfold Carries; decide +kernel)

theorem a14846502 : ∀ m : Model, Hit m.absent 14846502 :=
  permute_hit 1 b13437708 (by unfold Carries; decide +kernel)

theorem a14977966 : ∀ m : Model, Hit m.absent 14977966 :=
  permute_hit 4 b21839628 (by unfold Carries; decide +kernel)

theorem a15207104 : ∀ m : Model, Hit m.absent 15207104 :=
  permute_hit 4 b4916868 (by unfold Carries; decide +kernel)

theorem a15403588 : ∀ m : Model, Hit m.absent 15403588 :=
  b15403588

theorem a15403652 : ∀ m : Model, Hit m.absent 15403652 :=
  permute_hit 1 b15403588 (by unfold Carries; decide +kernel)

theorem a15404548 : ∀ m : Model, Hit m.absent 15404548 :=
  permute_hit 4 b15403588 (by unfold Carries; decide +kernel)

theorem a16571758 : ∀ m : Model, Hit m.absent 16571758 :=
  permute_hit 1 b16574382 (by unfold Carries; decide +kernel)

theorem a16574382 : ∀ m : Model, Hit m.absent 16574382 :=
  b16574382

theorem a17284078 : ∀ m : Model, Hit m.absent 17284078 :=
  permute_hit 4 b27574190 (by unfold Carries; decide +kernel)

theorem a17742766 : ∀ m : Model, Hit m.absent 17742766 :=
  permute_hit 5 b23378862 (by unfold Carries; decide +kernel)

theorem a17775500 : ∀ m : Model, Hit m.absent 17775500 :=
  permute_hit 2 b21839628 (by unfold Carries; decide +kernel)

theorem a18219007 : ∀ m : Model, Hit m.absent 18219007 :=
  permute_hit 5 b26542079 (by unfold Carries; decide +kernel)

theorem a18284543 : ∀ m : Model, Hit m.absent 18284543 :=
  permute_hit 4 b26542079 (by unfold Carries; decide +kernel)

theorem a18349934 : ∀ m : Model, Hit m.absent 18349934 :=
  permute_hit 5 b28622703 (by unfold Carries; decide +kernel)

theorem a18349998 : ∀ m : Model, Hit m.absent 18349998 :=
  permute_hit 4 b28622703 (by unfold Carries; decide +kernel)

theorem a18350075 : ∀ m : Model, Hit m.absent 18350075 :=
  permute_hit 4 b28637183 (by unfold Carries; decide +kernel)

theorem a18677759 : ∀ m : Model, Hit m.absent 18677759 :=
  permute_hit 3 b26542079 (by unfold Carries; decide +kernel)

theorem a18692940 : ∀ m : Model, Hit m.absent 18692940 :=
  b18692940

theorem a18743231 : ∀ m : Model, Hit m.absent 18743231 :=
  permute_hit 3 b30735359 (by unfold Carries; decide +kernel)

theorem a18759657 : ∀ m : Model, Hit m.absent 18759657 :=
  permute_hit 5 b7657454 (by unfold Carries; decide +kernel)

theorem a18791278 : ∀ m : Model, Hit m.absent 18791278 :=
  permute_hit 3 b27049774 (by unfold Carries; decide +kernel)

theorem a18808798 : ∀ m : Model, Hit m.absent 18808798 :=
  permute_hit 5 b24424447 (by unfold Carries; decide +kernel)

theorem a18874174 : ∀ m : Model, Hit m.absent 18874174 :=
  permute_hit 5 b32815999 (by unfold Carries; decide +kernel)

theorem a18874282 : ∀ m : Model, Hit m.absent 18874282 :=
  permute_hit 5 b32814063 (by unfold Carries; decide +kernel)

theorem a18874314 : ∀ m : Model, Hit m.absent 18874314 :=
  permute_hit 5 b32810991 (by unfold Carries; decide +kernel)

theorem a19118694 : ∀ m : Model, Hit m.absent 19118694 :=
  permute_hit 3 b21839628 (by unfold Carries; decide +kernel)

theorem a19250030 : ∀ m : Model, Hit m.absent 19250030 :=
  permute_hit 4 b23378862 (by unfold Carries; decide +kernel)

theorem a19413696 : ∀ m : Model, Hit m.absent 19413696 :=
  permute_hit 4 b4359846 (by unfold Carries; decide +kernel)

theorem a19511970 : ∀ m : Model, Hit m.absent 19511970 :=
  permute_hit 4 b6719278 (by unfold Carries; decide +kernel)

theorem a19577382 : ∀ m : Model, Hit m.absent 19577382 :=
  permute_hit 2 b12946222 (by unfold Carries; decide +kernel)

theorem a19610116 : ∀ m : Model, Hit m.absent 19610116 :=
  permute_hit 2 b13437708 (by unfold Carries; decide +kernel)

theorem a19708782 : ∀ m : Model, Hit m.absent 19708782 :=
  permute_hit 1 b19708846 (by unfold Carries; decide +kernel)

theorem a19708846 : ∀ m : Model, Hit m.absent 19708846 :=
  b19708846

theorem a19741452 : ∀ m : Model, Hit m.absent 19741452 :=
  permute_hit 3 b12946222 (by unfold Carries; decide +kernel)

theorem a19807048 : ∀ m : Model, Hit m.absent 19807048 :=
  permute_hit 5 b6719278 (by unfold Carries; decide +kernel)

theorem a19905322 : ∀ m : Model, Hit m.absent 19905322 :=
  b19905322

theorem a20037618 : ∀ m : Model, Hit m.absent 20037618 :=
  permute_hit 4 b7657454 (by unfold Carries; decide +kernel)

theorem a20101798 : ∀ m : Model, Hit m.absent 20101798 :=
  permute_hit 1 b18692940 (by unfold Carries; decide +kernel)

theorem a20250623 : ∀ m : Model, Hit m.absent 20250623 :=
  permute_hit 2 b26542079 (by unfold Carries; decide +kernel)

theorem a20298670 : ∀ m : Model, Hit m.absent 20298670 :=
  permute_hit 2 b27049774 (by unfold Carries; decide +kernel)

theorem a20315887 : ∀ m : Model, Hit m.absent 20315887 :=
  permute_hit 4 b24424447 (by unfold Carries; decide +kernel)

theorem a20381567 : ∀ m : Model, Hit m.absent 20381567 :=
  permute_hit 2 b30735359 (by unfold Carries; decide +kernel)

theorem a20446954 : ∀ m : Model, Hit m.absent 20446954 :=
  permute_hit 4 b32810991 (by unfold Carries; decide +kernel)

theorem a20447023 : ∀ m : Model, Hit m.absent 20447023 :=
  permute_hit 4 b32815999 (by unfold Carries; decide +kernel)

theorem a20447082 : ∀ m : Model, Hit m.absent 20447082 :=
  permute_hit 4 b32814063 (by unfold Carries; decide +kernel)

theorem a21348142 : ∀ m : Model, Hit m.absent 21348142 :=
  permute_hit 3 b23378862 (by unfold Carries; decide +kernel)

theorem a21412782 : ∀ m : Model, Hit m.absent 21412782 :=
  permute_hit 5 b19708846 (by unfold Carries; decide +kernel)

theorem a21413678 : ∀ m : Model, Hit m.absent 21413678 :=
  permute_hit 3 b19708846 (by unfold Carries; decide +kernel)

theorem a21445068 : ∀ m : Model, Hit m.absent 21445068 :=
  permute_hit 2 b21905224 (by unfold Carries; decide +kernel)

theorem a21479210 : ∀ m : Model, Hit m.absent 21479210 :=
  permute_hit 3 b23902638 (by unfold Carries; decide +kernel)

theorem a21806958 : ∀ m : Model, Hit m.absent 21806958 :=
  permute_hit 1 b27574190 (by unfold Carries; decide +kernel)

theorem a21839628 : ∀ m : Model, Hit m.absent 21839628 :=
  b21839628

theorem a21905224 : ∀ m : Model, Hit m.absent 21905224 :=
  b21905224

theorem a21936558 : ∀ m : Model, Hit m.absent 21936558 :=
  permute_hit 5 b23902638 (by unfold Carries; decide +kernel)

theorem a22347775 : ∀ m : Model, Hit m.absent 22347775 :=
  permute_hit 1 b26542079 (by unfold Carries; decide +kernel)

theorem a22363599 : ∀ m : Model, Hit m.absent 22363599 :=
  permute_hit 3 b7657454 (by unfold Carries; decide +kernel)

theorem a22395758 : ∀ m : Model, Hit m.absent 22395758 :=
  permute_hit 5 b27049774 (by unfold Carries; decide +kernel)

theorem a22413308 : ∀ m : Model, Hit m.absent 22413308 :=
  permute_hit 3 b24424447 (by unfold Carries; decide +kernel)

theorem a22429064 : ∀ m : Model, Hit m.absent 22429064 :=
  permute_hit 3 b3965422 (by unfold Carries; decide +kernel)

theorem a22494543 : ∀ m : Model, Hit m.absent 22494543 :=
  permute_hit 2 b22952937 (by unfold Carries; decide +kernel)

theorem a22526955 : ∀ m : Model, Hit m.absent 22526955 :=
  permute_hit 5 b29161390 (by unfold Carries; decide +kernel)

theorem a22527869 : ∀ m : Model, Hit m.absent 22527869 :=
  permute_hit 3 b24965039 (by unfold Carries; decide +kernel)

theorem a22854654 : ∀ m : Model, Hit m.absent 22854654 :=
  permute_hit 3 b28622703 (by unfold Carries; decide +kernel)

theorem a22855614 : ∀ m : Model, Hit m.absent 22855614 :=
  permute_hit 1 b28622703 (by unfold Carries; decide +kernel)

theorem a22871551 : ∀ m : Model, Hit m.absent 22871551 :=
  permute_hit 1 b28637183 (by unfold Carries; decide +kernel)

theorem a22920638 : ∀ m : Model, Hit m.absent 22920638 :=
  permute_hit 3 b32814063 (by unfold Carries; decide +kernel)

theorem a22920700 : ∀ m : Model, Hit m.absent 22920700 :=
  permute_hit 3 b32810991 (by unfold Carries; decide +kernel)

theorem a22936510 : ∀ m : Model, Hit m.absent 22936510 :=
  permute_hit 3 b32815999 (by unfold Carries; decide +kernel)

theorem a22952937 : ∀ m : Model, Hit m.absent 22952937 :=
  b22952937

theorem a22986095 : ∀ m : Model, Hit m.absent 22986095 :=
  permute_hit 3 b29161390 (by unfold Carries; decide +kernel)

theorem a23002063 : ∀ m : Model, Hit m.absent 23002063 :=
  permute_hit 5 b24965039 (by unfold Carries; decide +kernel)

theorem a23018443 : ∀ m : Model, Hit m.absent 23018443 :=
  permute_hit 5 b16574382 (by unfold Carries; decide +kernel)

theorem a23018861 : ∀ m : Model, Hit m.absent 23018861 :=
  permute_hit 3 b16574382 (by unfold Carries; decide +kernel)

theorem a23051054 : ∀ m : Model, Hit m.absent 23051054 :=
  permute_hit 3 b33340206 (by unfold Carries; decide +kernel)

theorem a23051178 : ∀ m : Model, Hit m.absent 23051178 :=
  permute_hit 5 b33338286 (by unfold Carries; decide +kernel)

theorem a23051566 : ∀ m : Model, Hit m.absent 23051566 :=
  permute_hit 3 b33338286 (by unfold Carries; decide +kernel)

theorem a23181986 : ∀ m : Model, Hit m.absent 23181986 :=
  permute_hit 4 b6653742 (by unfold Carries; decide +kernel)

theorem a23247398 : ∀ m : Model, Hit m.absent 23247398 :=
  permute_hit 4 b12946222 (by unfold Carries; decide +kernel)

theorem a23279684 : ∀ m : Model, Hit m.absent 23279684 :=
  permute_hit 3 b7145228 (by unfold Carries; decide +kernel)

theorem a23378862 : ∀ m : Model, Hit m.absent 23378862 :=
  b23378862

theorem a23411020 : ∀ m : Model, Hit m.absent 23411020 :=
  permute_hit 3 b6653742 (by unfold Carries; decide +kernel)

theorem a23575338 : ∀ m : Model, Hit m.absent 23575338 :=
  b23575338

theorem a23705762 : ∀ m : Model, Hit m.absent 23705762 :=
  permute_hit 4 b6784810 (by unfold Carries; decide +kernel)

theorem a23771174 : ∀ m : Model, Hit m.absent 23771174 :=
  permute_hit 2 b13077290 (by unfold Carries; decide +kernel)

theorem a23902638 : ∀ m : Model, Hit m.absent 23902638 :=
  b23902638

theorem a23968046 : ∀ m : Model, Hit m.absent 23968046 :=
  permute_hit 4 b23575338 (by unfold Carries; decide +kernel)

theorem a24131712 : ∀ m : Model, Hit m.absent 24131712 :=
  permute_hit 5 b1736870 (by unfold Carries; decide +kernel)

theorem a24424447 : ∀ m : Model, Hit m.absent 24424447 :=
  b24424447

theorem a24428334 : ∀ m : Model, Hit m.absent 24428334 :=
  permute_hit 1 b27049774 (by unfold Carries; decide +kernel)

theorem a24526088 : ∀ m : Model, Hit m.absent 24526088 :=
  permute_hit 3 b4030894 (by unfold Carries; decide +kernel)

theorem a24965039 : ∀ m : Model, Hit m.absent 24965039 :=
  b24965039

theorem a24968558 : ∀ m : Model, Hit m.absent 24968558 :=
  permute_hit 1 b29161390 (by unfold Carries; decide +kernel)

theorem a25408230 : ∀ m : Model, Hit m.absent 25408230 :=
  permute_hit 3 b21905224 (by unfold Carries; decide +kernel)

theorem a25541486 : ∀ m : Model, Hit m.absent 25541486 :=
  permute_hit 4 b19708846 (by unfold Carries; decide +kernel)

theorem a25542446 : ∀ m : Model, Hit m.absent 25542446 :=
  permute_hit 2 b19708846 (by unfold Carries; decide +kernel)

theorem a25607982 : ∀ m : Model, Hit m.absent 25607982 :=
  permute_hit 2 b23378862 (by unfold Carries; decide +kernel)

theorem a25673514 : ∀ m : Model, Hit m.absent 25673514 :=
  permute_hit 2 b23902638 (by unfold Carries; decide +kernel)

theorem a25866918 : ∀ m : Model, Hit m.absent 25866918 :=
  permute_hit 2 b6653742 (by unfold Carries; decide +kernel)

theorem a25899652 : ∀ m : Model, Hit m.absent 25899652 :=
  permute_hit 2 b7145228 (by unfold Carries; decide +kernel)

theorem a26000238 : ∀ m : Model, Hit m.absent 26000238 :=
  permute_hit 1 b23378862 (by unfold Carries; decide +kernel)

theorem a26032908 : ∀ m : Model, Hit m.absent 26032908 :=
  permute_hit 5 b12946222 (by unfold Carries; decide +kernel)

theorem a26098504 : ∀ m : Model, Hit m.absent 26098504 :=
  permute_hit 5 b6653742 (by unfold Carries; decide +kernel)

theorem a26196778 : ∀ m : Model, Hit m.absent 26196778 :=
  permute_hit 1 b23575338 (by unfold Carries; decide +kernel)

theorem a26326626 : ∀ m : Model, Hit m.absent 26326626 :=
  permute_hit 2 b3965422 (by unfold Carries; decide +kernel)

theorem a26392318 : ∀ m : Model, Hit m.absent 26392318 :=
  permute_hit 2 b7657454 (by unfold Carries; decide +kernel)

theorem a26457790 : ∀ m : Model, Hit m.absent 26457790 :=
  permute_hit 3 b22952937 (by unfold Carries; decide +kernel)

theorem a26542079 : ∀ m : Model, Hit m.absent 26542079 :=
  b26542079

theorem a26655662 : ∀ m : Model, Hit m.absent 26655662 :=
  permute_hit 4 b27049774 (by unfold Carries; decide +kernel)

theorem a26673127 : ∀ m : Model, Hit m.absent 26673127 :=
  permute_hit 2 b24424447 (by unfold Carries; decide +kernel)

theorem a26721274 : ∀ m : Model, Hit m.absent 26721274 :=
  permute_hit 4 b29161390 (by unfold Carries; decide +kernel)

theorem a26722231 : ∀ m : Model, Hit m.absent 26722231 :=
  permute_hit 2 b24965039 (by unfold Carries; decide +kernel)

theorem a26751552 : ∀ m : Model, Hit m.absent 26751552 :=
  permute_hit 4 b1736870 (by unfold Carries; decide +kernel)

theorem a26850850 : ∀ m : Model, Hit m.absent 26850850 :=
  permute_hit 2 b4030894 (by unfold Carries; decide +kernel)

theorem a27041791 : ∀ m : Model, Hit m.absent 27041791 :=
  permute_hit 1 b24424447 (by unfold Carries; decide +kernel)

theorem a27049774 : ∀ m : Model, Hit m.absent 27049774 :=
  b27049774

theorem a27377314 : ∀ m : Model, Hit m.absent 27377314 :=
  permute_hit 1 b21905224 (by unfold Carries; decide +kernel)

theorem a27442726 : ∀ m : Model, Hit m.absent 27442726 :=
  permute_hit 1 b21839628 (by unfold Carries; decide +kernel)

theorem a27574190 : ∀ m : Model, Hit m.absent 27574190 :=
  b27574190

theorem a27636590 : ∀ m : Model, Hit m.absent 27636590 :=
  permute_hit 4 b23902638 (by unfold Carries; decide +kernel)

theorem a28095342 : ∀ m : Model, Hit m.absent 28095342 :=
  permute_hit 1 b23902638 (by unfold Carries; decide +kernel)

theorem a28128012 : ∀ m : Model, Hit m.absent 28128012 :=
  permute_hit 3 b13077290 (by unfold Carries; decide +kernel)

theorem a28193608 : ∀ m : Model, Hit m.absent 28193608 :=
  permute_hit 5 b6784810 (by unfold Carries; decide +kernel)

theorem a28226350 : ∀ m : Model, Hit m.absent 28226350 :=
  permute_hit 5 b23575338 (by unfold Carries; decide +kernel)

theorem a28425202 : ∀ m : Model, Hit m.absent 28425202 :=
  permute_hit 1 b22952937 (by unfold Carries; decide +kernel)

theorem a28555190 : ∀ m : Model, Hit m.absent 28555190 :=
  permute_hit 2 b16574382 (by unfold Carries; decide +kernel)

theorem a28556026 : ∀ m : Model, Hit m.absent 28556026 :=
  permute_hit 4 b16574382 (by unfold Carries; decide +kernel)

theorem a28621807 : ∀ m : Model, Hit m.absent 28621807 :=
  permute_hit 2 b28622703 (by unfold Carries; decide +kernel)

theorem a28622703 : ∀ m : Model, Hit m.absent 28622703 :=
  b28622703

theorem a28637183 : ∀ m : Model, Hit m.absent 28637183 :=
  b28637183

theorem a28686270 : ∀ m : Model, Hit m.absent 28686270 :=
  permute_hit 2 b29161390 (by unfold Carries; decide +kernel)

theorem a28703486 : ∀ m : Model, Hit m.absent 28703486 :=
  permute_hit 4 b24965039 (by unfold Carries; decide +kernel)

theorem a28751727 : ∀ m : Model, Hit m.absent 28751727 :=
  permute_hit 2 b32814063 (by unfold Carries; decide +kernel)

theorem a28751847 : ∀ m : Model, Hit m.absent 28751847 :=
  permute_hit 2 b32810991 (by unfold Carries; decide +kernel)

theorem a28769135 : ∀ m : Model, Hit m.absent 28769135 :=
  permute_hit 2 b32815999 (by unfold Carries; decide +kernel)

theorem a28817198 : ∀ m : Model, Hit m.absent 28817198 :=
  permute_hit 2 b33338286 (by unfold Carries; decide +kernel)

theorem a28818222 : ∀ m : Model, Hit m.absent 28818222 :=
  permute_hit 2 b33340206 (by unfold Carries; decide +kernel)

theorem a28818282 : ∀ m : Model, Hit m.absent 28818282 :=
  permute_hit 4 b33338286 (by unfold Carries; decide +kernel)

theorem a29155198 : ∀ m : Model, Hit m.absent 29155198 :=
  permute_hit 1 b24965039 (by unfold Carries; decide +kernel)

theorem a29161390 : ∀ m : Model, Hit m.absent 29161390 :=
  b29161390

theorem a29373440 : ∀ m : Model, Hit m.absent 29373440 :=
  permute_hit 4 b622690 (by unfold Carries; decide +kernel)

theorem a29536934 : ∀ m : Model, Hit m.absent 29536934 :=
  permute_hit 2 b6719278 (by unfold Carries; decide +kernel)

theorem a29569220 : ∀ m : Model, Hit m.absent 29569220 :=
  permute_hit 2 b7210824 (by unfold Carries; decide +kernel)

theorem a29702476 : ∀ m : Model, Hit m.absent 29702476 :=
  permute_hit 3 b6719278 (by unfold Carries; decide +kernel)

theorem a30060710 : ∀ m : Model, Hit m.absent 30060710 :=
  permute_hit 2 b6784810 (by unfold Carries; decide +kernel)

theorem a30259502 : ∀ m : Model, Hit m.absent 30259502 :=
  permute_hit 2 b19905322 (by unfold Carries; decide +kernel)

theorem a30325038 : ∀ m : Model, Hit m.absent 30325038 :=
  permute_hit 2 b23575338 (by unfold Carries; decide +kernel)

theorem a30519906 : ∀ m : Model, Hit m.absent 30519906 :=
  permute_hit 4 b4030894 (by unfold Carries; decide +kernel)

theorem a30735359 : ∀ m : Model, Hit m.absent 30735359 :=
  b30735359

theorem a30816648 : ∀ m : Model, Hit m.absent 30816648 :=
  permute_hit 5 b4030894 (by unfold Carries; decide +kernel)

theorem a31044130 : ∀ m : Model, Hit m.absent 31044130 :=
  permute_hit 1 b32913672 (by unfold Carries; decide +kernel)

theorem a31235582 : ∀ m : Model, Hit m.absent 31235582 :=
  permute_hit 1 b32810991 (by unfold Carries; decide +kernel)

theorem a31242750 : ∀ m : Model, Hit m.absent 31242750 :=
  permute_hit 1 b32814063 (by unfold Carries; decide +kernel)

theorem a31243199 : ∀ m : Model, Hit m.absent 31243199 :=
  permute_hit 1 b32815999 (by unfold Carries; decide +kernel)

theorem a31797580 : ∀ m : Model, Hit m.absent 31797580 :=
  permute_hit 3 b6784810 (by unfold Carries; decide +kernel)

theorem a31830830 : ∀ m : Model, Hit m.absent 31830830 :=
  permute_hit 3 b23575338 (by unfold Carries; decide +kernel)

theorem a31896366 : ∀ m : Model, Hit m.absent 31896366 :=
  permute_hit 3 b19905322 (by unfold Carries; decide +kernel)

theorem a32810991 : ∀ m : Model, Hit m.absent 32810991 :=
  b32810991

theorem a32814063 : ∀ m : Model, Hit m.absent 32814063 :=
  b32814063

theorem a32815999 : ∀ m : Model, Hit m.absent 32815999 :=
  b32815999

theorem a32913672 : ∀ m : Model, Hit m.absent 32913672 :=
  b32913672

theorem a33338286 : ∀ m : Model, Hit m.absent 33338286 :=
  b33338286

theorem a33339758 : ∀ m : Model, Hit m.absent 33339758 :=
  permute_hit 1 b33338286 (by unfold Carries; decide +kernel)

theorem a33340206 : ∀ m : Model, Hit m.absent 33340206 :=
  b33340206

run_cmd Lean.Elab.Command.liftCoreM <| T20.Cover.generate #[622690, 1245380, 2490760, 5768768, 11537536, 29373440, 1736870, 3473740, 4916868, 5342754, 9833736, 10685508, 15207104, 24131712, 26751552, 4359846, 8719692, 19413696, 7145228, 7210824, 11111586, 11176998, 13437708, 13503304, 14781090, 14846502, 15403588, 15403652, 15404548, 19610116, 23279684, 25899652, 29569220, 3965422, 4030894, 4096366, 4161838, 6653742, 6719278, 6784810, 9276718, 9342254, 9407786, 12946222, 13011758, 13077290, 19511970, 19577382, 19741452, 19807048, 22429064, 23181986, 23247398, 23411020, 23705762, 23771174, 24526088, 25866918, 26032908, 26098504, 26326626, 26850850, 28128012, 28193608, 29536934, 29702476, 30060710, 30519906, 30816648, 31044130, 31797580, 32913672, 7112558, 11308462, 13405038, 13930286, 14977966, 17775500, 18692940, 19118694, 20101798, 21445068, 21839628, 21905224, 25408230, 27377314, 27442726, 17742766, 19250030, 19708782, 19708846, 19905322, 21348142, 21412782, 21413678, 21479210, 21936558, 23378862, 23575338, 23902638, 23968046, 25541486, 25542446, 25607982, 25673514, 26000238, 26196778, 27636590, 28095342, 28226350, 30259502, 30325038, 31830830, 31896366, 7657454, 8181678, 10284526, 12381550, 17284078, 18759657, 18791278, 20037618, 20298670, 21806958, 22363599, 22395758, 22494543, 22952937, 24428334, 26392318, 26457790, 26655662, 27049774, 27574190, 28425202, 16571758, 16574382, 23018443, 23018861, 23051054, 23051178, 23051566, 28555190, 28556026, 28817198, 28818222, 28818282, 33338286, 33339758, 33340206, 18349934, 18349998, 18874282, 18874314, 20446954, 20447082, 22526955, 22854654, 22855614, 22920638, 22920700, 22986095, 24968558, 26721274, 28621807, 28622703, 28686270, 28751727, 28751847, 29161390, 31235582, 31242750, 32810991, 32814063, 18808798, 18874174, 20315887, 20447023, 22413308, 22527869, 22936510, 23002063, 24424447, 24965039, 26673127, 26722231, 27041791, 28703486, 28769135, 29155198, 31243199, 32815999, 18219007, 18284543, 18350075, 18677759, 18743231, 20250623, 20381567, 22347775, 22871551, 26542079, 28637183, 30735359]

theorem noTwenty (m : Model) (h : m.absent.card = 5) : False :=
  root (omit0 m h)

theorem lower_twenty :
    LeapsInBounds.CircleInTriangle.RadicalLowerBound 20 [(10,1),(2,3)] 1 :=
  bound_of_absences noTwenty

end T20
