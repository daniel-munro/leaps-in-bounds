import LeapsInBounds.Proofs.ZJStart
import LeapsInBounds.Proofs.ZJPlan

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
namespace Span
set_option maxHeartbeats 5000000
set_option maxRecDepth 25000

variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}


open Hint

structure Bounds : Prop where
  c8 : Reject (spec 8) []
  c9 : Reject (spec 9) []
  c10 : Reject (spec 10) []
  c11 : Reject (spec 11) []
  c12 : Reject (spec 12) []

theorem project8 (b : Bounds) (cl : ClearRect M 4 5 A B) (a : A.card=16)
    (e : B.card=8) : mass M A B ≤ 114 := by
  have h := bound_of_tree b.c8 cl a e (by decide) (by decide) (by decide) (by
    intro y hy
    change y ≤ 0 at hy
    change 13 < y + 13 * (4-y)
    omega)
  change (13:ℤ)+mass M A B < 16*8 at h
  omega

theorem project9 (b : Bounds) (cl : ClearRect M 4 5 A B) (a : A.card=16)
    (e : B.card=9) : mass M A B ≤ 117 := by
  have h := bound_of_tree b.c9 cl a e (by decide) (by decide) (by decide) (by
    intro y hy
    change y ≤ 1 at hy
    change 26 < y + 13 * (5-y)
    omega)
  change (26:ℤ)+mass M A B < 16*9 at h
  omega

theorem project10 (b : Bounds) (cl : ClearRect M 4 5 A B) (a : A.card=16)
    (e : B.card=10) : mass M A B ≤ 122 := by
  have h := bound_of_tree b.c10 cl a e (by decide) (by decide) (by decide) (by
    intro y hy
    change y ≤ 2 at hy
    change 37 < y + 13 * (6-y)
    omega)
  change (37:ℤ)+mass M A B < 16*10 at h
  omega

theorem project11 (b : Bounds) (cl : ClearRect M 4 5 A B) (a : A.card=16)
    (e : B.card=11) : mass M A B ≤ 131 := by
  have h := bound_of_tree b.c11 cl a e (by decide) (by decide) (by decide) (by
    intro y hy
    change y ≤ 3 at hy
    change 44 < y + 13 * (7-y)
    omega)
  change (44:ℤ)+mass M A B < 16*11 at h
  omega

theorem project12 (b : Bounds) (cl : ClearRect M 4 5 A B) (a : A.card=16)
    (e : B.card=12) : mass M A B ≤ 138 := by
  have h := bound_of_tree b.c12 cl a e (by decide) (by decide) (by decide) (by
    intro y hy
    change y ≤ 4 at hy
    change 53 < y + 13 * (8-y)
    omega)
  change (53:ℤ)+mass M A B < 16*12 at h
  omega


theorem projectLarge (b : Bounds) (cl : ClearRect M 4 5 A B)
    (a : A.card=16) (e : 12 ≤ B.card) : mass M A B ≤ 11*B.card+6 := by
  generalize eq : B.card = n at *
  induction n, e using Nat.le_induction generalizing B with
  | base => exact project12 b cl a eq
  | succ n hn ih =>
    rw [←mass_flip]
    apply grow_face _ _ _ eq (u:=11*(n:ℤ)+6)
    · intro i hi
      rw [mass_flip]
      exact ih (sub_mass cl (Subset.refl _) (erase_subset _ _)) (by rw [card_erase_of_mem hi,eq];omega)
    · push_cast
      have : (12:ℤ) ≤ n := by exact_mod_cast hn
      linarith

def negFee (d : ℕ) : ℤ :=
  if d < 12 then (12-(d:ℤ))*(13-(d:ℤ)) else 0

def small (d : ℕ) : ℤ := if d=11 then 1 else 0

theorem smallCap (b : Bounds) (cl : ClearRect M 4 5 A B) (a : A.card=16)
    (e : B.card<12) :
    mass M A B ≤ 11*B.card+6+2*small B.card+negFee B.card := by
  have r : mass M A B ≤ 16*(B.card:ℤ) := by
    have := full_sum M A B
    rw [a] at this
    omega
  generalize eq : B.card = n at *
  interval_cases n
  all_goals first
    | exact (project8 b cl a eq).trans (by decide)
    | exact (project9 b cl a eq).trans (by decide)
    | exact (project10 b cl a eq).trans (by decide)
    | exact (project11 b cl a eq).trans (by decide)
    | exact r.trans (by decide)

end Span

end LeapsInBounds.Proofs.EdgeNeighborhood
