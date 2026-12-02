import LeapsInBounds.Proofs.BookNearDiagonal.PrimeWalk
namespace PrimeWalk
set_option maxRecDepth 15000
set_option maxHeartbeats 10000000
theorem trace5_dvd (V : List Nat) (A : Mat) (h : ∀ x, A x x = 0) :
    5 ∣ trace V (powerSucc V A 4) := by
  let U := upper A
  let L := lower A
  have hs : A = plus U L := split A h
  rw [hs]
  have hU : trace V (mul V U (mul V U (mul V U (mul V U U)))) = 0 := upper_trace V A 4
  have hL : trace V (mul V L (mul V L (mul V L (mul V L L)))) = 0 := lower_trace V A 4
  have r00010 : trace V (mul V U (mul V U (mul V U (mul V L U)))) = trace V (mul V U (mul V U (mul V L (mul V U U)))) :=
    rotate V U U [U, L, U]
  have r00100 : trace V (mul V U (mul V U (mul V L (mul V U U)))) = trace V (mul V U (mul V L (mul V U (mul V U U)))) :=
    rotate V U U [L, U, U]
  have r00110 : trace V (mul V U (mul V U (mul V L (mul V L U)))) = trace V (mul V U (mul V L (mul V L (mul V U U)))) :=
    rotate V U U [L, L, U]
  have r01000 : trace V (mul V U (mul V L (mul V U (mul V U U)))) = trace V (mul V L (mul V U (mul V U (mul V U U)))) :=
    rotate V U L [U, U, U]
  have r01001 : trace V (mul V U (mul V L (mul V U (mul V U L)))) = trace V (mul V L (mul V U (mul V U (mul V L U)))) :=
    rotate V U L [U, U, L]
  have r01010 : trace V (mul V U (mul V L (mul V U (mul V L U)))) = trace V (mul V L (mul V U (mul V L (mul V U U)))) :=
    rotate V U L [U, L, U]
  have r01100 : trace V (mul V U (mul V L (mul V L (mul V U U)))) = trace V (mul V L (mul V L (mul V U (mul V U U)))) :=
    rotate V U L [L, U, U]
  have r01101 : trace V (mul V U (mul V L (mul V L (mul V U L)))) = trace V (mul V L (mul V L (mul V U (mul V L U)))) :=
    rotate V U L [L, U, L]
  have r01110 : trace V (mul V U (mul V L (mul V L (mul V L U)))) = trace V (mul V L (mul V L (mul V L (mul V U U)))) :=
    rotate V U L [L, L, U]
  have r10000 : trace V (mul V L (mul V U (mul V U (mul V U U)))) = trace V (mul V U (mul V U (mul V U (mul V U L)))) :=
    rotate V L U [U, U, U]
  have r10001 : trace V (mul V L (mul V U (mul V U (mul V U L)))) = trace V (mul V U (mul V U (mul V U (mul V L L)))) :=
    rotate V L U [U, U, L]
  have r10010 : trace V (mul V L (mul V U (mul V U (mul V L U)))) = trace V (mul V U (mul V U (mul V L (mul V U L)))) :=
    rotate V L U [U, L, U]
  have r10011 : trace V (mul V L (mul V U (mul V U (mul V L L)))) = trace V (mul V U (mul V U (mul V L (mul V L L)))) :=
    rotate V L U [U, L, L]
  have r10100 : trace V (mul V L (mul V U (mul V L (mul V U U)))) = trace V (mul V U (mul V L (mul V U (mul V U L)))) :=
    rotate V L U [L, U, U]
  have r10101 : trace V (mul V L (mul V U (mul V L (mul V U L)))) = trace V (mul V U (mul V L (mul V U (mul V L L)))) :=
    rotate V L U [L, U, L]
  have r10110 : trace V (mul V L (mul V U (mul V L (mul V L U)))) = trace V (mul V U (mul V L (mul V L (mul V U L)))) :=
    rotate V L U [L, L, U]
  have r10111 : trace V (mul V L (mul V U (mul V L (mul V L L)))) = trace V (mul V U (mul V L (mul V L (mul V L L)))) :=
    rotate V L U [L, L, L]
  have r11000 : trace V (mul V L (mul V L (mul V U (mul V U U)))) = trace V (mul V L (mul V U (mul V U (mul V U L)))) :=
    rotate V L L [U, U, U]
  have r11001 : trace V (mul V L (mul V L (mul V U (mul V U L)))) = trace V (mul V L (mul V U (mul V U (mul V L L)))) :=
    rotate V L L [U, U, L]
  have r11010 : trace V (mul V L (mul V L (mul V U (mul V L U)))) = trace V (mul V L (mul V U (mul V L (mul V U L)))) :=
    rotate V L L [U, L, U]
  have r11011 : trace V (mul V L (mul V L (mul V U (mul V L L)))) = trace V (mul V L (mul V U (mul V L (mul V L L)))) :=
    rotate V L L [U, L, L]
  have r11100 : trace V (mul V L (mul V L (mul V L (mul V U U)))) = trace V (mul V L (mul V L (mul V U (mul V U L)))) :=
    rotate V L L [L, U, U]
  have r11101 : trace V (mul V L (mul V L (mul V L (mul V U L)))) = trace V (mul V L (mul V L (mul V U (mul V L L)))) :=
    rotate V L L [L, U, L]
  have r11110 : trace V (mul V L (mul V L (mul V L (mul V L U)))) = trace V (mul V L (mul V L (mul V L (mul V U L)))) :=
    rotate V L L [L, L, U]
  refine ⟨trace V (mul V U (mul V U (mul V U (mul V U L)))) + trace V (mul V U (mul V U (mul V U (mul V L L)))) + trace V (mul V U (mul V U (mul V L (mul V U L)))) + trace V (mul V U (mul V U (mul V L (mul V L L)))) + trace V (mul V U (mul V L (mul V U (mul V L L)))) + trace V (mul V U (mul V L (mul V L (mul V L L)))), ?_⟩
  simp only [powerSucc, add_mul, mul_add, tr_add]
  simp only [hU, hL, r00010, r00100, r00110, r01000, r01001, r01010, r01100, r01101, r01110, r10000, r10001, r10010, r10011, r10100, r10101, r10110, r10111, r11000, r11001, r11010, r11011, r11100, r11101, r11110]
  omega
#print axioms trace5_dvd
end PrimeWalk
