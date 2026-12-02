import LeapsInBounds.Proofs.BookNearDiagonal.PrimeWalk
namespace PrimeWalk
set_option maxRecDepth 15000
set_option maxHeartbeats 10000000
theorem trace7_dvd (V : List Nat) (A : Mat) (h : ∀ x, A x x = 0) :
    7 ∣ trace V (powerSucc V A 6) := by
  let U := upper A
  let L := lower A
  have hs : A = plus U L := split A h
  rw [hs]
  have hU : trace V (mul V U (mul V U (mul V U (mul V U (mul V U (mul V U U)))))) = 0 := upper_trace V A 6
  have hL : trace V (mul V L (mul V L (mul V L (mul V L (mul V L (mul V L L)))))) = 0 := lower_trace V A 6
  have r0000010 : trace V (mul V U (mul V U (mul V U (mul V U (mul V U (mul V L U)))))) = trace V (mul V U (mul V U (mul V U (mul V U (mul V L (mul V U U)))))) :=
    rotate V U U [U, U, U, L, U]
  have r0000100 : trace V (mul V U (mul V U (mul V U (mul V U (mul V L (mul V U U)))))) = trace V (mul V U (mul V U (mul V U (mul V L (mul V U (mul V U U)))))) :=
    rotate V U U [U, U, L, U, U]
  have r0000110 : trace V (mul V U (mul V U (mul V U (mul V U (mul V L (mul V L U)))))) = trace V (mul V U (mul V U (mul V U (mul V L (mul V L (mul V U U)))))) :=
    rotate V U U [U, U, L, L, U]
  have r0001000 : trace V (mul V U (mul V U (mul V U (mul V L (mul V U (mul V U U)))))) = trace V (mul V U (mul V U (mul V L (mul V U (mul V U (mul V U U)))))) :=
    rotate V U U [U, L, U, U, U]
  have r0001010 : trace V (mul V U (mul V U (mul V U (mul V L (mul V U (mul V L U)))))) = trace V (mul V U (mul V U (mul V L (mul V U (mul V L (mul V U U)))))) :=
    rotate V U U [U, L, U, L, U]
  have r0001100 : trace V (mul V U (mul V U (mul V U (mul V L (mul V L (mul V U U)))))) = trace V (mul V U (mul V U (mul V L (mul V L (mul V U (mul V U U)))))) :=
    rotate V U U [U, L, L, U, U]
  have r0001110 : trace V (mul V U (mul V U (mul V U (mul V L (mul V L (mul V L U)))))) = trace V (mul V U (mul V U (mul V L (mul V L (mul V L (mul V U U)))))) :=
    rotate V U U [U, L, L, L, U]
  have r0010000 : trace V (mul V U (mul V U (mul V L (mul V U (mul V U (mul V U U)))))) = trace V (mul V U (mul V L (mul V U (mul V U (mul V U (mul V U U)))))) :=
    rotate V U U [L, U, U, U, U]
  have r0010001 : trace V (mul V U (mul V U (mul V L (mul V U (mul V U (mul V U L)))))) = trace V (mul V U (mul V L (mul V U (mul V U (mul V U (mul V L U)))))) :=
    rotate V U U [L, U, U, U, L]
  have r0010010 : trace V (mul V U (mul V U (mul V L (mul V U (mul V U (mul V L U)))))) = trace V (mul V U (mul V L (mul V U (mul V U (mul V L (mul V U U)))))) :=
    rotate V U U [L, U, U, L, U]
  have r0010100 : trace V (mul V U (mul V U (mul V L (mul V U (mul V L (mul V U U)))))) = trace V (mul V U (mul V L (mul V U (mul V L (mul V U (mul V U U)))))) :=
    rotate V U U [L, U, L, U, U]
  have r0010110 : trace V (mul V U (mul V U (mul V L (mul V U (mul V L (mul V L U)))))) = trace V (mul V U (mul V L (mul V U (mul V L (mul V L (mul V U U)))))) :=
    rotate V U U [L, U, L, L, U]
  have r0011000 : trace V (mul V U (mul V U (mul V L (mul V L (mul V U (mul V U U)))))) = trace V (mul V U (mul V L (mul V L (mul V U (mul V U (mul V U U)))))) :=
    rotate V U U [L, L, U, U, U]
  have r0011001 : trace V (mul V U (mul V U (mul V L (mul V L (mul V U (mul V U L)))))) = trace V (mul V U (mul V L (mul V L (mul V U (mul V U (mul V L U)))))) :=
    rotate V U U [L, L, U, U, L]
  have r0011010 : trace V (mul V U (mul V U (mul V L (mul V L (mul V U (mul V L U)))))) = trace V (mul V U (mul V L (mul V L (mul V U (mul V L (mul V U U)))))) :=
    rotate V U U [L, L, U, L, U]
  have r0011100 : trace V (mul V U (mul V U (mul V L (mul V L (mul V L (mul V U U)))))) = trace V (mul V U (mul V L (mul V L (mul V L (mul V U (mul V U U)))))) :=
    rotate V U U [L, L, L, U, U]
  have r0011110 : trace V (mul V U (mul V U (mul V L (mul V L (mul V L (mul V L U)))))) = trace V (mul V U (mul V L (mul V L (mul V L (mul V L (mul V U U)))))) :=
    rotate V U U [L, L, L, L, U]
  have r0100000 : trace V (mul V U (mul V L (mul V U (mul V U (mul V U (mul V U U)))))) = trace V (mul V L (mul V U (mul V U (mul V U (mul V U (mul V U U)))))) :=
    rotate V U L [U, U, U, U, U]
  have r0100001 : trace V (mul V U (mul V L (mul V U (mul V U (mul V U (mul V U L)))))) = trace V (mul V L (mul V U (mul V U (mul V U (mul V U (mul V L U)))))) :=
    rotate V U L [U, U, U, U, L]
  have r0100010 : trace V (mul V U (mul V L (mul V U (mul V U (mul V U (mul V L U)))))) = trace V (mul V L (mul V U (mul V U (mul V U (mul V L (mul V U U)))))) :=
    rotate V U L [U, U, U, L, U]
  have r0100011 : trace V (mul V U (mul V L (mul V U (mul V U (mul V U (mul V L L)))))) = trace V (mul V L (mul V U (mul V U (mul V U (mul V L (mul V L U)))))) :=
    rotate V U L [U, U, U, L, L]
  have r0100100 : trace V (mul V U (mul V L (mul V U (mul V U (mul V L (mul V U U)))))) = trace V (mul V L (mul V U (mul V U (mul V L (mul V U (mul V U U)))))) :=
    rotate V U L [U, U, L, U, U]
  have r0100101 : trace V (mul V U (mul V L (mul V U (mul V U (mul V L (mul V U L)))))) = trace V (mul V L (mul V U (mul V U (mul V L (mul V U (mul V L U)))))) :=
    rotate V U L [U, U, L, U, L]
  have r0100110 : trace V (mul V U (mul V L (mul V U (mul V U (mul V L (mul V L U)))))) = trace V (mul V L (mul V U (mul V U (mul V L (mul V L (mul V U U)))))) :=
    rotate V U L [U, U, L, L, U]
  have r0100111 : trace V (mul V U (mul V L (mul V U (mul V U (mul V L (mul V L L)))))) = trace V (mul V L (mul V U (mul V U (mul V L (mul V L (mul V L U)))))) :=
    rotate V U L [U, U, L, L, L]
  have r0101000 : trace V (mul V U (mul V L (mul V U (mul V L (mul V U (mul V U U)))))) = trace V (mul V L (mul V U (mul V L (mul V U (mul V U (mul V U U)))))) :=
    rotate V U L [U, L, U, U, U]
  have r0101001 : trace V (mul V U (mul V L (mul V U (mul V L (mul V U (mul V U L)))))) = trace V (mul V L (mul V U (mul V L (mul V U (mul V U (mul V L U)))))) :=
    rotate V U L [U, L, U, U, L]
  have r0101010 : trace V (mul V U (mul V L (mul V U (mul V L (mul V U (mul V L U)))))) = trace V (mul V L (mul V U (mul V L (mul V U (mul V L (mul V U U)))))) :=
    rotate V U L [U, L, U, L, U]
  have r0101100 : trace V (mul V U (mul V L (mul V U (mul V L (mul V L (mul V U U)))))) = trace V (mul V L (mul V U (mul V L (mul V L (mul V U (mul V U U)))))) :=
    rotate V U L [U, L, L, U, U]
  have r0101101 : trace V (mul V U (mul V L (mul V U (mul V L (mul V L (mul V U L)))))) = trace V (mul V L (mul V U (mul V L (mul V L (mul V U (mul V L U)))))) :=
    rotate V U L [U, L, L, U, L]
  have r0101110 : trace V (mul V U (mul V L (mul V U (mul V L (mul V L (mul V L U)))))) = trace V (mul V L (mul V U (mul V L (mul V L (mul V L (mul V U U)))))) :=
    rotate V U L [U, L, L, L, U]
  have r0110000 : trace V (mul V U (mul V L (mul V L (mul V U (mul V U (mul V U U)))))) = trace V (mul V L (mul V L (mul V U (mul V U (mul V U (mul V U U)))))) :=
    rotate V U L [L, U, U, U, U]
  have r0110001 : trace V (mul V U (mul V L (mul V L (mul V U (mul V U (mul V U L)))))) = trace V (mul V L (mul V L (mul V U (mul V U (mul V U (mul V L U)))))) :=
    rotate V U L [L, U, U, U, L]
  have r0110010 : trace V (mul V U (mul V L (mul V L (mul V U (mul V U (mul V L U)))))) = trace V (mul V L (mul V L (mul V U (mul V U (mul V L (mul V U U)))))) :=
    rotate V U L [L, U, U, L, U]
  have r0110011 : trace V (mul V U (mul V L (mul V L (mul V U (mul V U (mul V L L)))))) = trace V (mul V L (mul V L (mul V U (mul V U (mul V L (mul V L U)))))) :=
    rotate V U L [L, U, U, L, L]
  have r0110100 : trace V (mul V U (mul V L (mul V L (mul V U (mul V L (mul V U U)))))) = trace V (mul V L (mul V L (mul V U (mul V L (mul V U (mul V U U)))))) :=
    rotate V U L [L, U, L, U, U]
  have r0110101 : trace V (mul V U (mul V L (mul V L (mul V U (mul V L (mul V U L)))))) = trace V (mul V L (mul V L (mul V U (mul V L (mul V U (mul V L U)))))) :=
    rotate V U L [L, U, L, U, L]
  have r0110110 : trace V (mul V U (mul V L (mul V L (mul V U (mul V L (mul V L U)))))) = trace V (mul V L (mul V L (mul V U (mul V L (mul V L (mul V U U)))))) :=
    rotate V U L [L, U, L, L, U]
  have r0111000 : trace V (mul V U (mul V L (mul V L (mul V L (mul V U (mul V U U)))))) = trace V (mul V L (mul V L (mul V L (mul V U (mul V U (mul V U U)))))) :=
    rotate V U L [L, L, U, U, U]
  have r0111001 : trace V (mul V U (mul V L (mul V L (mul V L (mul V U (mul V U L)))))) = trace V (mul V L (mul V L (mul V L (mul V U (mul V U (mul V L U)))))) :=
    rotate V U L [L, L, U, U, L]
  have r0111010 : trace V (mul V U (mul V L (mul V L (mul V L (mul V U (mul V L U)))))) = trace V (mul V L (mul V L (mul V L (mul V U (mul V L (mul V U U)))))) :=
    rotate V U L [L, L, U, L, U]
  have r0111011 : trace V (mul V U (mul V L (mul V L (mul V L (mul V U (mul V L L)))))) = trace V (mul V L (mul V L (mul V L (mul V U (mul V L (mul V L U)))))) :=
    rotate V U L [L, L, U, L, L]
  have r0111100 : trace V (mul V U (mul V L (mul V L (mul V L (mul V L (mul V U U)))))) = trace V (mul V L (mul V L (mul V L (mul V L (mul V U (mul V U U)))))) :=
    rotate V U L [L, L, L, U, U]
  have r0111101 : trace V (mul V U (mul V L (mul V L (mul V L (mul V L (mul V U L)))))) = trace V (mul V L (mul V L (mul V L (mul V L (mul V U (mul V L U)))))) :=
    rotate V U L [L, L, L, U, L]
  have r0111110 : trace V (mul V U (mul V L (mul V L (mul V L (mul V L (mul V L U)))))) = trace V (mul V L (mul V L (mul V L (mul V L (mul V L (mul V U U)))))) :=
    rotate V U L [L, L, L, L, U]
  have r1000000 : trace V (mul V L (mul V U (mul V U (mul V U (mul V U (mul V U U)))))) = trace V (mul V U (mul V U (mul V U (mul V U (mul V U (mul V U L)))))) :=
    rotate V L U [U, U, U, U, U]
  have r1000001 : trace V (mul V L (mul V U (mul V U (mul V U (mul V U (mul V U L)))))) = trace V (mul V U (mul V U (mul V U (mul V U (mul V U (mul V L L)))))) :=
    rotate V L U [U, U, U, U, L]
  have r1000010 : trace V (mul V L (mul V U (mul V U (mul V U (mul V U (mul V L U)))))) = trace V (mul V U (mul V U (mul V U (mul V U (mul V L (mul V U L)))))) :=
    rotate V L U [U, U, U, L, U]
  have r1000011 : trace V (mul V L (mul V U (mul V U (mul V U (mul V U (mul V L L)))))) = trace V (mul V U (mul V U (mul V U (mul V U (mul V L (mul V L L)))))) :=
    rotate V L U [U, U, U, L, L]
  have r1000100 : trace V (mul V L (mul V U (mul V U (mul V U (mul V L (mul V U U)))))) = trace V (mul V U (mul V U (mul V U (mul V L (mul V U (mul V U L)))))) :=
    rotate V L U [U, U, L, U, U]
  have r1000101 : trace V (mul V L (mul V U (mul V U (mul V U (mul V L (mul V U L)))))) = trace V (mul V U (mul V U (mul V U (mul V L (mul V U (mul V L L)))))) :=
    rotate V L U [U, U, L, U, L]
  have r1000110 : trace V (mul V L (mul V U (mul V U (mul V U (mul V L (mul V L U)))))) = trace V (mul V U (mul V U (mul V U (mul V L (mul V L (mul V U L)))))) :=
    rotate V L U [U, U, L, L, U]
  have r1000111 : trace V (mul V L (mul V U (mul V U (mul V U (mul V L (mul V L L)))))) = trace V (mul V U (mul V U (mul V U (mul V L (mul V L (mul V L L)))))) :=
    rotate V L U [U, U, L, L, L]
  have r1001000 : trace V (mul V L (mul V U (mul V U (mul V L (mul V U (mul V U U)))))) = trace V (mul V U (mul V U (mul V L (mul V U (mul V U (mul V U L)))))) :=
    rotate V L U [U, L, U, U, U]
  have r1001001 : trace V (mul V L (mul V U (mul V U (mul V L (mul V U (mul V U L)))))) = trace V (mul V U (mul V U (mul V L (mul V U (mul V U (mul V L L)))))) :=
    rotate V L U [U, L, U, U, L]
  have r1001010 : trace V (mul V L (mul V U (mul V U (mul V L (mul V U (mul V L U)))))) = trace V (mul V U (mul V U (mul V L (mul V U (mul V L (mul V U L)))))) :=
    rotate V L U [U, L, U, L, U]
  have r1001011 : trace V (mul V L (mul V U (mul V U (mul V L (mul V U (mul V L L)))))) = trace V (mul V U (mul V U (mul V L (mul V U (mul V L (mul V L L)))))) :=
    rotate V L U [U, L, U, L, L]
  have r1001100 : trace V (mul V L (mul V U (mul V U (mul V L (mul V L (mul V U U)))))) = trace V (mul V U (mul V U (mul V L (mul V L (mul V U (mul V U L)))))) :=
    rotate V L U [U, L, L, U, U]
  have r1001101 : trace V (mul V L (mul V U (mul V U (mul V L (mul V L (mul V U L)))))) = trace V (mul V U (mul V U (mul V L (mul V L (mul V U (mul V L L)))))) :=
    rotate V L U [U, L, L, U, L]
  have r1001110 : trace V (mul V L (mul V U (mul V U (mul V L (mul V L (mul V L U)))))) = trace V (mul V U (mul V U (mul V L (mul V L (mul V L (mul V U L)))))) :=
    rotate V L U [U, L, L, L, U]
  have r1001111 : trace V (mul V L (mul V U (mul V U (mul V L (mul V L (mul V L L)))))) = trace V (mul V U (mul V U (mul V L (mul V L (mul V L (mul V L L)))))) :=
    rotate V L U [U, L, L, L, L]
  have r1010000 : trace V (mul V L (mul V U (mul V L (mul V U (mul V U (mul V U U)))))) = trace V (mul V U (mul V L (mul V U (mul V U (mul V U (mul V U L)))))) :=
    rotate V L U [L, U, U, U, U]
  have r1010001 : trace V (mul V L (mul V U (mul V L (mul V U (mul V U (mul V U L)))))) = trace V (mul V U (mul V L (mul V U (mul V U (mul V U (mul V L L)))))) :=
    rotate V L U [L, U, U, U, L]
  have r1010010 : trace V (mul V L (mul V U (mul V L (mul V U (mul V U (mul V L U)))))) = trace V (mul V U (mul V L (mul V U (mul V U (mul V L (mul V U L)))))) :=
    rotate V L U [L, U, U, L, U]
  have r1010011 : trace V (mul V L (mul V U (mul V L (mul V U (mul V U (mul V L L)))))) = trace V (mul V U (mul V L (mul V U (mul V U (mul V L (mul V L L)))))) :=
    rotate V L U [L, U, U, L, L]
  have r1010100 : trace V (mul V L (mul V U (mul V L (mul V U (mul V L (mul V U U)))))) = trace V (mul V U (mul V L (mul V U (mul V L (mul V U (mul V U L)))))) :=
    rotate V L U [L, U, L, U, U]
  have r1010101 : trace V (mul V L (mul V U (mul V L (mul V U (mul V L (mul V U L)))))) = trace V (mul V U (mul V L (mul V U (mul V L (mul V U (mul V L L)))))) :=
    rotate V L U [L, U, L, U, L]
  have r1010110 : trace V (mul V L (mul V U (mul V L (mul V U (mul V L (mul V L U)))))) = trace V (mul V U (mul V L (mul V U (mul V L (mul V L (mul V U L)))))) :=
    rotate V L U [L, U, L, L, U]
  have r1010111 : trace V (mul V L (mul V U (mul V L (mul V U (mul V L (mul V L L)))))) = trace V (mul V U (mul V L (mul V U (mul V L (mul V L (mul V L L)))))) :=
    rotate V L U [L, U, L, L, L]
  have r1011000 : trace V (mul V L (mul V U (mul V L (mul V L (mul V U (mul V U U)))))) = trace V (mul V U (mul V L (mul V L (mul V U (mul V U (mul V U L)))))) :=
    rotate V L U [L, L, U, U, U]
  have r1011001 : trace V (mul V L (mul V U (mul V L (mul V L (mul V U (mul V U L)))))) = trace V (mul V U (mul V L (mul V L (mul V U (mul V U (mul V L L)))))) :=
    rotate V L U [L, L, U, U, L]
  have r1011010 : trace V (mul V L (mul V U (mul V L (mul V L (mul V U (mul V L U)))))) = trace V (mul V U (mul V L (mul V L (mul V U (mul V L (mul V U L)))))) :=
    rotate V L U [L, L, U, L, U]
  have r1011011 : trace V (mul V L (mul V U (mul V L (mul V L (mul V U (mul V L L)))))) = trace V (mul V U (mul V L (mul V L (mul V U (mul V L (mul V L L)))))) :=
    rotate V L U [L, L, U, L, L]
  have r1011100 : trace V (mul V L (mul V U (mul V L (mul V L (mul V L (mul V U U)))))) = trace V (mul V U (mul V L (mul V L (mul V L (mul V U (mul V U L)))))) :=
    rotate V L U [L, L, L, U, U]
  have r1011101 : trace V (mul V L (mul V U (mul V L (mul V L (mul V L (mul V U L)))))) = trace V (mul V U (mul V L (mul V L (mul V L (mul V U (mul V L L)))))) :=
    rotate V L U [L, L, L, U, L]
  have r1011110 : trace V (mul V L (mul V U (mul V L (mul V L (mul V L (mul V L U)))))) = trace V (mul V U (mul V L (mul V L (mul V L (mul V L (mul V U L)))))) :=
    rotate V L U [L, L, L, L, U]
  have r1011111 : trace V (mul V L (mul V U (mul V L (mul V L (mul V L (mul V L L)))))) = trace V (mul V U (mul V L (mul V L (mul V L (mul V L (mul V L L)))))) :=
    rotate V L U [L, L, L, L, L]
  have r1100000 : trace V (mul V L (mul V L (mul V U (mul V U (mul V U (mul V U U)))))) = trace V (mul V L (mul V U (mul V U (mul V U (mul V U (mul V U L)))))) :=
    rotate V L L [U, U, U, U, U]
  have r1100001 : trace V (mul V L (mul V L (mul V U (mul V U (mul V U (mul V U L)))))) = trace V (mul V L (mul V U (mul V U (mul V U (mul V U (mul V L L)))))) :=
    rotate V L L [U, U, U, U, L]
  have r1100010 : trace V (mul V L (mul V L (mul V U (mul V U (mul V U (mul V L U)))))) = trace V (mul V L (mul V U (mul V U (mul V U (mul V L (mul V U L)))))) :=
    rotate V L L [U, U, U, L, U]
  have r1100011 : trace V (mul V L (mul V L (mul V U (mul V U (mul V U (mul V L L)))))) = trace V (mul V L (mul V U (mul V U (mul V U (mul V L (mul V L L)))))) :=
    rotate V L L [U, U, U, L, L]
  have r1100100 : trace V (mul V L (mul V L (mul V U (mul V U (mul V L (mul V U U)))))) = trace V (mul V L (mul V U (mul V U (mul V L (mul V U (mul V U L)))))) :=
    rotate V L L [U, U, L, U, U]
  have r1100101 : trace V (mul V L (mul V L (mul V U (mul V U (mul V L (mul V U L)))))) = trace V (mul V L (mul V U (mul V U (mul V L (mul V U (mul V L L)))))) :=
    rotate V L L [U, U, L, U, L]
  have r1100110 : trace V (mul V L (mul V L (mul V U (mul V U (mul V L (mul V L U)))))) = trace V (mul V L (mul V U (mul V U (mul V L (mul V L (mul V U L)))))) :=
    rotate V L L [U, U, L, L, U]
  have r1100111 : trace V (mul V L (mul V L (mul V U (mul V U (mul V L (mul V L L)))))) = trace V (mul V L (mul V U (mul V U (mul V L (mul V L (mul V L L)))))) :=
    rotate V L L [U, U, L, L, L]
  have r1101000 : trace V (mul V L (mul V L (mul V U (mul V L (mul V U (mul V U U)))))) = trace V (mul V L (mul V U (mul V L (mul V U (mul V U (mul V U L)))))) :=
    rotate V L L [U, L, U, U, U]
  have r1101001 : trace V (mul V L (mul V L (mul V U (mul V L (mul V U (mul V U L)))))) = trace V (mul V L (mul V U (mul V L (mul V U (mul V U (mul V L L)))))) :=
    rotate V L L [U, L, U, U, L]
  have r1101010 : trace V (mul V L (mul V L (mul V U (mul V L (mul V U (mul V L U)))))) = trace V (mul V L (mul V U (mul V L (mul V U (mul V L (mul V U L)))))) :=
    rotate V L L [U, L, U, L, U]
  have r1101011 : trace V (mul V L (mul V L (mul V U (mul V L (mul V U (mul V L L)))))) = trace V (mul V L (mul V U (mul V L (mul V U (mul V L (mul V L L)))))) :=
    rotate V L L [U, L, U, L, L]
  have r1101100 : trace V (mul V L (mul V L (mul V U (mul V L (mul V L (mul V U U)))))) = trace V (mul V L (mul V U (mul V L (mul V L (mul V U (mul V U L)))))) :=
    rotate V L L [U, L, L, U, U]
  have r1101101 : trace V (mul V L (mul V L (mul V U (mul V L (mul V L (mul V U L)))))) = trace V (mul V L (mul V U (mul V L (mul V L (mul V U (mul V L L)))))) :=
    rotate V L L [U, L, L, U, L]
  have r1101110 : trace V (mul V L (mul V L (mul V U (mul V L (mul V L (mul V L U)))))) = trace V (mul V L (mul V U (mul V L (mul V L (mul V L (mul V U L)))))) :=
    rotate V L L [U, L, L, L, U]
  have r1101111 : trace V (mul V L (mul V L (mul V U (mul V L (mul V L (mul V L L)))))) = trace V (mul V L (mul V U (mul V L (mul V L (mul V L (mul V L L)))))) :=
    rotate V L L [U, L, L, L, L]
  have r1110000 : trace V (mul V L (mul V L (mul V L (mul V U (mul V U (mul V U U)))))) = trace V (mul V L (mul V L (mul V U (mul V U (mul V U (mul V U L)))))) :=
    rotate V L L [L, U, U, U, U]
  have r1110001 : trace V (mul V L (mul V L (mul V L (mul V U (mul V U (mul V U L)))))) = trace V (mul V L (mul V L (mul V U (mul V U (mul V U (mul V L L)))))) :=
    rotate V L L [L, U, U, U, L]
  have r1110010 : trace V (mul V L (mul V L (mul V L (mul V U (mul V U (mul V L U)))))) = trace V (mul V L (mul V L (mul V U (mul V U (mul V L (mul V U L)))))) :=
    rotate V L L [L, U, U, L, U]
  have r1110011 : trace V (mul V L (mul V L (mul V L (mul V U (mul V U (mul V L L)))))) = trace V (mul V L (mul V L (mul V U (mul V U (mul V L (mul V L L)))))) :=
    rotate V L L [L, U, U, L, L]
  have r1110100 : trace V (mul V L (mul V L (mul V L (mul V U (mul V L (mul V U U)))))) = trace V (mul V L (mul V L (mul V U (mul V L (mul V U (mul V U L)))))) :=
    rotate V L L [L, U, L, U, U]
  have r1110101 : trace V (mul V L (mul V L (mul V L (mul V U (mul V L (mul V U L)))))) = trace V (mul V L (mul V L (mul V U (mul V L (mul V U (mul V L L)))))) :=
    rotate V L L [L, U, L, U, L]
  have r1110110 : trace V (mul V L (mul V L (mul V L (mul V U (mul V L (mul V L U)))))) = trace V (mul V L (mul V L (mul V U (mul V L (mul V L (mul V U L)))))) :=
    rotate V L L [L, U, L, L, U]
  have r1110111 : trace V (mul V L (mul V L (mul V L (mul V U (mul V L (mul V L L)))))) = trace V (mul V L (mul V L (mul V U (mul V L (mul V L (mul V L L)))))) :=
    rotate V L L [L, U, L, L, L]
  have r1111000 : trace V (mul V L (mul V L (mul V L (mul V L (mul V U (mul V U U)))))) = trace V (mul V L (mul V L (mul V L (mul V U (mul V U (mul V U L)))))) :=
    rotate V L L [L, L, U, U, U]
  have r1111001 : trace V (mul V L (mul V L (mul V L (mul V L (mul V U (mul V U L)))))) = trace V (mul V L (mul V L (mul V L (mul V U (mul V U (mul V L L)))))) :=
    rotate V L L [L, L, U, U, L]
  have r1111010 : trace V (mul V L (mul V L (mul V L (mul V L (mul V U (mul V L U)))))) = trace V (mul V L (mul V L (mul V L (mul V U (mul V L (mul V U L)))))) :=
    rotate V L L [L, L, U, L, U]
  have r1111011 : trace V (mul V L (mul V L (mul V L (mul V L (mul V U (mul V L L)))))) = trace V (mul V L (mul V L (mul V L (mul V U (mul V L (mul V L L)))))) :=
    rotate V L L [L, L, U, L, L]
  have r1111100 : trace V (mul V L (mul V L (mul V L (mul V L (mul V L (mul V U U)))))) = trace V (mul V L (mul V L (mul V L (mul V L (mul V U (mul V U L)))))) :=
    rotate V L L [L, L, L, U, U]
  have r1111101 : trace V (mul V L (mul V L (mul V L (mul V L (mul V L (mul V U L)))))) = trace V (mul V L (mul V L (mul V L (mul V L (mul V U (mul V L L)))))) :=
    rotate V L L [L, L, L, U, L]
  have r1111110 : trace V (mul V L (mul V L (mul V L (mul V L (mul V L (mul V L U)))))) = trace V (mul V L (mul V L (mul V L (mul V L (mul V L (mul V U L)))))) :=
    rotate V L L [L, L, L, L, U]
  refine ⟨trace V (mul V U (mul V U (mul V U (mul V U (mul V U (mul V U L)))))) + trace V (mul V U (mul V U (mul V U (mul V U (mul V U (mul V L L)))))) + trace V (mul V U (mul V U (mul V U (mul V U (mul V L (mul V U L)))))) + trace V (mul V U (mul V U (mul V U (mul V U (mul V L (mul V L L)))))) + trace V (mul V U (mul V U (mul V U (mul V L (mul V U (mul V U L)))))) + trace V (mul V U (mul V U (mul V U (mul V L (mul V U (mul V L L)))))) + trace V (mul V U (mul V U (mul V U (mul V L (mul V L (mul V U L)))))) + trace V (mul V U (mul V U (mul V U (mul V L (mul V L (mul V L L)))))) + trace V (mul V U (mul V U (mul V L (mul V U (mul V U (mul V L L)))))) + trace V (mul V U (mul V U (mul V L (mul V U (mul V L (mul V U L)))))) + trace V (mul V U (mul V U (mul V L (mul V U (mul V L (mul V L L)))))) + trace V (mul V U (mul V U (mul V L (mul V L (mul V U (mul V L L)))))) + trace V (mul V U (mul V U (mul V L (mul V L (mul V L (mul V U L)))))) + trace V (mul V U (mul V U (mul V L (mul V L (mul V L (mul V L L)))))) + trace V (mul V U (mul V L (mul V U (mul V L (mul V U (mul V L L)))))) + trace V (mul V U (mul V L (mul V U (mul V L (mul V L (mul V L L)))))) + trace V (mul V U (mul V L (mul V L (mul V U (mul V L (mul V L L)))))) + trace V (mul V U (mul V L (mul V L (mul V L (mul V L (mul V L L)))))), ?_⟩
  simp only [powerSucc, add_mul, mul_add, tr_add]
  simp only [hU, hL, r0000010, r0000100, r0000110, r0001000, r0001010, r0001100, r0001110, r0010000, r0010001, r0010010, r0010100, r0010110, r0011000, r0011001, r0011010, r0011100, r0011110, r0100000, r0100001, r0100010, r0100011, r0100100, r0100101, r0100110, r0100111, r0101000, r0101001, r0101010, r0101100, r0101101, r0101110, r0110000, r0110001, r0110010, r0110011, r0110100, r0110101, r0110110, r0111000, r0111001, r0111010, r0111011, r0111100, r0111101, r0111110, r1000000, r1000001, r1000010, r1000011, r1000100, r1000101, r1000110, r1000111, r1001000, r1001001, r1001010, r1001011, r1001100, r1001101, r1001110, r1001111, r1010000, r1010001, r1010010, r1010011, r1010100, r1010101, r1010110, r1010111, r1011000, r1011001, r1011010, r1011011, r1011100, r1011101, r1011110, r1011111, r1100000, r1100001, r1100010, r1100011, r1100100, r1100101, r1100110, r1100111, r1101000, r1101001, r1101010, r1101011, r1101100, r1101101, r1101110, r1101111, r1110000, r1110001, r1110010, r1110011, r1110100, r1110101, r1110110, r1110111, r1111000, r1111001, r1111010, r1111011, r1111100, r1111101, r1111110]
  omega
#print axioms trace7_dvd
end PrimeWalk
