module

public import LeapsInBounds.Proofs.B315.Trace

@[expose] public section

namespace LeapsInBounds.Proofs.B315
open Finset LeapsInBounds.Proofs.BookRamseyWeighted
open Edge
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 30000

section

theorem bad10110110110 {A : M} (q : Law A) : Unseen A [true,false,true,true,false,true,true,false,true,true,false] := by
  apply unDrawn
  intro f d
  refute_walk q d "10110110110" "49"

theorem bad010010010 {A : M} (q : Law A) : Unseen A [false,true,false,false,true,false,false,true,false] := by
  apply unDrawn
  intro f d
  refute_walk q d "010010010" ""

theorem bad10111001 {A : M} (q : Law A) : Unseen A [true,false,true,true,true,false,false,true] := by
  apply unDrawn
  intro f d
  refute_walk q d "10111001" ""

theorem bad0010000 {A : M} (q : Law A) : Unseen A [false,false,true,false,false,false,false] := by
  apply unDrawn
  intro f d
  refute_walk q d "0010000" ""

theorem bad0111100 {A : M} (q : Law A) : Unseen A [false,true,true,true,true,false,false] := by
  apply unDrawn
  intro f d
  refute_walk q d "0111100" ""

theorem bad1011000 {A : M} (q : Law A) : Unseen A [true,false,true,true,false,false,false] := by
  apply unDrawn
  intro f d
  refute_walk q d "1011000" ""

theorem bad1101001 {A : M} (q : Law A) : Unseen A [true,true,false,true,false,false,true] := by
  apply unDrawn
  intro f d
  refute_walk q d "1101001" ""

theorem bad101011 {A : M} (q : Law A) : Unseen A [true,false,true,false,true,true] := by
  apply unDrawn
  intro f d
  refute_walk q d "101011" ""

end

section

theorem bad1011101101 {A : M} (q : Law A) : Unseen A [true,false,true,true,true,false,true,true,false,true] := by
  apply unDrawn
  intro f d
  refute_walk q d "1011101101" "291"

theorem bad01110000 {A : M} (q : Law A) : Unseen A [false,true,true,true,false,false,false,false] := by
  apply unDrawn
  intro f d
  refute_walk q d "01110000" ""

theorem bad11100011 {A : M} (q : Law A) : Unseen A [true,true,true,false,false,false,true,true] := by
  apply unDrawn
  intro f d
  refute_walk q d "11100011" ""

theorem bad0010001 {A : M} (q : Law A) : Unseen A [false,false,true,false,false,false,true] := by
  apply unDrawn
  intro f d
  refute_walk q d "0010001" ""

theorem bad1000100 {A : M} (q : Law A) : Unseen A [true,false,false,false,true,false,false] := by
  apply unDrawn
  intro f d
  refute_walk q d "1000100" ""

theorem bad1011001 {A : M} (q : Law A) : Unseen A [true,false,true,true,false,false,true] := by
  apply unDrawn
  intro f d
  refute_walk q d "1011001" ""

theorem bad1111100 {A : M} (q : Law A) : Unseen A [true,true,true,true,true,false,false] := by
  apply unDrawn
  intro f d
  refute_walk q d "1111100" ""

theorem bad111101 {A : M} (q : Law A) : Unseen A [true,true,true,true,false,true] := by
  apply unDrawn
  intro f d
  refute_walk q d "111101" ""

end

section

theorem bad1011101110 {A : M} (q : Law A) : Unseen A [true,false,true,true,true,false,true,true,true,false] := by
  apply unDrawn
  intro f d
  refute_walk q d "1011101110" "291"

theorem bad10011100 {A : M} (q : Law A) : Unseen A [true,false,false,true,true,true,false,false] := by
  apply unDrawn
  intro f d
  refute_walk q d "10011100" ""

theorem bad0001011 {A : M} (q : Law A) : Unseen A [false,false,false,true,false,true,true] := by
  apply unDrawn
  intro f d
  refute_walk q d "0001011" ""

theorem bad0011000 {A : M} (q : Law A) : Unseen A [false,false,true,true,false,false,false] := by
  apply unDrawn
  intro f d
  refute_walk q d "0011000" ""

theorem bad1001100 {A : M} (q : Law A) : Unseen A [true,false,false,true,true,false,false] := by
  apply unDrawn
  intro f d
  refute_walk q d "1001100" ""

theorem bad1101000 {A : M} (q : Law A) : Unseen A [true,true,false,true,false,false,false] := by
  apply unDrawn
  intro f d
  refute_walk q d "1101000" ""

theorem bad010100 {A : M} (q : Law A) : Unseen A [false,true,false,true,false,false] := by
  apply unDrawn
  intro f d
  refute_walk q d "010100" ""

end

/-! Exclusion of the Alternating window. -/
section
variable {A : M} {o x y z X Y Z r s u v w a b c d e i j k : V} (q : Law A)

theorem bad0101010101010101 {A : M} (q : Law A) : Unseen A [false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true] := by
  apply unDrawn
  intro f d
  period_count q d "0101010101010101"

end

/-! Exclusion of the Switching window. -/
section
variable {A : M} {o x y z X Y Z r s u v w a b c d e i j k : V} (q : Law A)

theorem bad1111111111111111 {A : M} (q : Law A) : Unseen A [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] := by
  apply unDrawn
  intro f d
  period_count q d "1111111111111111"

end

/-! A sufficiently long fixed-pivot segment forces the seven-cycle. -/
section
variable {A : M} {o x y z X Y Z r s u v w a b c d e i j k : V} (q : Law A)

theorem fixed {A : M} (q : Law A) {f : ℕ → V} (d : Draw A f [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]) : f 0=f 17 := by
  by_contra p
  stay_count q d p

end

/-! The matching rules and weighted inequalities exclude the fixed-pivot window. -/
section
variable {A : M} {o x y z X Y Z r s u v w a b c d e i j k : V} (q : Law A)

theorem bad0000000000000000 {A : M} (q : Law A) : Unseen A [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] := by
  apply unDrawn
  intro f d
  have p := fixed q d
  seven_count q d p

end

end LeapsInBounds.Proofs.B315
