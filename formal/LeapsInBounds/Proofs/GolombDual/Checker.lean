namespace LeapsInBounds.Proofs.GolombDual.Checker

/-!
Row-interval representation of downward-closed index-pair sets for Golomb ruler LP duals.
Each entry `(i, hi)` in a row list encodes the contiguous family of pairs
`{(i, j) : i < j ≤ hi}`, with strictly increasing `i` and `i < hi < n`.
This compresses every polymatroid cut set to at most `n - 1` entries and keeps all
kernel-reducible sums tail-recursive over short lists.
-/

/-- Check that `rows` has strictly increasing start indices after `prevI` and every `(i, hi)`
satisfies `i < hi < n`. -/
def checkRowsFrom (n prevI : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (i, hi) :: rest =>
    if Nat.blt prevI i && Nat.blt i hi && Nat.blt hi n then
      checkRowsFrom n i rest
    else false

/-- Check that `rows` has strictly increasing start indices and every `(i, hi)` satisfies
`i < hi < n`. -/
def checkRows (n : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (i, hi) :: rest =>
    if Nat.blt i hi && Nat.blt hi n then checkRowsFrom n i rest else false

/-- Check every weighted row-interval set in `sets`. -/
def checkAllRows (n : Nat) : List (Nat × List (Nat × Nat)) → Bool
  | [] => true
  | (_, rows) :: rest =>
    if checkRows n rows then checkAllRows n rest else false

/-- Total number of pairs encoded by `rows` (`∑ (hi - i)`), tail-recursive. -/
def setSizeGo : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (i, hi) :: rest, acc => setSizeGo rest (acc + (hi - i))

/-- Number of pairs in `rows` covering gap `k` (`i ≤ k < j ≤ hi`), tail-recursive. -/
def countCoveringGo (k : Nat) : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (i, hi) :: rest, acc =>
    countCoveringGo k rest (if Nat.ble i k && Nat.blt k hi then acc + (hi - k) else acc)

/-- Total weighted coverage of gap `k` across all sets, tail-recursive. -/
def colCoverageGo (k : Nat) : List (Nat × List (Nat × Nat)) → Nat → Nat
  | [], acc => acc
  | (w, rows) :: rest, acc =>
    colCoverageGo k rest (acc + w * countCoveringGo k rows 0)

/-- Check that every gap `0 .. m - 1` has weighted coverage at most `M`. -/
def checkCols (sets : List (Nat × List (Nat × Nat))) (M : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    if Nat.ble (colCoverageGo k sets 0) M then checkCols sets M k else false

/-- Sum of `w * (|P| * (|P| + 1) / 2)` across all weighted row-interval sets, tail-recursive. -/
def dualRhsGo : List (Nat × List (Nat × Nat)) → Nat → Nat
  | [], acc => acc
  | (w, rows) :: rest, acc =>
    let m := setSizeGo rows 0
    dualRhsGo rest (acc + w * (m * (m + 1) / 2))

/-- Check a weighted row-interval polymatroid LP dual certificate for
`LeapsInBounds.Golomb.LowerBound n L`. -/
def checkDual (n L M : Nat) (sets : List (Nat × List (Nat × Nat))) : Bool :=
  if L == 0 then
    Nat.ble 1 n
  else
    Nat.ble 2 n &&
    Nat.blt 0 M &&
    checkAllRows n sets &&
    checkCols sets M (n - 1) &&
    Nat.blt (M * (L - 1)) (dualRhsGo sets 0)

end LeapsInBounds.Proofs.GolombDual.Checker
