import LeapsInBounds.Proofs.BookNearDiagonal.BookUpper

/-!
# Book Ramsey upper bounds by counting monochromatic triangles

Rousseau and Sheehan's counting argument in
[*On Ramsey numbers for books* (1978)](https://doi.org/10.1002/jgt.3190020110), for any pair of book sizes.

Suppose a coloring of `K_N` has no red `B_(r+1)` and no blue `B_(b+1)`. Then every red edge lies in at most `r` red
triangles and every blue edge in at most `b` blue triangles. The project's Goodman identity (`Goodman.deficit`) gives
`N(N-1)(N-2) + slack = Σ_x (r d_x + b (N-1-d_x) + 3 d_x (N-1-d_x))` with a nonnegative slack, where `d_x` is the red
degree of `x`. If the term of every possible degree is below `(N-1)(N-2)`, the identity is impossible.
-/

namespace LeapsInBounds.Proofs.BookRamseyCount

open Goodman

/-- If every degree `d < N` gives a vertex term below `(N-2)(N-1)`, every coloring of `K_N` contains a red
`B_(r+1)` or a blue `B_(b+1)`. -/
theorem counting (r b N : ℕ) (hN : 0 < N)
    (h : ∀ d < N, r * d + b * (N - 1 - d) + 3 * (d * (N - 1 - d)) + 1 ≤ (N - 2) * (N - 1)) :
    BookRamsey.UpperBound (r + 1) (b + 1) N := by
  apply BookUpper.toOfficial
  apply BookPortable.upper_of (r := r) (b := b)
  intro e sym cap
  let V := List.range N
  have nd : V.Nodup := List.nodup_range
  have len : V.length = N := List.length_range
  let scoreAt := fun x => r * degree V e x + b * codegree V e x +
    3 * (degree V e x * codegree V e x)
  let pairs := (N - 2) * (N - 1)
  have perVertex (x : ℕ) (hx : x ∈ V) : scoreAt x + 1 ≤ pairs := by
    have sum := degrees (e := e) nd hx
    rw [len] at sum
    have hxN : x < N := List.mem_range.mp hx
    have hd : degree V e x < N := by omega
    have hc : codegree V e x = N - 1 - degree V e x := by omega
    have := h _ hd
    simp only [scoreAt, pairs, hc]
    exact this
  have totalBound : total V scoreAt + V.length ≤ pairs * V.length := calc
    _ = total V (fun x => scoreAt x + 1) := by
      rw [Goodman.add V scoreAt (fun _ => 1), constant, Nat.one_mul]
    _ ≤ total V (fun _ => pairs) := (tight_total V _ _ perVertex).1
    _ = _ := constant V pairs
  have count := deficit (V := V) nd sym cap
  rw [len] at count totalBound
  change (N - 2) * (N - 1) * N + total V (slack V e r b) = total V scoreAt at count
  have hp : pairs * N = (N - 2) * (N - 1) * N := rfl
  rw [hp] at totalBound
  generalize (N - 2) * (N - 1) * N = P at count totalBound
  omega

/-- `R(B_2, B_5) ≤ 16`. -/
theorem upper_2_5 : BookRamsey.UpperBound 2 5 16 := counting 1 4 16 (by decide) (by decide)

/-- `R(B_4, B_6) ≤ 22`. -/
theorem upper_4_6 : BookRamsey.UpperBound 4 6 22 := counting 3 5 22 (by decide) (by decide)

/-- `R(B_7, B_10) ≤ 36`. -/
theorem upper_7_10 : BookRamsey.UpperBound 7 10 36 := counting 6 9 36 (by decide) (by decide)

end LeapsInBounds.Proofs.BookRamseyCount
