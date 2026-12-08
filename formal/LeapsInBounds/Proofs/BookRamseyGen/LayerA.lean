module

public import LeapsInBounds.Proofs.BookRamseyGen.Stream

/-!
# Book Ramsey cells: closing a degree histogram by the weighted triangle count

For a graph of the cell let `T` be the number of ordered red triangles. The budget gives `T ≥ ∑_v (r d_v - f(d_v))`.
Every red triangle has degree sum at most `N + 2r + 1`, so for a weight `w` on degrees whose sum over each such triple
of present degrees is at least `w0`, `w0 T ≤ 3 r ∑_v w(d_v) d_v`. A histogram is closed when the two bounds
contradict each other (`closeW`); `closeA` tries the weights `max(0, k - d)` and the weights listed for the support.

The technique is the weighted red-triangle count of tre1d (upstream PR 220 and PR 223).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen

variable [Cell]
set_option linter.concreteInstances false

/-- Stands for "no admissible triple". -/
def INF : ℕ := 1000000

/-- Least `w x + w y` over multisets `{x, y}` of present degrees (`(degree, count)`, increasing) with
`x + y ≤ L`. -/
def minPair (w : ℕ → ℕ) (L : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => INF
  | x :: rest =>
      min (rest.foldl (fun acc y => if Nat.ble (x.1 + y.1) L then min acc (w x.1 + w y.1) else acc)
            (if Nat.ble 2 x.2 && Nat.ble (2 * x.1) L then 2 * w x.1 else INF))
        (minPair w L rest)

/-- Least `w x + w y + w z` over multisets `{x, y, z}` of present degrees with `x + y + z ≤ L`. -/
def minTri (w : ℕ → ℕ) (L : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => INF
  | x :: rest =>
      min (min
          (if Nat.ble 2 x.2 then
            rest.foldl (fun acc y => if Nat.ble (2 * x.1 + y.1) L then min acc (2 * w x.1 + w y.1) else acc)
              (if Nat.ble 3 x.2 && Nat.ble (3 * x.1) L then 3 * w x.1 else INF)
           else INF)
          (if Nat.ble x.1 L then w x.1 + minPair w (L - x.1) rest else INF))
        (minTri w L rest)

/-- The triangle criterion for one weight: `p` = present degrees with counts, `S = ∑ f(d_v)`, `D = ∑ d_v`.
It compares `3 r ∑ n_d w(d) d` with `w0 (r D - S)`; when no triple is admissible there is no red triangle and
`0 < r D - S` suffices. -/
def closeW (w : ℕ → ℕ) (p : List (ℕ × ℕ)) (S D : ℕ) : Bool :=
  forceNat (minTri w (Cell.N + 2 * CR + 1) p) (fun w0 =>
    if Nat.ble INF w0 then p.all (fun x => Nat.ble (w x.1) 1000) && Nat.blt S (CR * D)
    else Nat.blt (3 * CR * (p.foldl (fun acc x => acc + x.2 * w x.1 * x.1) 0) + w0 * S) (w0 * (CR * D)))

/-- Present degrees of a histogram over the window `vals`, with their counts. -/
def present2 : List ℕ → List ℕ → List (ℕ × ℕ)
  | d :: vals, k :: hv => if Nat.beq k 0 then present2 vals hv else (d, k) :: present2 vals hv
  | _, _ => []

/-- Layer A: the weights `max(0, k - d)` for `k ∈ ks`, then the weight vectors listed for the support. -/
def closeA (ks : List ℕ) (tab : List (List ℕ × List (List ℕ))) (p : List (ℕ × ℕ)) (S D : ℕ) : Bool :=
  ks.any (fun k => closeW (fun d => k - d) p S D) ||
    (match tab.find? (fun e => e.1 == p.map Prod.fst) with
      | some e => e.2.any (fun ws => closeW (fun d => ((e.1.zip ws).lookup d).getD 0) p S D)
      | none => false)

/-- Layer B membership: the class sizes are listed for the support. -/
def memB (tab : List (List ℕ × List (List ℕ))) (p : List (ℕ × ℕ)) : Bool :=
  match tab.find? (fun e => e.1 == p.map Prod.fst) with
  | some e => e.2.contains (p.map Prod.snd)
  | none => false

/-- The test on one count vector (given reversed, with its total cost): if it passes the parity conditions, it is
closed by layer A or listed for layer B. -/
def leafOK (vals psN ks : List ℕ) (tabA tabB : List (List ℕ × List (List ℕ))) (B : ℕ) (pre : List ℕ) (spent : ℕ) :
    Bool :=
  forceList pre.reverse (fun hv => forceNat (B - spent) (fun S => forceNat (dotN hv vals) (fun D =>
    !(Nat.beq (S % 2) 0 && Nat.ble (dotN hv psN) S && Nat.beq (D % 2) 0) ||
      forceList (present2 vals hv |>.map Prod.fst) (fun supp =>
        forceList (present2 vals hv |>.map Prod.snd) (fun sizes =>
          closeA ks tabA (supp.zip sizes) S D || memB tabB (supp.zip sizes))))))

/-- Every admissible histogram of the cell is closed by layer A or listed for layer B. -/
def splitCheck (vals psN ks : List ℕ) (cms : List (ℕ × ℕ)) (B : ℕ) (tabA tabB : List (List ℕ × List (List ℕ))) :
    Bool :=
  allE B (leafOK vals psN ks tabA tabB B) cms Cell.N 0 []

end LeapsInBounds.Proofs.BookRamseyGen
