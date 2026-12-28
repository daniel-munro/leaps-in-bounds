import Std

/-! A list of rows is stored by bit planes. Bit p of coordinate j in
a row means this row contains j in star p. The common rows are repeated
across all stars. Unused rows of a shorter star contain no points. -/
namespace C1584.StarTable
abbrev V := Fin 12
abbrev Rows := List (Array Nat)
def vs := List.finRange 12
def col (r : Array Nat) (j : V) := r[j.val]?.getD 0
def ones (w : Nat) := 2^w - 1
def tile (w n x : Nat) := (x % 2^w) * (ones (n*w) / ones w)
def unionBits {α : Type} (L : List α) (f : α → Nat) :=
  L.foldr (fun i n => f i ||| n) 0
def missBits (a : Rows) (n : Nat) (i j k : V) :=
  if i == j || i == k || j == k then 0 else
  ones n ^^^ unionBits a (fun r => col r i &&& col r j &&& col r k)
def pairWord (n x : Nat) := tile n (n+1) x &&& tile (n+1) n x
def edge (a : Rows) (n : Nat) (i j : V) :=
  unionBits vs (fun k => pairWord n (missBits a n i j k))
def live (n : Nat) := tile (n+1) n (ones n)

-- Finite parallel threshold operations, adapted from the grid proof.
def augment (w a : Nat) : List Nat → List Nat
  | [] => [w &&& a]
  | b::bs => (b ||| (w &&& a)) :: augment w b bs

def ranks (live : Nat) : List Nat → List Nat
  | [] => []
  | w::ws => augment w live (ranks live ws)

def level (live : Nat) (entries : List Nat) : Nat → Nat
  | 0 => live
  | n+1 => entries[n]?.getD 0

def contribution (live : Nat) (ws : List Nat) :=
  let ge := ranks live ws
  [level live ge 1, level live ge 7]
def tokens (a : Rows) (n : Nat) :=
  vs.flatMap fun i => contribution (live n) (vs.map (edge a n i))
def test (a : Rows) (n h : Nat) :=
  level (live n) (ranks (live n) (tokens a n)) (7*h+1) == live n
