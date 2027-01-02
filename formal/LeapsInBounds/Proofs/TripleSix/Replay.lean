module
public import LeapsInBounds.Proofs.TripleSix.Glue


@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000


/-! The local contradiction checker. Each point has a set of possible
link extensions. A block either occurs at all its points or at none.
Each recorded step uses this rule, splits a domain, or proves that the
remaining block budget is inadequate. -/

abbrev Live := ℕ → ℕ

def beginAt (i j : ℕ) := allChoices (flavor (tagOf i j))

def enabled (g j : ℕ) := decide (j < 12) && g.testBit j

def supports (i j b : ℕ) :=
  let a := tagOf i j
  incidence (flavor a) (strip a b)

def move (i g : ℕ) (s : Live) (w : ℕ) (j : ℕ) : ℕ :=
  if j == ((w >>> 16) &&& 15) then
    let b := w &&& 4095
    let y := (w >>> 12) &&& 15
    if enabled g y && b.testBit y && b.testBit j then
      let p := s y &&& supports i y b
      let q := s j &&& supports i j b
      if p == 0 then s j ^^^ q else if p == s y then q else s j
    else s j
  else s j

def runMoves (i g : ℕ) : ℕ → ℕ → Live → Live
  | 0, _, s => s
  | n+1, w, s => runMoves i g n (w >>> 20) (move i g s w)

def coversThree (b t : ℕ) := b.testBit (at4 t 0) && b.testBit (at4 t 1) && b.testBit (at4 t 2)
def centerCovers (i r t : ℕ) :=
  (diagram i).testBit (12*r+at4 t 0) && (diagram i).testBit (12*r+at4 t 1) &&
    (diagram i).testBit (12*r+at4 t 2)

def firstMiss (i t : ℕ) :=
  decide (at4 t 0 < 12 ∧ at4 t 1 < 12 ∧ at4 t 2 < 12) &&
    allTo (fun r => !(centerCovers i r t)) 9

def bound (t : ℕ) := if t == 0 then 12 else 11
def item (w j : ℕ) := (w >>> (16*j)) &&& 4095
def owner (w j : ℕ) := (w >>> (16*j + 12)) &&& 15

def certified (i g : ℕ) (s : Live) (b y : ℕ) :=
  enabled g y && b.testBit y && (s y &&& supports i y b == s y)

def budget (i g : ℕ) (s : Live) (t w : ℕ) :=
  (t == 0 || firstMiss i t) &&
    allTo (fun j =>
      let b := item w j
      let y := owner w j
      certified i g s b y && (t == 0 || !coversThree b t) &&
        (j == 0 || decide (item w (j-1) < b))) (bound t)

inductive Trace where
  | no (j : ℕ)
  | done (t w : ℕ)
  | steps (n z : ℕ) (sub : Trace)
  | fork (j r : ℕ) (yes skip : Trace)

def replaceAt (s : Live) (j v : ℕ) : Live := fun t => if t == j then v else s t

def verify (i g : ℕ) : Trace → Live → Bool
  | .no j, s => enabled g j && (s j == 0)
  | .done t w, s => budget i g s t w
  | .steps n z sub, s => verify i g sub (runMoves i g n z s)
  | .fork j r a b, s =>
    let v := 1 <<< r
    verify i g a (replaceAt s j v) &&
      verify i g b (replaceAt s j (s j ^^^ (s j &&& v)))

def refute (i g : ℕ) (t : Trace) := verify i g t (beginAt i)
