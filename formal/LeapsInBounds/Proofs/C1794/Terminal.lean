module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin

/-!
Two finite tests on the seven rows away from the twin pair.
A tile is an unordered pair of four-sets meeting at a single position.
At most one of the four triples among four different tiles may fail
to meet for some choice of one side from each tile.
-/
@[expose] public section
namespace C1794.Terminal
open Finset

abbrev I := Fin 7
abbrev Side := Finset I
abbrev Tile := Side × Side

def other (d : I) (a : Side) := insert d (univ \ a)
def first (d : I) : I := if d = 0 then 1 else 0

def possible (d : I) (a : Side) : Prop :=
  a.card = 4 ∧ d ∈ a ∧ first d ∈ a

def p (u v : Side) := decide (2 ≤ (u ∩ v).card ∧ (u ∩ v).card ≤ 3)
def adj (a b : Tile) := p a.1 b.1 && p a.1 b.2 && p a.2 b.1 && p a.2 b.2

def meet (u v w : Side) := decide (0 < ((u ∩ v) ∩ w).card)
def both (u v : Side) (c : Tile) := meet u v c.1 && meet u v c.2
def good (a b c : Tile) := both a.1 b.1 c && both a.1 b.2 c &&
  both a.2 b.1 c && both a.2 b.2 c

def three (a b c d : Bool) := if a then
  (if b then c || d else c && d) else b && c && d

def four (a b c d : Tile) :=
  three (good a b c) (good a b d) (good a c d) (good b c d)

def choices (d : I) : List Tile :=
  match d.val with
  | 0 => [
    ({0,1,2,3}, {0,4,5,6}),
    ({0,1,2,4}, {0,3,5,6}),
    ({0,1,2,5}, {0,3,4,6}),
    ({0,1,2,6}, {0,3,4,5}),
    ({0,1,3,4}, {0,2,5,6}),
    ({0,1,3,5}, {0,2,4,6}),
    ({0,1,3,6}, {0,2,4,5}),
    ({0,1,4,5}, {0,2,3,6}),
    ({0,1,4,6}, {0,2,3,5}),
    ({0,1,5,6}, {0,2,3,4})]
  | 1 => [
    ({0,1,2,3}, {1,4,5,6}),
    ({0,1,2,4}, {1,3,5,6}),
    ({0,1,2,5}, {1,3,4,6}),
    ({0,1,2,6}, {1,3,4,5}),
    ({0,1,3,4}, {1,2,5,6}),
    ({0,1,3,5}, {1,2,4,6}),
    ({0,1,3,6}, {1,2,4,5}),
    ({0,1,4,5}, {1,2,3,6}),
    ({0,1,4,6}, {1,2,3,5}),
    ({0,1,5,6}, {1,2,3,4})]
  | 2 => [
    ({0,1,2,3}, {2,4,5,6}),
    ({0,1,2,4}, {2,3,5,6}),
    ({0,1,2,5}, {2,3,4,6}),
    ({0,1,2,6}, {2,3,4,5}),
    ({0,2,3,4}, {1,2,5,6}),
    ({0,2,3,5}, {1,2,4,6}),
    ({0,2,3,6}, {1,2,4,5}),
    ({0,2,4,5}, {1,2,3,6}),
    ({0,2,4,6}, {1,2,3,5}),
    ({0,2,5,6}, {1,2,3,4})]
  | 3 => [
    ({0,1,2,3}, {3,4,5,6}),
    ({0,1,3,4}, {2,3,5,6}),
    ({0,1,3,5}, {2,3,4,6}),
    ({0,1,3,6}, {2,3,4,5}),
    ({0,2,3,4}, {1,3,5,6}),
    ({0,2,3,5}, {1,3,4,6}),
    ({0,2,3,6}, {1,3,4,5}),
    ({0,3,4,5}, {1,2,3,6}),
    ({0,3,4,6}, {1,2,3,5}),
    ({0,3,5,6}, {1,2,3,4})]
  | 4 => [
    ({0,1,2,4}, {3,4,5,6}),
    ({0,1,3,4}, {2,4,5,6}),
    ({0,1,4,5}, {2,3,4,6}),
    ({0,1,4,6}, {2,3,4,5}),
    ({0,2,3,4}, {1,4,5,6}),
    ({0,2,4,5}, {1,3,4,6}),
    ({0,2,4,6}, {1,3,4,5}),
    ({0,3,4,5}, {1,2,4,6}),
    ({0,3,4,6}, {1,2,4,5}),
    ({0,4,5,6}, {1,2,3,4})]
  | 5 => [
    ({0,1,2,5}, {3,4,5,6}),
    ({0,1,3,5}, {2,4,5,6}),
    ({0,1,4,5}, {2,3,5,6}),
    ({0,1,5,6}, {2,3,4,5}),
    ({0,2,3,5}, {1,4,5,6}),
    ({0,2,4,5}, {1,3,5,6}),
    ({0,2,5,6}, {1,3,4,5}),
    ({0,3,4,5}, {1,2,5,6}),
    ({0,3,5,6}, {1,2,4,5}),
    ({0,4,5,6}, {1,2,3,5})]
  | _ => [
    ({0,1,2,6}, {3,4,5,6}),
    ({0,1,3,6}, {2,4,5,6}),
    ({0,1,4,6}, {2,3,5,6}),
    ({0,1,5,6}, {2,3,4,6}),
    ({0,2,3,6}, {1,4,5,6}),
    ({0,2,4,6}, {1,3,5,6}),
    ({0,2,5,6}, {1,3,4,6}),
    ({0,3,4,6}, {1,2,5,6}),
    ({0,3,5,6}, {1,2,4,6}),
    ({0,4,5,6}, {1,2,3,6})]

def twoList (d : I) := (choices d).filter fun a => decide ((a.1 ∩ ({3,4,5,6} : Side)).card = 2)

def partial4 (a b c d : Tile) :=
  adj a d && adj b d && adj c d && four a b c d

def partial5 (a b c d e : Tile) :=
  adj a e && adj b e && adj c e && adj d e &&
  four a b c e && four a b d e && four a c d e && four b c d e

def partial6 (a b c d e f : Tile) :=
  adj a f && adj b f && adj c f && adj d f && adj e f &&
  four a b c f && four a b d f && four a b e f &&
  four a c d f && four a c e f && four a d e f &&
  four b c d f && four b c e f && four b d e f && four c d e f

def test5 := (twoList 0).any fun a =>
  (twoList 0).any fun b => adj a b &&
  (twoList 1).any fun c => adj a c && adj b c &&
  (twoList 1).any fun d => partial4 a b c d &&
  (twoList 2).any fun e => partial5 a b c d e

def test6 := (choices 0).any fun a =>
  (choices 1).any fun b => adj a b &&
  (choices 2).any fun c => adj a c && adj b c &&
  (choices 3).any fun d => partial4 a b c d &&
  (choices 4).any fun e => partial5 a b c d e &&
  (choices 5).any fun f => partial6 a b c d e f

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem test5_false : test5 = false := by decide +kernel
theorem test6_false : test6 = false := by decide +kernel

end C1794.Terminal
