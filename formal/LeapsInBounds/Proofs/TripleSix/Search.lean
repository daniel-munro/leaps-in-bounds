module
public import LeapsInBounds.Proofs.TripleSix.Tables


@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000

/-- A table used to locate one set bit in a 512-bit word. Every use is
checked by the search or verified by the soundness proof. -/
def pick (m : ℕ) : ℕ :=
  let one := m ^^^ (m &&& (m - 1))
  (0x4160c2483cd84b85845366e09133d70c5584a7e9ccb9c290149513d9dec6cc3f04ad6d854c941b6a7ee998149cd1d4b5f05df92c1c14002d1c87bd4cda3ac47d384c02babaddcd85c9a66f250efb6f7ba82af768666a242be09d656914253342c0e0063a6ff754ba303afc14e800051b486393dc7c356a9ff3778c76d9c49d3eac6e1cf5831f2c45d5e66b7e639d58861fa4f039a52de69d515977f30dc516f800a8fc95924de2a50f936739d159e0b34fc2729dc572c7ca4d8e87f053b95a313b0b8dc3e706fa5d45dc003eedd74c7ad1bad0f3b1fa3f1517f424500608a492b50443237e55e3badd7cf65ad1caaa68019037fb7c9d41e23db58dc56bceab8fb0818fb2e23ba7c4d613fe40782c90630b4580b0cebbb818733a8e7e8eb3f98691cfe309400208239ae1298087a1513cca51a52cc6be05b263b5dc84e8d5ebe86c01c7a90e7e6bf56f324af1dede954854477f294167b7dd17445bef3e500bf6da9fef1360e6c59e47a2c65cbd5cfb02a5272c92fa2003e32354649cd9d691c6287bb17bdc9127179bd05c0775bd5ac758f8bc44c0a442036bbb73b11b4ce3fd9d3476335cb70fec5da4c7f1dc80b315ae8c1a7d17e08c2f0008b060729b25266ab5ed0255d0d71870bee5bc2f284ef501bd737d13fb5fd6bb123a64ab405372e0048b239c381ebdd11f296fabab1e90d20356dc6b1dd2c5adb604b3b2c973a6fb8b84206641a7675ce2af5de839fdc89dfc6198e012d90e6cf3102d6a884348cf456a4a58e945a053456d7882b8fecc52ccd43f5233e81274804ad207f52b870c89003404a86202948040000 >>> (9*(one % 523))) &&& 511

/-- A simultaneous universal test on the set bits, with an explicit work cap. -/
def everyBit (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, m => m == 0
  | f+1, m =>
    if m == 0 then true else
      let i := pick m
      p i && everyBit p f (m ^^^ 2^i)

/-- Bit planes of the nine row degrees, from least to most significant. -/
structure State where
  a : ℕ
  b : ℕ
  c : ℕ
  free : ℕ
  sym : ℕ
  live : ℕ
  triples : ℕ
  word : ℕ

def initial : State := ⟨0,0,0,45,510,allWords ^^^ cap 2,0,0⟩

def full (s : State) : ℕ := s.a &&& s.c &&& (511 ^^^ s.b) &&& 511

def due (s : State) (n : ℕ) : ℕ :=
  if n > 5 then 0 else
  let r := 5 - n
  (if r &&& 1 == 0 then 511 ^^^ s.a else s.a) &&&
  (if r &&& 2 == 0 then 511 ^^^ s.b else s.b) &&&
  (if r &&& 4 == 0 then 511 ^^^ s.c else s.c) &&& 511

def options (s : State) (n : ℕ) : ℕ :=
  s.live &&& symOK s.sym &&& cap (s.free / n) &&&
    (allWords ^^^ touch (full s)) &&& required (due s n)

def forbidMore : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => m
  | f+1, h, m =>
    if h == 0 then m else
      let i := pick h
      if h.testBit i then forbidMore f (h ^^^ 2^i) (m &&& (allWords ^^^ twice i)) else m

def nextState (s : State) (x : ℕ) : State :=
  let t := wt x == 3
  let h := s.triples &&& twice x
  let g := if t && h != 0 then h ||| 2^x else h
  let l := s.live &&& touch x &&& later x
  let l := if t then l &&& (allWords ^^^ required x) else l
  ⟨s.a ^^^ x, s.b ^^^ (s.a &&& x), s.c ^^^ (s.a &&& s.b &&& x),
   s.free - wt x, s.sym &&& (511 ^^^ (x ^^^ (x <<< 1))),
   forbidMore 12 g l, if t then s.triples ||| 2^x else s.triples, 512*s.word + x⟩

def explore (endTest : State → Bool) (remaining : ℕ) : ℕ → State → Bool
  | 0, s => endTest s
  | d+1, s => everyBit (fun x => explore endTest remaining d (nextState s x)) 512
      (options s (remaining + d + 1))

end LeapsInBounds.Proofs.TripleSix
