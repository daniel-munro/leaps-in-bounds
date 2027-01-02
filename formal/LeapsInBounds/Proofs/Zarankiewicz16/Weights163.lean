
namespace LeapsInBounds.Proofs.Zarankiewicz16
namespace Karp.W163
def off : Nat := 96000
def m : Nat := 6000
def u : List (List Nat) := [[],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,52896],[0,0,0,0,0,0,0,0,0,0,0,0,0,52896],[0,0,0,0,0,0,0,0,0,0,0,0,52896],[0,0,0,0,0,0,0,65232,63024],[0,0,0,0,0,0,65232],[139392,114400,81936,65488,58560,65232,63024,60240],[115072,81936,73120,65968,65232,63024,60240,57424,53440],[89152,80768,73376,68144,64784,61536,57904,53776],[88400,81184,73968,68768,63696,60288,55808],[88592,80688,74528,69232,64640,60560],[88192,81424,75680,70624,67264],[88720,81248,76976,74448],[89360,83312,81632],[89664,88816],[96000]]
def uGet (d c : Nat) : Nat := (u.getD d []).getD (c - d - 1) 0
def g : List (List Nat) := (List.range 17).map fun d => (List.range 17).map fun c => if c = d then 96000 else if d < c then uGet d c else 192000 - uGet c d
def mn : List (List Nat) := g.map fun r => match r with | [] => [] | a :: t => t.scanl min a
def cp (a b : Nat) : List Nat := [0,16,32,48,51,60,69,80,89,96,a,b,192,208,224,240,256]
def cap : List (List Nat) := List.replicate 11 (cp 102 110) ++ [cp 104 110] ++ List.replicate 5 (cp 104 111)
end Karp.W163
end LeapsInBounds.Proofs.Zarankiewicz16
