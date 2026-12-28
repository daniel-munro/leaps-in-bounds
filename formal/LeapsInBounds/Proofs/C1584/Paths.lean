module
public import LeapsInBounds.Proofs.C1584.Domain
@[expose] public section
namespace C1584.Scan

local macro "tagRow " a:num* "|" b:num* : term => do
  let u ← a.mapM fun n => `(($n,true))
  let v ← b.mapM fun n => `(($n,false))
  let l := u ++ v
  `([$l,*])

def path0 : List Tag := tagRow 7 7 25 25 42 44 | 50 74 97 97 86 92 116
def path1 : List Tag := tagRow 7 7 25 25 42 74 | 116 92 97 50 44 97 86
def path2 : List Tag := tagRow 7 7 25 25 42 97 | 116 92 74 44 50 86 97
def path3 : List Tag := tagRow 7 7 25 25 44 50 | 116 42 86 97 74 97 92
def path4 : List Tag := tagRow 7 7 25 25 44 74 | 116 86 92 50 42 97 97
def path5 : List Tag := tagRow 7 7 25 25 44 97 | 86 116 42 97 92 74 50
def path6 : List Tag := tagRow 7 7 25 25 74 97 | 116 92 86 44 97 42 50
def path7 : List Tag := tagRow 7 7 25 25 97 97 | 116 42 74 92 50 44 86
def path8 : List Tag := tagRow 7 7 25 42 44 50 | 25 74 97 97 86 92 116
def path9 : List Tag := tagRow 7 7 25 42 44 74 | 25 50 97 97 86 92 116
def path10 : List Tag := tagRow 7 7 25 42 44 97 | 25 50 74 97 86 92 116
def path11 : List Tag := tagRow 7 7 25 42 50 74 | 116 97 97 44 86 92 25
def path12 : List Tag := tagRow 7 7 25 42 50 97 | 92 116 25 86 44 74 97
def path13 : List Tag := tagRow 7 7 25 44 50 74 | 116 92 86 97 25 97 42
def path14 : List Tag := tagRow 7 7 25 44 50 97 | 92 116 42 25 86 97 74
def path15 : List Tag := tagRow 7 7 25 50 74 97 | 92 116 42 25 86 97 44
def path16 : List Tag := tagRow 7 7 42 44 50 74 | 25 25 97 97 86 92 116
def path17 : List Tag := tagRow 7 25 42 44 50 74 | 116 7 97 92 25 86 97
def path18 : List Tag := tagRow 7 25 42 44 50 97 | 86 92 7 116 97 74 25
def path19 : List Tag := tagRow 7 25 44 50 74 97 | 92 116 86 25 97 7 42
def path20 : List Tag := tagRow 7 7 25 25 42 44 50 | 74 97 97 86 92 116
def path21 : List Tag := tagRow 7 7 25 25 42 44 74 | 50 97 97 86 92 116
def path22 : List Tag := tagRow 7 7 25 25 42 44 97 | 50 74 97 86 92 116
def path23 : List Tag := tagRow 7 7 25 25 42 74 97 | 116 86 44 50 92 97
def path24 : List Tag := tagRow 7 7 25 25 42 97 97 | 92 116 86 50 74 44
def path25 : List Tag := tagRow 7 7 25 25 44 50 74 | 116 86 97 42 92 97
def path26 : List Tag := tagRow 7 7 25 25 44 50 97 | 92 86 116 74 42 97
def path27 : List Tag := tagRow 7 7 25 25 44 74 97 | 116 86 42 97 92 50
def path28 : List Tag := tagRow 7 7 25 25 44 97 97 | 86 42 92 116 50 74
def path29 : List Tag := tagRow 7 7 25 42 44 50 74 | 25 97 97 86 92 116
def path30 : List Tag := tagRow 7 7 25 42 44 50 97 | 25 74 97 86 92 116
def path31 : List Tag := tagRow 7 7 25 42 50 74 97 | 116 92 97 25 44 86
def path32 : List Tag := tagRow 7 7 25 44 50 74 97 | 116 86 42 97 25 92
def path33 : List Tag := tagRow 7 25 42 44 50 74 97 | 86 97 92 25 116 7
def path34 : List Tag := tagRow 7 7 25 25 42 44 50 74 | 97 97 86 92 116
def path35 : List Tag := tagRow 7 7 25 25 42 44 50 97 | 74 97 86 92 116
def path36 : List Tag := tagRow 7 7 25 25 42 44 74 97 | 50 97 86 92 116
def path37 : List Tag := tagRow 7 7 25 25 42 44 97 97 | 50 74 86 92 116
def path38 : List Tag := tagRow 7 7 25 25 44 50 74 97 | 116 92 86 97 42
def path39 : List Tag := tagRow 7 7 25 25 44 50 97 97 | 92 86 116 42 74
def path40 : List Tag := tagRow 7 7 25 42 44 50 74 97 | 25 97 86 92 116
def path41 : List Tag := tagRow 7 7 25 25 42 44 50 74 97 | 97 86 92 116
def path42 : List Tag := tagRow 7 7 25 25 42 44 50 97 97 | 74 86 92 116
def path43 : List Tag := tagRow 7 7 25 25 44 50 74 97 97 | 86 116 42 92
def path44 : List Tag := tagRow 7 7 25 25 42 44 50 74 97 97 | 86 92 116
end C1584.Scan
