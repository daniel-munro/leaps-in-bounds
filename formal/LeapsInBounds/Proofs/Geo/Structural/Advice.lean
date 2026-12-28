import LeapsInBounds.Proofs.Geo.Structural.Schedule

/- This is an untrusted witness generator. It emits only job lists and literal
   Plan constructors. The original roster, checkList and proof of soundness are
   independent. Failed guesses cannot discharge the kernel decision. -/
namespace C1584.Geo.Structural.Advice
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
abbrev N := List Nat
abbrev Rect := List N
private def rows := List.range 8
private def columns := List.range 13
private def masks8 := List.range 256
private def bit (x i : Nat) := (x >>> i) &&& 1
private def wt (x : Nat) :=
  let b := x - ((x >>> 1) &&& 21845)
  let c := (b &&& 13107) + ((b >>> 2) &&& 13107)
  let d := (c + (c >>> 4)) &&& 3855
  (d + (d >>> 8)) &&& 31
private def basis := [10922,6553,19660,1927,21202,25057,13492,21802,26137,13132,30727,11602,7777,19252]
private def pairs (l : N) := l.zipIdx.flatMap fun (x,i) => (l.drop (i+1)).map (x,·)
private def tiesOf (l : N) := l.foldl (fun z x =>
  let b := x >>> 7
  z &&& (127 ^^^ (b ^^^ (b >>> 1)))) 127
private def ordered (z b : Nat) := (b >>> 1) &&& (255 ^^^ b) &&& z == 0

def jobs (traces : N) : List (N × N) :=
  let ps := traces.foldr (fun a acc =>
    let h := acc.map fun p => (p.1,a::p.2)
    if wt a == 3 then h ++ (acc.map fun p => (a::p.1,p.2)) else h) [([],[])]
  (ps.filter fun p => decide (p.2.length ≤ 7)).eraseDups

private def low : N → N → Rect
  | [],u => [u]
  | a::as,u =>
    let z := tiesOf u
    let ps := pairs u
    masks8.reverse.flatMap fun b =>
      let m := a ||| (b <<< 7)
      if wt b == 4 && ordered z b && u.all (fun p => wt (p &&& m) == 3) &&
          ps.all (fun (p,q) => let w := wt (p &&& q &&& m); w == 1 || w == 3)
      then low as (m::u) else []

private def tally (l : N) (r : Nat) := l.foldl (fun s x => s + bit x (7+r)) 0
private def domain (l : N) (a : Nat) : N :=
  let u := 127::l
  let ps := pairs u
  let cap := rows.map fun i => (i,7-tally l i)
  masks8.filterMap fun b =>
    let m := a ||| (b <<< 7)
    if 8 ≤ wt m && wt m ≤ l.length+2 &&
        cap.all (fun (i,r) => bit b i ≤ r && r < 13-l.length+bit b i) &&
        u.all (fun p => let w := wt (m &&& p); 3 ≤ w && w ≤ 5) &&
        ps.all (fun (p,q) =>
          let t := m &&& p &&& q
          t != 0 && ((wt (p &&& m) != 3 && wt (q &&& m) != 3) || wt t % 2 == 1))
    then some m else none

private def key (l : N) (i : Nat) := l.foldl (fun z m => z*2+bit m (7+i)) 0
private def sorted (l : N) := rows.mergeSort fun i j => key l i ≤ key l j
private def chartFor : N → N → N → N
  | [],_,cs => cs
  | a::as,u,cs =>
    let us := u ++ [a]
    let vs := (rows.map (key us)).mergeSort
    let p := basis.find? fun q => q &&& 127 == a &&& 127 && !cs.contains q &&
      (rows.map (key (cs ++ [q]))).mergeSort == vs
    chartFor as us (cs ++ [p.getD 0])
private def frameFor (l : N) :=
  let p := sorted (chartFor l [] [])
  let t := sorted l
  rows.map fun i => t[p.idxOf i]?.getD 0
private def planesFor (f : N) := basis.map fun p =>
  rows.foldl (fun m i => m ||| (bit p (7+i) <<< (7+f[i]?.getD 0))) (p &&& 127)
private def has (p m : Nat) := p &&& m == p
private def ordinary (ps d : N) := d.all fun m => ps.any (has · m)
private def ix {α} (d : List α) := List.range d.length
private def mask (d : N) := d.foldl (fun x m => x ||| (1 <<< (m >>> 7))) 0
private def rest (d a : N) := d.filter fun m => !a.contains m
private def get (d : Rect) (i : Nat) := d[i]?.getD []
private def pick (d : Rect) (score : N → Nat) :=
  (ix d).foldl (fun j i =>
    let k := score (get d i)
    if k > 1 && (j == d.length || k < score (get d j)) then i else j) d.length
private def triple (i j k : Nat) : Plan := .miss i j k

private def conflict (u : N) (d : Rect) : Option (Nat × N × Plan) := Id.run do
  for i in ix d do
    let [m] := get d i | continue
    for j in ix d do
      if i == j then continue
      for h in ix u do
        let p := u[h]?.getD 0
        if wt (p &&& m) != 3 then continue
        let a := (get d j).filter fun n => wt (p &&& n) == 3 && wt (p &&& n &&& m) % 2 == 0
        if !a.isEmpty then return some (j,a,.par h (u.length+i) (u.length+j))
  return none

private def pencil (u f : N) : Nat → Rect → Plan
  | 0,_ => .empty 13
  | fuel+1,d => Id.run do
    if let some i := d.findIdx? List.isEmpty then return .empty (u.length+i)
    for b in List.range 16 do
      let g := f.map fun x => x ^^^ bit b (x/2)
      if d.all (ordinary (planesFor g)) then return .plain g
    if let some (j,a,h) := conflict u d then
      let c := rest (get d j) a
      if c.isEmpty then return h
      return .cut (u.length+j) (mask a) h (pencil u f fuel (d.set j c))
    let i := pick d List.length
    let a := (get d i).take 1
    return .cut (u.length+i) (mask a) (pencil u f fuel (d.set i a))
      (pencil u f fuel (d.set i ((get d i).drop 1)))

private def lo (l : N) := l.foldl (· &&& ·) 32767
private def hi (l : N) := l.foldl (· ||| ·) 0
private def keyFor (ps : N) (m : Nat) := (ps.find? (has · m)).getD m

/- A rectangle can close immediately or split, with one forced child. -/
private inductive Step where
  | stop (p : Plan)
  | force (i : Nat) (a : N) (p : Plan)
  | choose

private def tighten (u : N) (d : Rect) : Step := Id.run do
  if let some i := d.findIdx? List.isEmpty then return .stop (.empty (u.length+i))
  let mn := u ++ d.map lo
  let mx := u ++ d.map hi
  for r in rows do
    if tally mn r > 7 || tally mx r < 7 then return .stop (.row r)
  let ls := d.map fun a => a.foldl (fun v x => min v (wt x)) 16
  let s := 7*u.length+ls.sum
  if s > 98 then return .stop .sum
  let atM := fun i : Nat => mx[i]?.getD 0
  for (i,j) in pairs columns do
    let ij := atM i &&& atM j
    for t in columns.drop (j+1) do
      if ij &&& atM t == 0 then return .stop (.miss i j t)
  for j in ix d do
    let v := get d j
    if v.length == 1 then continue
    let i := u.length+j
    let x := mn[i]?.getD 0
    for r in rows do
      if bit x (7+r) == bit (atM i) (7+r) then continue
      let z := if tally mn r == 7 then 1 else if tally mx r == 7 then 0 else 2
      if z != 2 then return .force j (v.filter fun m => bit m (7+r) == z) (.row r)
    let a := v.filter fun m => decide (wt m > ls[j]?.getD 0 + (98-s))
    if !a.isEmpty then return .force j a .sum
    for (p,q) in pairs (columns.erase i) do
      let t := atM p &&& atM q
      if t &&& x != 0 then continue
      let b := v.filter fun m => m &&& t == 0
      if !b.isEmpty then return .force j b (.miss p q i)
  return .choose

/- Read low bits first. Zero asks for a plane split. A digit 1, 2 or 3
   requests a drawing, omitting 0, 1 or 2 incidences at seven-bit addresses. -/
private def box (u f ps : N) : Nat → Rect → StateM Nat Plan
  | 0,_ => pure (.empty 13)
  | fuel+1,d => do
    match tighten u d with
    | .stop p => return p
    | .force j a p =>
      return .cut (u.length+j) (mask a) p (← box u f ps fuel (d.set j (rest (get d j) a)))
    | .choose =>
      let mode := (← getThe Nat) % 4
      modifyThe Nat (· >>> 2)
      if mode > 0 then
        let mut bs := (u ++ d.map lo).map (· >>> 7)
        for _ in List.range (mode-1) do
          let pos := (← getThe Nat) % 128
          modifyThe Nat (· >>> 7)
          bs := bs.modify (pos%16) fun b => b ^^^ (1 <<< (pos/16))
        return .draw f bs
      let j := pick d fun a => (a.map (keyFor ps)).eraseDups.length
      let i := if j < d.length then j else pick d List.length
      let v := get d i
      let a := if j == d.length then v.take 1 else
        v.filter fun m => keyFor ps m == keyFor ps (v.headD 0)
      let y ← box u f ps fuel (d.set i a)
      let n ← box u f ps fuel (d.set i (rest v a))
      return .cut (u.length+i) (mask a) y n

private def resolve (u f ps : N) : Nat → Rect → StateM Nat Plan
  | 0,_ => pure (.empty 13)
  | fuel+1,d => do
    if let some i := d.findIdx? List.isEmpty then return .empty (u.length+i)
    for j in ix d do
      let v := get d j
      let a := v.filter fun m => !(ps.any (has · m))
      if a.isEmpty then continue
      let y ← box u f ps 128 (d.set j a)
      if a == v then return y
      let n ← resolve u f ps fuel (d.set j (rest v a))
      return .cut (u.length+j) (mask a) y n
    return .plain f

private def build (hs u : N) : StateM Nat Plan := do
  for i in rows do
    if tally u i > 7 || tally u i + hs.length < 7 then return .row i
  let f := frameFor u.reverse
  let z := tiesOf u
  let d := hs.reverse.map (domain u)
  let d := d.modify 0 fun ds => ds.filter fun m => ordered z (m >>> 7)
  if z != 0 then return pencil u f 128 d
  resolve u f (planesFor f) 16 d

def decode (js : List (N × N)) : StateM Nat (List Plan) := do
  let mut ans := []
  for (l,h) in js do
    for u in low l [] do
      ans := (← build h u)::ans
  return ans.reverse
end C1584.Geo.Structural.Advice
