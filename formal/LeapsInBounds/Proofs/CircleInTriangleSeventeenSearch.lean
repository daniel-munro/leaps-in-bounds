import LeapsInBounds.Proofs.CircleInTriangleSeventeenLocal
import Lean

/-!
# A certificate for the sharp lower bound for seventeen unit disks

The table gives 279 trees, each excluding a set of occupied cells.
At each cut one coordinate is bounded on one side of an integer or the
other. The formulas for distances, interval updates and the three local
leaves are in the companion modules. An elaborator builds proof terms
from the table. Every inequality and branch is checked by the kernel.

Prepared by OpenAI Codex for Leaps in Bounds.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

namespace T17
open LeapsInBounds LeapsInBounds.CircleInTriangle

structure Held {s : ℕ} (m : Packing s) (i : ℕ) (u : Box) : Prop where
  active : live s i = true
  box : Inside u (m.p i)

theorem initial {s : ℕ} (m : Packing s) (i : ℕ) (hi : live s i = true) :
    Held m i (start i) := ⟨hi,m.init i hi⟩

theorem bad {s : ℕ} (m : Packing s) (i j : ℕ) (u v : Box)
    (hi : Held m i u) (hj : Held m j v)
    (test : (decide (i ≠ j) && close u v) = true) : False := by
  obtain ⟨ne,e⟩ := Bool.and_eq_true_iff.mp test
  exact close_sound (m.valid i hi.active) (m.valid j hj.active) hi.box hj.box e
    (m.apart i j hi.active hj.active (of_decide_eq_true ne))

theorem fork {s : ℕ} (m : Packing s) (i : ℕ) (u : Box) (k t : ℕ)
    (hi : Held m i u) (h : decide (k < 3) = true)
    (left : Held m i (side u k t) → False)
    (right : Held m i (side u (k+3) t) → False) : False := by
  rcases split_sound (m.valid i hi.active) hi.box k t (of_decide_eq_true h) with e | e
  · exact left ⟨hi.active,e⟩
  · exact right ⟨hi.active,e⟩

theorem retainLo {s : ℕ} (m : Packing s) (i j : ℕ) (u v : Box) (k t : ℕ)
    (hi : Held m i u) (hj : Held m j v) (h : decide (k < 3) = true)
    (test : (decide (i ≠ j) && close (side u (k+3) t) v) = true) :
    Held m i (side u k t) := by
  rcases split_sound (m.valid i hi.active) hi.box k t (of_decide_eq_true h) with e | e
  · exact ⟨hi.active,e⟩
  · exact False.elim (bad m i j (side u (k+3) t) v ⟨hi.active,e⟩ hj test)

theorem retainHi {s : ℕ} (m : Packing s) (i j : ℕ) (u v : Box) (k t : ℕ)
    (hi : Held m i u) (hj : Held m j v) (h : decide (k < 3) = true)
    (test : (decide (i ≠ j) && close (side u k t) v) = true) :
    Held m i (side u (k+3) t) := by
  rcases split_sound (m.valid i hi.active) hi.box k t (of_decide_eq_true h) with e | e
  · exact False.elim (bad m i j (side u k t) v ⟨hi.active,e⟩ hj test)
  · exact ⟨hi.active,e⟩

theorem local_box1 (m : Packing 1669055) (i : ℕ) (u : Box)
    (hi : Held m i u) (test : within u (Core1.zone i) = true) :
    Inside (Core1.zone i) (m.p i) := inner_box hi.box test

theorem local_box6 (m : Packing 3833663) (i : ℕ) (u : Box)
    (hi : Held m i u) (test : within u (Core6.zone i) = true) :
    Inside (Core6.zone i) (m.p i) := inner_box hi.box test

theorem local_box12 (m : Packing 3899195) (i : ℕ) (u : Box)
    (hi : Held m i u) (test : within u (Core12.zone i) = true) :
    Inside (Core12.zone i) (m.p i) := inner_box hi.box test

namespace Replay

open Lean Meta

private def trueRefl : Expr :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)

private def literal (u : Box) : Expr :=
  mkApp6 (mkConst ``Box.mk) (mkNatLit u.x) (mkNatLit u.y) (mkNatLit u.z)
    (mkNatLit u.u) (mkNatLit u.v) (mkNatLit u.w)

private structure Entry where
  bounds : Box
  term : Expr
  deriving Inhabited

private structure Input where
  mask : Nat
  model : Expr
  tokens : Array Nat

private def Input.apply (s : Input) (name : Name) : Expr :=
  mkApp2 (mkConst name) (mkNatLit s.mask) s.model

private def endpoint (b : Box) : Nat → Nat
  | 0 => b.x
  | 1 => b.y
  | 2 => b.z
  | 3 => b.u
  | 4 => b.v
  | _ => b.w

/-- Propose the strongest trim by bisection. The result is checked by
retainLo or retainHi. Soundness requires no monotonicity assumption. -/
private def threshold (u v : Box) (k : Nat) : Nat := Id.run do
  let d := (k+3)%6
  let mut good := endpoint u k
  let mut bad := endpoint u d
  for _ in [:19] do
    let mid := (good+bad)/2
    if mid == good || mid == bad then break
    if close (side u d mid) v then good := mid else bad := mid
  return good

/-- The expanded instructions are i+32*j+1024*k+8192*t. For k below 6,
retain a bound on cell i via j. For k=6 split axis j of i at t. For k=7,
t=0 uses a pair contradiction, otherwise use local reference t-1. -/
private partial def branch (s : Input) (base : Array Entry) (pos : Nat) :
    MetaM (Expr × Nat) := do
  let mut cur := base
  for n in [pos:s.tokens.size] do
    let x := s.tokens[n]!
    let i := x%32
    let j := x/32%32
    let k := x/1024%8
    let t := x/8192
    let u := cur[i]!
    let v := cur[j]!
    let cells (name : Name) := mkApp4 (s.apply name) (mkNatLit i) (mkNatLit j)
      (literal u.bounds) (literal v.bounds)
    if k < 6 then
      let q := threshold u.bounds v.bounds k
      let rule := cells (if k < 3 then ``retainLo else ``retainHi)
      let proof := mkApp6 rule (mkNatLit (k%3)) (mkNatLit q) u.term v.term trueRefl trueRefl
      cur := cur.set! i ⟨side u.bounds k q,proof⟩
    else if k == 6 then
      let state := cur
      let child (d atPos : Nat) := do
        let box := side u.bounds d t
        let type := mkApp2 (s.apply ``Held) (mkNatLit i) (literal box)
        withLocalDeclD `bound type fun z => do
          let (body,next) ← branch s (state.set! i ⟨box,z⟩) atPos
          return (← mkLambdaFVars #[z] body,next)
      let (l,next) ← child j (n+1)
      let (r,stop) ← child (j+3) next
      let rule := mkApp4 (s.apply ``fork) (mkNatLit i) (literal u.bounds) (mkNatLit j) (mkNatLit t)
      return (mkApp4 rule u.term trueRefl l r,stop)
    else if t == 0 then
      return (mkApp3 (cells ``bad) u.term v.term trueRefl,n+1)
    else
      let (name,rule) ← match t-1 with
        | 1 => pure (``Core1.local_end, ``local_box1)
        | 6 => pure (``Core6.local_end, ``local_box6)
        | 12 => pure (``Core12.local_end, ``local_box12)
        | _ => throwError "invalid terminal"
      let mut proof := mkApp (mkConst name) s.model
      for a in [0:25] do
        if live s.mask a then
          let w := cur[a]!
          proof := mkApp proof (mkApp5 (mkConst rule) s.model (mkNatLit a)
            (literal w.bounds) w.term trueRefl)
      return (proof,n+1)
  throwError "missing terminal at {pos}"

private def tag (m : Nat) := Name.str `T17 s!"rule{m}"

private def refutation (m : Nat) (value : Expr) : Declaration :=
  .thmDecl {name := tag m,levelParams := [],type := mkApp (mkConst ``Refuted) (mkNatLit m),value}

private def assemble (mask : Nat) (tokens : Array Nat) : MetaM Declaration := do
  let type := mkApp (mkConst ``Packing) (mkNatLit mask)
  let value ← withLocalDeclD `m type fun m => do
    let s : Input := ⟨mask,m,tokens⟩
    let mut entries := #[]
    for i in [0:25] do
      entries := entries.push (Entry.mk (start i) (mkApp2 (s.apply ``initial) (mkNatLit i) trueRefl))
    let (body,stop) ← branch s entries 0
    if stop != tokens.size then throwError "unused instructions"
    mkLambdaFVars #[m] body
  return refutation mask value

private def imageMask (p : Nat → Nat) (s : Nat) : Nat := Id.run do
  let mut out := 0
  for i in [:25] do
    if s.testBit i then out := out ||| (1 <<< p i)
  return out

private def images (s : Nat) : CoreM Unit := do
  let mut a := s
  for left in [true,false,true,false,true] do
    let perm : Array Nat := if left then
      #[0,5,9,12,14,1,6,10,13,2,7,11,3,8,4,15,19,22,24,16,20,23,17,21,18]
    else
      #[4,3,2,1,0,8,7,6,5,11,10,9,13,12,14,18,17,16,15,21,20,19,23,22,24]
    let t := imageMask (fun i => perm[i]!) a
    if !(← getEnv).contains (tag t) then
      let proof := mkApp4 (mkConst (if left then ``swapXY else ``swapYZ)) (mkNatLit a)
        (mkNatLit t) (mkConst (tag a)) trueRefl
      addDecl (refutation t proof)
    a := t

/-- Characters A-Z, a-z, 0-9, + and / denote the numbers 0 to 63.
Codes below 54 are single characters. Larger codes are 54+64*(a-54)+b. -/
private def decode (dict : Array Nat) (s : String) : CoreM (Array Nat) := do
  let mut toks := #[]
  let mut carry := 0
  for c in s.toList do
    if c.isWhitespace then continue
    let n := c.toNat
    let v := if 65 ≤ n && n ≤ 90 then n-65 else if 97 ≤ n && n ≤ 122 then n-71
      else if 48 ≤ n && n ≤ 57 then n+4 else if n == 43 then 62 else if n == 47 then 63 else 64
    if v == 64 then throwError "unknown character"
    if carry == 0 && v ≥ 54 then
      carry := 54+64*(v-54)
    else
      let some tok := dict[carry+v]? | throwError "invalid code"
      toks := toks.push tok
      carry := 0
  if carry != 0 then throwError "partial code"
  return toks

private def dictionary : Array Nat := #[
  3247,2575,2608,4623,1520,5286,1039,3696,518,3728,5135,15,3729,1190,4755,
  5299,5616,4209,2161,551,2278,2661,485,2707,1571,5649,3366,3379,4788,2740,
  80,4656,3398,113,564,3280,5748,1553,1203,1652,2407,650,1322,2694,5234,
  2179,5319,3718,2727,1681,1671,3233,2737,212,2641,4176,3331,3796,1418,3346,
  1648,3466,2794,2194,5168,5671,5201,71,4775,2704,2410,1714,3818,4326,3412,
  531,3431,3445,1351,1748,617,179,3761,1451,1586,5355,2146,5781,1318,5332,
  2561,3828,4373,2113,1199,48,5418,3313,1685,3586,5322,4627,1538,2474,2771,
  2421,4614,3465,5638,4742,2804,3399,2325,532,4693,527,4359,486,2128,3795,
  2627,4242,4340,4471,5289,1771,1223,5430,1232,5191,2508,1025,1638,4660,2441,
  2387,4458,277,146,4854,496,1331,2374,70,4363,3478,4330,4227,1384,5,
  4199,1334,103,4428,244,81,4689,683,2761,2311,5634,3511,5606,4647,3685,
  3719,1704,584,3499,499,5770,659,234,3862,5187,529,2806,1430,4297,1091,
  2594,1265,3299,1738,3850,593,2828,3432,4425,5463,169,5652,3498,5224,300,
  3312,5667,3544,2292,310,565,2705,3815,2160,560,4194,2288,662,5365,1394,
  3829,4745,3686,1805,1751,3375,663,2423,202,1485,5834,4842,1072,5750,3365,
  5528,5453,2487,5451,5682,2388,4675,114,1233,37,3533,235,1815,4758,1781,
  3462,4524,4536,3695,1236,3532,5738,375,1364,5125,1680,3752,2341,3298,5847,
  5685,4679,2307,267,597,3863,4232,2838,136,5767,587,4455,2315,5602,3687,
  4746,1355,104,4642,1138,1058,4461,692,5619,2520,2322,2377,3762,5420,4438,
  5783,3411,5639,3314,1185,2256,749,4208,211,618,4133,4613,3819,365,1496,
  2355,5734,1510,2289,3475,1256,4791,5737,550,1639,4609,201,245,5154,1269,
  1365,5635,2454,583,2245,4646,1802,5901,4674,1367,5867,2274,343,695,3782,
  4680,4709,2475,1734,620,4339,2672,716,3785,3852,333,3442,4713,1463,2801,
  243,3651,1539,1421,1298,1332,1105,3786,2390,5352,630,1397,4161,4307,4683,
  5605,2791,4778,2476,758,440,760,4856,2255,3619,661,2803,342,685,1432,
  1747,628,728,2710,1589,3747,1427,7640,2808,4779,1361,2127,1505,408,5848,
  2375,1814,7697,7830,2645,2420,5428,5121,727,7829,7895,1780,332,7715,1556,
  3751,3825,4845,7608,7299,247,1218,2488,2612,1687,7796,2486,116,5190,1251,
  166,7928,7818,7561,4581,7860,344,4293,1654,214,1647,2805,554,4143,5836,
  562,7798,7917,3853,5740,7831,2321,7528,7664,4876,7304,331,7173,7628,2598,
  2839,2579,7785,7607,1804,1752,1266,7848,7863,117,2743,1200,7695,3764,7595,
  567,3799,1324,4781,1506,7915,7881,7541,1431,7892,7730,7314,7781,1193,2728,
  2509,1259,1713,7851,7728,7825,7183,7629,2772,7733,5800,7732,7266,4166,230,
  2095,2599,7510,7475,7847,7497,7791,7761,5771,1770,1417,7543,2259,7508,7538,
  7827,7786,2797,3849,7411,2418,2695,7395,7814,7461,2731,5704,2795,7409,67,
  7792,4343,2282,7562,47,2389,7959,682,7574,2290,1523,7948,7431,5735,7495,
  1642,339,7379,7958,2671,7891,2257,547,7949,7858,2223,2442,4650,563,7505,
  7843,112,2632,2738,1777,7735,131,7817,4212,1637,3781,7343,1317,2424,3281,
  1767,1575,7527,199,7924,7682,1237,3618,2291,647,7751,1336,746,263,7857,
  7667,1450,7466,7714,7720,2451,7824,7700,2408,4167,4329,7686,2184,5329,555,
  1226,7594,7530,2631,7815,2413,482,1868134412,1868134413,1251530825,1,7681,1251530795,245192720,229283857,
  113664,3681,64512,23552,7442]

def verify (mask : Nat) (s : String) : CoreM Unit := do
  let toks ← decode dictionary s
  addDecl (← (assemble mask toks).run')
  images mask

end Replay

end T17
